-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Embed

/-!
# Ground-state energies of finite Hermitian matrices
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

section General

variable {n : Type*} [Fintype n]

/-- The energy `Re ⟨v, M v⟩` of a vector. -/
def energy (M : Matrix n n ℂ) (v : n → ℂ) : ℝ := (star v ⬝ᵥ M *ᵥ v).re

/-- The squared length of a vector. -/
def normSq (v : n → ℂ) : ℝ := (star v ⬝ᵥ v).re

private theorem normSq_eq_sum_aux (v : n → ℂ) :
    normSq v = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
  classical
  have hterm (i : n) :
      (star (v i) * v i).re = (v i).re ^ 2 + (v i).im ^ 2 := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hsum (s : Finset n) :
      (∑ i ∈ s, star (v i) * v i).re =
        ∑ i ∈ s, ((v i).re ^ 2 + (v i).im ^ 2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi, Complex.add_re, hterm, ih]
  change (∑ i, star (v i) * v i).re = _
  exact hsum Finset.univ

private theorem star_dotProduct_self_aux (v : n → ℂ) :
    star v ⬝ᵥ v = (normSq v : ℂ) := by
  classical
  apply Complex.ext
  · rfl
  · change (∑ i, star (v i) * v i).im = 0
    have hterm (i : n) : (star (v i) * v i).im = 0 := by
      simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hsum (s : Finset n) :
        (∑ i ∈ s, star (v i) * v i).im = 0 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
          simp only [Finset.sum_insert hi, Complex.add_im, hterm, ih, add_zero]
    exact hsum Finset.univ

private theorem energy_real_smul_aux (M : Matrix n n ℂ) (a : ℝ) (v : n → ℂ) :
    energy M ((a : ℂ) • v) = a ^ 2 * energy M v := by
  have hstar : star ((a : ℂ) • v) = (a : ℂ) • star v := by
    funext i
    change star ((a : ℂ) * v i) = (a : ℂ) * star (v i)
    simp [star_mul, mul_comm]
  unfold energy
  rw [Matrix.mulVec_smul, hstar, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero]
  ring

private theorem normSq_real_smul_aux (a : ℝ) (v : n → ℂ) :
    normSq ((a : ℂ) • v) = a ^ 2 * normSq v := by
  classical
  simpa only [energy, Matrix.one_mulVec, normSq] using
    energy_real_smul_aux (1 : Matrix n n ℂ) a v

private theorem energy_add_aux (M N : Matrix n n ℂ) (v : n → ℂ) :
    energy (M + N) v = energy M v + energy N v := by
  unfold energy
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private theorem energy_sub_aux (M N : Matrix n n ℂ) (v : n → ℂ) :
    energy (M - N) v = energy M v - energy N v := by
  unfold energy
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

private theorem energy_smul_one_aux [DecidableEq n] (c : ℝ) (v : n → ℂ) :
    energy ((c : ℂ) • (1 : Matrix n n ℂ)) v = c * normSq v := by
  unfold energy
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  simp [smul_eq_mul, normSq, Complex.mul_re]

private theorem energy_values_nonempty_aux [Nonempty n] (M : Matrix n n ℂ) :
    Set.Nonempty
      {E : ℝ | ∃ v : n → ℂ,
        star v ⬝ᵥ v = 1 ∧ E = (star v ⬝ᵥ M *ᵥ v).re} := by
  classical
  let i : n := Classical.choice (inferInstance : Nonempty n)
  let v : n → ℂ := fun j => if j = i then 1 else 0
  have hv : star v ⬝ᵥ v = 1 := by
    simp [v, dotProduct, mul_ite, ite_mul]
  exact ⟨energy M v, v, hv, rfl⟩

private theorem continuous_normSq_aux :
    Continuous (fun v : n → ℂ => normSq v) := by
  classical
  simp only [normSq_eq_sum_aux]
  fun_prop

private theorem continuous_energy_aux (M : Matrix n n ℂ) :
    Continuous (fun v : n → ℂ => energy M v) := by
  classical
  unfold energy Matrix.mulVec dotProduct
  fun_prop

private theorem norm_le_one_of_normSq_one_aux {v : n → ℂ}
    (hv : normSq v = 1) (i : n) : ‖v i‖ ≤ 1 := by
  classical
  have hle : (v i).re ^ 2 + (v i).im ^ 2 ≤ normSq v := by
    rw [normSq_eq_sum_aux]
    exact Finset.single_le_sum
      (fun j _ => add_nonneg (sq_nonneg (v j).re) (sq_nonneg (v j).im))
      (Finset.mem_univ i)
  rw [hv] at hle
  rw [Complex.norm_def]
  calc
    _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by
      rw [Complex.normSq_apply]
      nlinarith [hle])
    _ = 1 := Real.sqrt_one

private theorem isCompact_unit_aux :
    IsCompact {v : n → ℂ | normSq v = 1} := by
  classical
  refine (isCompact_closedBall (0 : n → ℂ) 1).of_isClosed_subset
    (isClosed_eq continuous_normSq_aux continuous_const) ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2
    (fun i => norm_le_one_of_normSq_one_aux hv i)

private theorem hermitian_quadratic_eq_real_aux {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (v : n → ℂ) :
    star v ⬝ᵥ M *ᵥ v = (energy M v : ℂ) := by
  apply Complex.ext
  · rfl
  · have hs :
        star (star v ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ M *ᵥ v :=
      hM.star_dotProduct_mulVec_comm v v
    have him := congrArg Complex.im hs
    change -(star v ⬝ᵥ M *ᵥ v).im = (star v ⬝ᵥ M *ᵥ v).im at him
    change (star v ⬝ᵥ M *ᵥ v).im = 0
    linarith

theorem normSq_nonneg (v : n → ℂ) : 0 ≤ normSq v := by
  rw [normSq_eq_sum_aux]
  exact Finset.sum_nonneg fun i _ =>
    add_nonneg (sq_nonneg (v i).re) (sq_nonneg (v i).im)

theorem normSq_eq_zero {v : n → ℂ} : normSq v = 0 ↔ v = 0 := by
  classical
  constructor
  · intro hv
    funext i
    have hle : (v i).re ^ 2 + (v i).im ^ 2 ≤ normSq v := by
      rw [normSq_eq_sum_aux]
      exact Finset.single_le_sum
        (fun j _ => add_nonneg (sq_nonneg (v j).re) (sq_nonneg (v j).im))
        (Finset.mem_univ i)
    rw [hv] at hle
    have hre : (v i).re = 0 := by
      nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    have him : (v i).im = 0 := by
      nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    apply Complex.ext <;> simp [hre, him]
  · intro hv
    subst v
    simp [normSq, dotProduct]

/-- The energies of unit vectors are bounded below (finite dimension). -/
theorem bddBelow_energy (M : Matrix n n ℂ) :
    BddBelow {E : ℝ | ∃ v : n → ℂ, star v ⬝ᵥ v = 1 ∧ E = (star v ⬝ᵥ M *ᵥ v).re} := by
  have hc : IsCompact (energy M '' {v : n → ℂ | normSq v = 1}) :=
    isCompact_unit_aux.image (continuous_energy_aux M)
  refine hc.bddBelow.mono ?_
  rintro E ⟨v, hv, rfl⟩
  refine ⟨v, ?_, rfl⟩
  change (star v ⬝ᵥ v).re = 1
  exact congrArg Complex.re hv

/-- The variational principle. -/
theorem groundEnergy_mul_le (M : Matrix n n ℂ) (v : n → ℂ) :
    groundEnergy M * normSq v ≤ energy M v := by
  by_cases hv : v = 0
  · simp [hv, normSq, energy, dotProduct]
  · have hr0 : normSq v ≠ 0 := by
      intro hzero
      exact hv (normSq_eq_zero.mp hzero)
    have hr : 0 < normSq v :=
      lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hr0)
    let r : ℝ := Real.sqrt (normSq v)
    have hrpos : 0 < r := by
      dsimp [r]
      exact Real.sqrt_pos.2 hr
    have hrsq : r ^ 2 = normSq v := by
      dsimp [r]
      exact Real.sq_sqrt (normSq_nonneg v)
    let w : n → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
    have hnw : normSq w = 1 := by
      dsimp only [w]
      rw [normSq_real_smul_aux, ← hrsq]
      field_simp [ne_of_gt hrpos]
    have huw : star w ⬝ᵥ w = 1 := by
      simpa [hnw] using star_dotProduct_self_aux w
    have hmin : groundEnergy M ≤ energy M w :=
      csInf_le (bddBelow_energy M) ⟨w, huw, rfl⟩
    dsimp only [w] at hmin
    rw [energy_real_smul_aux] at hmin
    have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg r)
    have hcancel :
        ((r⁻¹) ^ 2 * energy M v) * r ^ 2 = energy M v := by
      field_simp [ne_of_gt hrpos]
    rw [hcancel, hrsq] at hmul
    exact hmul

/-- The ground-state energy is the largest lower bound. -/
theorem le_groundEnergy [Nonempty n] (M : Matrix n n ℂ) (E : ℝ)
    (h : ∀ v : n → ℂ, E * normSq v ≤ energy M v) : E ≤ groundEnergy M := by
  unfold groundEnergy
  apply le_csInf (energy_values_nonempty_aux M)
  rintro a ⟨v, hv, rfl⟩
  have hn : normSq v = 1 := by
    change (star v ⬝ᵥ v).re = 1
    exact congrArg Complex.re hv
  change E ≤ energy M v
  simpa only [hn, mul_one] using h v

/-- The minimum is attained (compact unit sphere). -/
theorem exists_groundVector [Nonempty n] (M : Matrix n n ℂ) :
    ∃ v : n → ℂ, normSq v = 1 ∧ energy M v = groundEnergy M := by
  have hne : Set.Nonempty {v : n → ℂ | normSq v = 1} := by
    obtain ⟨E, v, hv, hE⟩ := energy_values_nonempty_aux M
    refine ⟨v, ?_⟩
    change (star v ⬝ᵥ v).re = 1
    exact congrArg Complex.re hv
  obtain ⟨v, hv, hmin⟩ :=
    (isCompact_unit_aux (n := n)).exists_isMinOn hne
      (continuous_energy_aux M).continuousOn
  refine ⟨v, hv, le_antisymm ?_ ?_⟩
  · unfold groundEnergy
    apply le_csInf (energy_values_nonempty_aux M)
    rintro E ⟨w, hw, rfl⟩
    change energy M v ≤ energy M w
    apply hmin
    change (star w ⬝ᵥ w).re = 1
    exact congrArg Complex.re hw
  · apply csInf_le (bddBelow_energy M)
    refine ⟨v, ?_, rfl⟩
    have hnv : normSq v = 1 := hv
    simpa only [hnv, Complex.ofReal_one] using star_dotProduct_self_aux v

/-- A vector of a Hermitian matrix that attains the minimum is an eigenvector. -/
theorem mulVec_eq_of_energy_eq [DecidableEq n] {M : Matrix n n ℂ} (hM : M.IsHermitian) {v : n → ℂ}
    (h : energy M v = groundEnergy M * normSq v) : M *ᵥ v = (groundEnergy M : ℂ) • v := by
  let N : Matrix n n ℂ :=
    M - (groundEnergy M : ℂ) • (1 : Matrix n n ℂ)
  have hN : N.IsHermitian := by
    dsimp only [N]
    apply hM.sub
    change ((groundEnergy M : ℂ) • (1 : Matrix n n ℂ))ᴴ =
      (groundEnergy M : ℂ) • (1 : Matrix n n ℂ)
    simp
  have henergy (w : n → ℂ) :
      energy N w = energy M w - groundEnergy M * normSq w := by
    dsimp only [N]
    rw [energy_sub_aux, energy_smul_one_aux]
  have hpsd : N.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hN, ?_⟩
    intro w
    rw [hermitian_quadratic_eq_real_aux hN w]
    have hw : 0 ≤ energy N w := by
      rw [henergy]
      exact sub_nonneg.mpr (groundEnergy_mul_le M w)
    exact_mod_cast hw
  have hz : energy N v = 0 := by
    rw [henergy, h, sub_self]
  have hzero : star v ⬝ᵥ N *ᵥ v = 0 := by
    simpa only [hz, Complex.ofReal_zero] using
      hermitian_quadratic_eq_real_aux hN v
  have hNv : N *ᵥ v = 0 := by
    rw [← hpsd.dotProduct_mulVec_zero_iff]
    exact hzero
  have hsub : M *ᵥ v - (groundEnergy M : ℂ) • v = 0 := by
    simpa only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hNv
  exact sub_eq_zero.mp hsub

/-- The ground-state energy of a sum is at least the sum of the ground-state energies. -/
theorem groundEnergy_add_le [Nonempty n] (M N : Matrix n n ℂ) :
    groundEnergy M + groundEnergy N ≤ groundEnergy (M + N) := by
  apply le_groundEnergy
  intro v
  rw [add_mul, energy_add_aux]
  exact add_le_add (groundEnergy_mul_le M v) (groundEnergy_mul_le N v)

theorem groundEnergy_smul_one [Nonempty n] [DecidableEq n] (c : ℝ) :
    groundEnergy ((c : ℂ) • (1 : Matrix n n ℂ)) = c := by
  obtain ⟨v, hv, he⟩ :=
    exists_groundVector ((c : ℂ) • (1 : Matrix n n ℂ))
  rw [← he, energy_smul_one_aux, hv, mul_one]

/-- A perturbation with small quadratic form moves the ground-state energy only a little. -/
theorem abs_groundEnergy_sub_le [Nonempty n] (M N : Matrix n n ℂ) (c : ℝ)
    (h : ∀ v : n → ℂ, |energy N v| ≤ c * normSq v) :
    |groundEnergy (M + N) - groundEnergy M| ≤ c := by
  have hlower : groundEnergy M - c ≤ groundEnergy (M + N) := by
    apply le_groundEnergy
    intro v
    have hM := groundEnergy_mul_le M v
    have hN := (abs_le.mp (h v)).1
    rw [energy_add_aux]
    nlinarith
  obtain ⟨v, hv, he⟩ := exists_groundVector M
  have hsum := groundEnergy_mul_le (M + N) v
  have hN := (abs_le.mp (h v)).2
  rw [hv, mul_one, energy_add_aux, he] at hsum
  rw [hv, mul_one] at hN
  apply abs_le.mpr
  constructor <;> linarith

/-- Unitary conjugation keeps the ground-state energy. -/
theorem groundEnergy_conj [DecidableEq n] (M U : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    groundEnergy (Uᴴ * M * U) = groundEnergy M := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hdot (A : Matrix n n ℂ) (v w : n → ℂ) :
      star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ Aᴴ *ᵥ w := by
    rw [star_mulVec, ← dotProduct_mulVec]
  have hnorm (v : n → ℂ) :
      star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [hdot]
    simpa only [Matrix.mulVec_mulVec, Matrix.one_mulVec] using
      congrArg (fun A : Matrix n n ℂ => star v ⬝ᵥ A *ᵥ v) hU
  have henergy (v : n → ℂ) :
      star v ⬝ᵥ (Uᴴ * M * U) *ᵥ v =
        star (U *ᵥ v) ⬝ᵥ M *ᵥ (U *ᵥ v) := by
    rw [hdot]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  unfold groundEnergy
  apply congrArg sInf
  ext E
  constructor
  · rintro ⟨v, hv, hE⟩
    refine ⟨U *ᵥ v, ?_, ?_⟩
    · rw [hnorm, hv]
    · exact hE.trans (congrArg Complex.re (henergy v))
  · rintro ⟨v, hv, hE⟩
    let w : n → ℂ := Uᴴ *ᵥ v
    have hw : U *ᵥ w = v := by
      dsimp only [w]
      simpa only [Matrix.mulVec_mulVec, Matrix.one_mulVec] using
        congrArg (fun A : Matrix n n ℂ => A *ᵥ v) hU'
    refine ⟨w, ?_, ?_⟩
    · rw [← hnorm w, hw]
      exact hv
    · rw [henergy, hw]
      exact hE

theorem groundEnergy_reindex {m : Type*} [Fintype m] (e : m ≃ n) (M : Matrix n n ℂ) :
    groundEnergy (M.submatrix e e) = groundEnergy M := by
  have hmul (v : n → ℂ) :
      (M.submatrix e e) *ᵥ (v ∘ e) = (M *ᵥ v) ∘ e := by
    funext i
    change (∑ j : m, M (e i) (e j) * v (e j)) =
      ∑ j : n, M (e i) j * v j
    exact e.sum_comp (fun j => M (e i) j * v j)
  have hdot (v w : n → ℂ) :
      star (v ∘ e) ⬝ᵥ (w ∘ e) = star v ⬝ᵥ w := by
    change (∑ i : m, star (v (e i)) * w (e i)) =
      ∑ i : n, star (v i) * w i
    exact e.sum_comp (fun i => star (v i) * w i)
  have henergy (v : n → ℂ) :
      star (v ∘ e) ⬝ᵥ (M.submatrix e e) *ᵥ (v ∘ e) =
        star v ⬝ᵥ M *ᵥ v := by
    rw [hmul, hdot]
  unfold groundEnergy
  apply congrArg sInf
  ext E
  constructor
  · rintro ⟨v, hv, hE⟩
    let w : n → ℂ := v ∘ e.symm
    have hw : w ∘ e = v := by
      funext i
      change v (e.symm (e i)) = v i
      rw [e.symm_apply_apply]
    refine ⟨w, ?_, ?_⟩
    · rw [← hdot w w, hw]
      exact hv
    · rw [← henergy w, hw]
      exact hE
  · rintro ⟨v, hv, hE⟩
    refine ⟨v ∘ e, ?_, ?_⟩
    · rw [hdot]
      exact hv
    · rw [henergy]
      exact hE

end General

end HoneycombXXZ
