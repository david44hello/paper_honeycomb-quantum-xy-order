-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.LocalFacts
public import HoneycombXXZ.ClosedOperator
public import HoneycombXXZ.Bloch

/-!
# States that obey the Kraus variational inequality: spectral measures and the inverse moment

The properties of a periodic-limit ground state that the infrared bound needs are linear in the
state, so averages over lattice symmetries have them too. We collect them in `IsInfraredState`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- A state that is stationary, has nonnegative excitation energies, is invariant under translations
and complex conjugation, and obeys the Kraus variational inequality for the component `a`. -/
structure IsInfraredState (Δ : ℝ) (a : Comp) (ω : State) : Prop where
  stationary : ∀ A, ω (commutatorH Δ A) = 0
  nonneg : ∀ A, 0 ≤ ω (star A * commutatorH Δ A)
  translate : ∀ (d : Cell) A, ω (LocalAlgebra.translate d A) = ω A
  conjugate : ∀ A, ω (LocalAlgebra.conjugate A) = (starRingEnd ℂ) (ω A)
  kraus : ∀ h : Site → ℝ, h.support.Finite → ∀ B : LocalAlgebra,
    0 ≤ (ω (star B * commutatorH Δ B)).re - 2 * a.coupling Δ * (ω (fieldObservable a h * B)).re
      + a.coupling Δ / 2 * fieldEnergy h

namespace IsInfraredState

variable {Δ : ℝ} {a : Comp} {ω : State}

private lemma state_map_add (ω : State) (A B : LocalAlgebra) : ω (A + B) = ω A + ω B :=
  ω.toLinearMap.map_add A B

private lemma state_map_neg (ω : State) (A : LocalAlgebra) : ω (-A) = -ω A :=
  ω.toLinearMap.map_neg A

private lemma state_map_smul (ω : State) (c : ℂ) (A : LocalAlgebra) : ω (c • A) = c * ω A := by
  simpa [smul_eq_mul] using ω.toLinearMap.map_smul c A

private lemma state_map_sum {ι : Type*} (ω : State) (s : Finset ι) (f : ι → LocalAlgebra) :
    ω (∑ i ∈ s, f i) = ∑ i ∈ s, ω (f i) :=
  map_sum ω.toLinearMap f s

private lemma commutatorH_sum {ι : Type*} (Δ : ℝ) (s : Finset ι) (f : ι → LocalAlgebra) :
    commutatorH Δ (∑ i ∈ s, f i) = ∑ i ∈ s, commutatorH Δ (f i) :=
  map_sum (commutatorLinear Δ) f s

private lemma commutatorH_iterate_succ (Δ : ℝ) (k : ℕ) (A : LocalAlgebra) :
    commutatorH Δ ((commutatorH Δ)^[k] A) = (commutatorH Δ)^[k + 1] A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih => exact ih (commutatorH Δ A)

private lemma commutatorLinear_pow_apply (Δ : ℝ) (n : ℕ) (A : LocalAlgebra) :
    (commutatorLinear Δ ^ n) A = (commutatorH Δ)^[n] A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    exact ih (commutatorH Δ A)

private lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq]
  apply Complex.ext
  · simp [Complex.star_def, Complex.normSq_apply]
  · simp [Complex.star_def, Complex.normSq_apply]
    ring

/-- The commutator with the Hamiltonian is symmetric in the inner product of the state. -/
theorem commutatorH_symm (hω : IsInfraredState Δ a ω) (A B : LocalAlgebra) :
    ω (star (commutatorH Δ A) * B) = ω (star A * commutatorH Δ B) := by
  have h0 := hω.stationary (star A * B)
  rw [commutatorH_mul, commutatorH_star, neg_mul, state_map_add, state_map_neg] at h0
  rw [add_comm, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0.symm

private lemma commutatorH_symm_iter (hω : IsInfraredState Δ a ω) (A B : LocalAlgebra) (m n : ℕ) :
    ω (star ((commutatorH Δ)^[m] A) * (commutatorH Δ)^[n] B) =
      ω (star A * (commutatorH Δ)^[m + n] B) := by
  induction m generalizing A with
  | zero => simp
  | succ m ih =>
    change ω (star ((commutatorH Δ)^[m] (commutatorH Δ A)) * (commutatorH Δ)^[n] B) = _
    rw [ih (commutatorH Δ A), hω.commutatorH_symm, commutatorH_iterate_succ]
    have hmn : m + n + 1 = m + 1 + n := by omega
    rw [hmn]

private lemma gns_symm (hω : IsInfraredState Δ a ω) (A B : LocalAlgebra) :
    ⟪gnsVector ω (commutatorLinear Δ A), gnsVector ω B⟫_ℂ =
      ⟪gnsVector ω A, gnsVector ω (commutatorLinear Δ B)⟫_ℂ := by
  rw [inner_gnsVector, inner_gnsVector]
  exact hω.commutatorH_symm A B

private lemma gns_nonneg (hω : IsInfraredState Δ a ω) (A : LocalAlgebra) :
    0 ≤ (⟪gnsVector ω A, gnsVector ω (commutatorLinear Δ A)⟫_ℂ).re := by
  rw [inner_gnsVector]
  exact (RCLike.nonneg_iff.mp (hω.nonneg A)).1

private lemma gns_growth (Δ : ℝ) (ω : State) (A : LocalAlgebra) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ n : ℕ,
      ‖gnsVector ω ((commutatorLinear Δ ^ n) A)‖ ≤ C ^ (n + 1) * (n + k).factorial := by
  obtain ⟨C, k, hC, h⟩ := exists_commutatorH_growth Δ A
  exact ⟨C, k, hC, fun n => h ω n⟩

private lemma gnsHamiltonian_eq (ω : State) (Δ : ℝ) :
    gnsHamiltonian ω Δ = closedOperator (gnsVector ω) (commutatorLinear Δ) :=
  rfl

theorem isSelfAdjoint (hω : IsInfraredState Δ a ω) : IsSelfAdjoint (gnsHamiltonian ω Δ) := by
  rw [gnsHamiltonian_eq]
  have h := isSelfAdjoint_closedOperator (ι := gnsVector ω) (L := commutatorLinear Δ)
    (denseRange_gnsVector ω) (gns_symm hω) (gns_nonneg hω) (gns_growth Δ ω)
  exact h

theorem graph_eq (hω : IsInfraredState Δ a ω) :
    (gnsHamiltonian ω Δ).graph = (Submodule.span ℂ (Set.range fun A : LocalAlgebra =>
      (gnsVector ω A, gnsVector ω (commutatorH Δ A)))).topologicalClosure := by
  rw [gnsHamiltonian_eq]
  have h := closedOperator_graph (ι := gnsVector ω) (L := commutatorLinear Δ)
    (denseRange_gnsVector ω) (gns_symm hω)
  exact h

/-- Every vector `A Ω` has exactly one spectral measure. It lives on `[0, ∞)`, has an exponential
moment, and its moments are `ω(A* [H, [H, .. A]])`. -/
theorem exists_spectralMeasure (hω : IsInfraredState Δ a ω) (A : LocalAlgebra) :
    ∃ μ : Measure ℝ, IsSpectralMeasure (gnsHamiltonian ω Δ) (gnsVector ω A) μ ∧
      (∀ μ', IsSpectralMeasure (gnsHamiltonian ω Δ) (gnsVector ω A) μ' → μ' = μ) ∧
      μ (Set.Iio 0) = 0 ∧ (∃ c : ℝ, 0 < c ∧ Integrable (fun E : ℝ => Real.exp (c * |E|)) μ) ∧
      ∀ n : ℕ, Integrable (fun E : ℝ => E ^ n) μ ∧
        ((∫ E, E ^ n ∂μ : ℝ) : ℂ) = ω (star A * (commutatorH Δ)^[n] A) := by
  obtain ⟨μ, hres, hsupp, hexp, hmom⟩ :=
    _root_.HoneycombXXZ.exists_spectralMeasure (denseRange_gnsVector ω) (gns_symm hω)
      (gns_nonneg hω) (gns_growth Δ ω) A
  refine ⟨μ, hres, fun μ' hμ' =>
    IsResolventMeasure.unique
      (closedOperator_symmetric (denseRange_gnsVector ω) (gns_symm hω)) hμ' hres,
    hsupp, hexp, fun n => ?_⟩
  refine ⟨(hmom n).1, ?_⟩
  rw [(hmom n).2, inner_gnsVector, commutatorLinear_pow_apply]

theorem star_fieldObservable (a : Comp) {h : Site → ℝ} (hh : h.support.Finite) :
    star (fieldObservable a h) = fieldObservable a h := by
  let T : Finset Site := hh.toFinset
  let S : Finset Site := T ∪ T.biUnion fun v =>
    Finset.univ.image fun α : Fin 3 =>
      if v.2 then (v.1 - step α, false) else (v.1 + step α, true)
  have hzero : ∀ u : Site, u ∉ S → laplacian h u = 0 := by
    intro u hu
    have huT : u ∉ T := fun hT => hu (Finset.mem_union_left _ hT)
    have hhu : h u = 0 := by
      by_contra hne
      exact huT (hh.mem_toFinset.mpr hne)
    have hnb : ∀ α : Fin 3,
        (if u.2 then h (u.1 - step α, false) else h (u.1 + step α, true)) = 0 := by
      intro α
      rcases u with ⟨c, b⟩
      cases b
      · rw [if_neg Bool.false_ne_true]
        by_contra hne
        have hvT : (c + step α, true) ∈ T := hh.mem_toFinset.mpr hne
        apply hu
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(c + step α, true), hvT, ?_⟩)
        refine Finset.mem_image.mpr ⟨α, Finset.mem_univ _, ?_⟩
        simp
      · rw [if_pos rfl]
        by_contra hne
        have hvT : (c - step α, false) ∈ T := hh.mem_toFinset.mpr hne
        apply hu
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(c - step α, false), hvT, ?_⟩)
        refine Finset.mem_image.mpr ⟨α, Finset.mem_univ _, ?_⟩
        simp
    simp [laplacian, hhu, hnb]
  have hfin : (fun u : Site => (laplacian h u : ℂ) • staggeredAt a u).support.Finite := by
    refine S.finite_toSet.subset fun u hu => ?_
    by_contra huS
    exact hu (by simp [hzero u huS])
  rw [fieldObservable, finsum_eq_sum _ hfin, star_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_staggeredAt]

theorem fieldEnergy_nonneg (h : Site → ℝ) : 0 ≤ fieldEnergy h := by
  unfold fieldEnergy
  by_cases hf : (fun b : Cell × Fin 3 =>
      (h (b.1, false) - h (b.1 + step b.2, true)) ^ 2).support.Finite
  · rw [finsum_eq_sum _ hf]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [finsum_of_infinite_support hf]

/-- The second form of the Kraus inequality. -/
theorem norm_sq_le (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ) {h : Site → ℝ}
    (hh : h.support.Finite) (B : LocalAlgebra) :
    ‖ω (fieldObservable a h * B)‖ ^ 2 ≤
      fieldEnergy h / (2 * a.coupling Δ) * (ω (star B * commutatorH Δ B)).re := by
  set g := a.coupling Δ
  set κ := fieldEnergy h
  set b := (ω (star B * commutatorH Δ B)).re
  set f := ω (fieldObservable a h * B)
  have hκ : 0 ≤ κ := fieldEnergy_nonneg h
  have hb : 0 ≤ b := (RCLike.nonneg_iff.mp (hω.nonneg B)).1
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ‖f‖ ^ 2 * b - 2 * g * (t * ‖f‖ ^ 2) + g / 2 * κ := by
    intro t
    let ζ : ℂ := (t : ℂ) * star f
    have hkraus := hω.kraus h hh (ζ • B)
    have h1 : (ω (star (ζ • B) * commutatorH Δ (ζ • B))).re = t ^ 2 * ‖f‖ ^ 2 * b := by
      rw [star_smul, commutatorH_smul, smul_mul_smul_comm, state_map_smul, star_mul_self_eq,
        Complex.re_ofReal_mul]
      have hnorm : ‖ζ‖ ^ 2 = t ^ 2 * ‖f‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [ζ, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [hnorm]
    have h2 : (ω (fieldObservable a h * (ζ • B))).re = t * ‖f‖ ^ 2 := by
      rw [mul_smul_comm, state_map_smul]
      change (ζ * f).re = t * ‖f‖ ^ 2
      rw [← Complex.normSq_eq_norm_sq]
      simp only [ζ, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [h1, h2] at hkraus
    exact hkraus
  by_cases hf0 : f = 0
  · rw [hf0, norm_zero, zero_pow two_ne_zero]
    positivity
  · have hf : 0 < ‖f‖ ^ 2 := by
      have : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      positivity
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · exfalso
      have h1 := hquad ((κ + 1) / (4 * ‖f‖ ^ 2))
      have h3 : ((κ + 1) / (4 * ‖f‖ ^ 2)) ^ 2 * ‖f‖ ^ 2 * b -
          2 * g * (((κ + 1) / (4 * ‖f‖ ^ 2)) * ‖f‖ ^ 2) + g / 2 * κ = -g / 2 := by
        rw [← hb0]
        field_simp
        ring
      linarith
    · have h1 := hquad (g / b)
      have h2 : (g / b) ^ 2 * ‖f‖ ^ 2 * b - 2 * g * (g / b * ‖f‖ ^ 2) + g / 2 * κ =
          (g ^ 2 / b) * (κ / (2 * g) * b - ‖f‖ ^ 2) := by
        field_simp
        ring
      rw [h2] at h1
      have hpos : 0 < g ^ 2 / b := by positivity
      have hdiff : 0 ≤ κ / (2 * g) * b - ‖f‖ ^ 2 := nonneg_of_mul_nonneg_right h1 hpos
      linarith

/-- **No zero mode and the inverse-moment bound** for the spectral measure of `F Ω`. -/
theorem inverse_moment (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ) {h : Site → ℝ}
    (hh : h.support.Finite) {μ : Measure ℝ}
    (hμ : IsSpectralMeasure (gnsHamiltonian ω Δ) (gnsVector ω (fieldObservable a h)) μ) :
    μ {0} = 0 ∧
      ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ ≤ ENNReal.ofReal (fieldEnergy h / (2 * a.coupling Δ)) := by
  set F := fieldObservable a h
  obtain ⟨μ₀, hres, huniq, hsupp, ⟨c, hc, hexp⟩, hmom⟩ := hω.exists_spectralMeasure F
  have hμeq : μ = μ₀ := huniq μ hμ
  subst hμeq
  haveI : IsFiniteMeasure μ := hμ.1
  have hK : 0 ≤ fieldEnergy h / (2 * a.coupling Δ) :=
    div_nonneg (fieldEnergy_nonneg h) (by positivity)
  refine inverse_moment_le hsupp hc hexp hK fun p => ?_
  let s := Finset.range (p.natDegree + 1)
  let B : LocalAlgebra := ∑ i ∈ s, (p.coeff i : ℂ) • (commutatorH Δ)^[i] F
  have hF : star F = F := star_fieldObservable a hh
  have hFB : ω (F * B) = ((∫ E, p.eval E ∂μ : ℝ) : ℂ) := by
    have h1 : F * B = ∑ i ∈ s, (p.coeff i : ℂ) • (star F * (commutatorH Δ)^[i] F) := by
      simp only [B, Finset.mul_sum, mul_smul_comm, hF]
    rw [h1, state_map_sum]
    have h2 : ∑ i ∈ s, ω ((p.coeff i : ℂ) • (star F * (commutatorH Δ)^[i] F)) =
        ∑ i ∈ s, ((p.coeff i * ∫ E, E ^ i ∂μ : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [state_map_smul, ← (hmom i).2, ← Complex.ofReal_mul]
    rw [h2, ← Complex.ofReal_sum]
    congr 1
    have h3 : (fun E : ℝ => p.eval E) = fun E : ℝ => ∑ i ∈ s, p.coeff i * E ^ i := by
      ext E
      rw [Polynomial.eval_eq_sum_range]
    rw [h3, integral_finset_sum s fun i _ => (hmom i).1.const_mul (p.coeff i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
  have hnorm_FB : ‖ω (F * B)‖ ^ 2 = (∫ E, p.eval E ∂μ) ^ 2 := by
    rw [hFB, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, sq]
  have hBDB : (ω (star B * commutatorH Δ B)).re = ∫ E, E * (p.eval E) ^ 2 ∂μ := by
    have hstarB : star B = ∑ i ∈ s, (p.coeff i : ℂ) • star ((commutatorH Δ)^[i] F) := by
      simp only [B, star_sum, star_smul, Complex.star_def, Complex.conj_ofReal]
    have hDB : commutatorH Δ B = ∑ j ∈ s, (p.coeff j : ℂ) • (commutatorH Δ)^[j + 1] F := by
      dsimp only [B]
      rw [commutatorH_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [commutatorH_smul, commutatorH_iterate_succ]
    have hprod : star B * commutatorH Δ B =
        ∑ i ∈ s, ∑ j ∈ s, ((p.coeff i * p.coeff j : ℝ) : ℂ) •
          (star ((commutatorH Δ)^[i] F) * (commutatorH Δ)^[j + 1] F) := by
      rw [hstarB, hDB, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_smul_comm, ← Complex.ofReal_mul]
    have hval : ω (star B * commutatorH Δ B) =
        ((∑ i ∈ s, ∑ j ∈ s, p.coeff i * p.coeff j * ∫ E, E ^ (i + (j + 1)) ∂μ : ℝ) : ℂ) := by
      rw [hprod, state_map_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [state_map_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [state_map_smul, commutatorH_symm_iter hω F F i (j + 1), ← (hmom (i + (j + 1))).2,
        ← Complex.ofReal_mul]
    rw [hval, Complex.ofReal_re]
    have h4 : (fun E : ℝ => E * (p.eval E) ^ 2) =
        fun E : ℝ => ∑ i ∈ s, ∑ j ∈ s, p.coeff i * p.coeff j * E ^ (i + (j + 1)) := by
      ext E
      rw [sq, Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, pow_succ]
      ring
    rw [h4, integral_finset_sum s fun i _ =>
      integrable_finset_sum s fun j _ =>
        (hmom (i + (j + 1))).1.const_mul (p.coeff i * p.coeff j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum s fun j _ =>
      (hmom (i + (j + 1))).1.const_mul (p.coeff i * p.coeff j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  have hbound : ‖ω (F * B)‖ ^ 2 ≤
      fieldEnergy h / (2 * a.coupling Δ) * (ω (star B * commutatorH Δ B)).re :=
    hω.norm_sq_le hg hh B
  rw [hnorm_FB, hBDB] at hbound
  exact hbound

end IsInfraredState

end HoneycombXXZ
