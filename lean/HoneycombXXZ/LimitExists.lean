-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.FamilyState
public import HoneycombXXZ.LimitFacts

/-!
# Periodic-limit ground states exist
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- Every Hermitian matrix has a projection onto its ground-state space. -/
theorem exists_isGroundProjection {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : ∃ P, IsGroundProjection M P := by
  let U : Matrix n n ℂ := hM.eigenvectorUnitary
  let E : ℝ := groundEnergy M
  let d : n → ℂ := fun i => if hM.eigenvalues i = E then 1 else 0
  let D : Matrix n n ℂ := Matrix.diagonal d
  let P : Matrix n n ℂ := U * D * Uᴴ
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  have hspec : M = U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hM.spectral_theorem
  have hD_herm : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, d, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  have hD_idem : D * D = D := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [D, d, Matrix.diagonal_apply_eq]
        split_ifs <;> simp
      · intro k _ hki
        simp [D, Matrix.diagonal_apply, hki, Ne.symm hki]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · rw [show D i j = 0 by simp [D, Matrix.diagonal_apply, hij]]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik
        simp [D, Matrix.diagonal_apply, hij]
      · simp [D, Matrix.diagonal_apply, hik]
  have hP_herm : P.IsHermitian := by
    change (U * D * Uᴴ)ᴴ = U * D * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD_herm.eq, Matrix.mul_assoc]
  have hP_idem : P * P = P := by
    calc P * P
        = U * (D * ((Uᴴ * U) * (D * Uᴴ))) := by simp only [P, Matrix.mul_assoc]
      _ = U * (D * (D * Uᴴ)) := by rw [hU2, Matrix.one_mul]
      _ = U * ((D * D) * Uᴴ) := by rw [← Matrix.mul_assoc D D Uᴴ]
      _ = U * (D * Uᴴ) := by rw [hD_idem]
      _ = P := by simp only [P, Matrix.mul_assoc]
  have hU_inj : Function.Injective U.mulVec := fun x y hxy => by
    have h := congrArg Uᴴ.mulVec hxy
    simpa [Matrix.mulVec_mulVec, hU2] using h
  have hdiag_mulVec : ∀ (f w : n → ℂ) (i : n), (Matrix.diagonal f *ᵥ w) i = f i * w i := by
    intro f w i
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  refine ⟨P, hP_herm, hP_idem, ?_⟩
  intro v
  let w : n → ℂ := Uᴴ *ᵥ v
  have hUw : U *ᵥ w = v := by
    simp [w, Matrix.mulVec_mulVec, hU1]
  have hPv : P *ᵥ v = U *ᵥ (D *ᵥ w) := by
    simp only [P, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hMv : M *ᵥ v = U *ᵥ (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *ᵥ w) := by
    conv_lhs => rw [hspec]
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hEv : (groundEnergy M : ℂ) • v = U *ᵥ ((E : ℂ) • w) := by
    change (E : ℂ) • v = U *ᵥ ((E : ℂ) • w)
    rw [Matrix.mulVec_smul, hUw]
  rw [hPv, hMv, hEv, ← hUw, hU_inj.eq_iff, hU_inj.eq_iff, funext_iff, funext_iff]
  constructor
  · intro h i
    have hi := h i
    rw [hdiag_mulVec] at hi ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hlam : hM.eigenvalues i = E
    · rw [hlam]
    · simp only [d, if_neg hlam, zero_mul] at hi
      rw [← hi, mul_zero, mul_zero]
  · intro h i
    have hi := h i
    rw [hdiag_mulVec] at hi ⊢
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    by_cases hlam : hM.eigenvalues i = E
    · simp [d, hlam]
    · have hsub : ((hM.eigenvalues i : ℂ) - (E : ℂ)) * w i = 0 := by
        rw [sub_mul, sub_eq_zero]
        exact hi
      have hne : (hM.eigenvalues i : ℂ) - (E : ℂ) ≠ 0 :=
        sub_ne_zero.mpr fun h => hlam (Complex.ofReal_inj.mp h)
      have hwi : w i = 0 := (mul_eq_zero.mp hsub).resolve_left hne
      simp [d, hlam, hwi]

private lemma sum_re {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_im {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, f a).im = ∑ a ∈ s, (f a).im := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma op_eq_sum_single {V : Type*} [Fintype V] [DecidableEq V] (A : Op V) :
    A = ∑ s : V → Bool, ∑ t : V → Bool, A s t • Matrix.single s t 1 := by
  ext s' t'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single s']
  · rw [Finset.sum_eq_single t']
    · simp
    · intro t _ ht
      simp [ht, Ne.symm ht]
    · intro h
      exact absurd (Finset.mem_univ t') h
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro t _
    simp [hs, Ne.symm hs]
  · intro h
    exact absurd (Finset.mem_univ s') h

private lemma trace_proj_mul_conjTranspose_mul_self_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} (hPh : P.IsHermitian) (hPi : P * P = P) (B : Matrix m m ℂ) :
    0 ≤ (P * (Bᴴ * B)).trace.re ∧ (P * (Bᴴ * B)).trace.im = 0 := by
  let C : Matrix m m ℂ := B * P
  have htr : (P * (Bᴴ * B)).trace = (Cᴴ * C).trace := by
    calc (P * (Bᴴ * B)).trace
        = ((P * P) * (Bᴴ * B)).trace := by rw [hPi]
      _ = (P * (P * Bᴴ * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P * Bᴴ * B) * P).trace := Matrix.trace_mul_comm _ _
      _ = ((P * Bᴴ) * (B * P)).trace := by simp only [Matrix.mul_assoc]
      _ = (Cᴴ * C).trace := by simp only [C, Matrix.conjTranspose_mul, hPh.eq]
  rw [htr]
  have hsum : (Cᴴ * C).trace = ∑ i : m, ∑ j : m, star (C j i) * C j i := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hsum]
  constructor
  · rw [sum_re]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [sum_re]
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · rw [sum_im]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sum_im]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

private lemma re_mul_star_eq_norm_sq (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  have hre : 0 ≤ (z * star z).re := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have him : (z * star z).im = 0 := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hcoe : z * star z = ((z * star z).re : ℂ) :=
    Complex.ext (by rw [Complex.ofReal_re]) (by rw [him, Complex.ofReal_im])
  calc (z * star z).re
      = |(z * star z).re| := (abs_of_nonneg hre).symm
    _ = ‖((z * star z).re : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖z * star z‖ := by rw [← hcoe]
    _ = ‖z‖ ^ 2 := by rw [norm_mul, norm_star, sq]

private lemma proj_diag_re {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} (hPh : P.IsHermitian) (hPi : P * P = P) (i : m) :
    (P i i).re = ∑ k : m, ‖P i k‖ ^ 2 := by
  have h1 : P i i = ∑ k : m, P i k * star (P i k) := by
    conv_lhs => rw [← hPi]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : P k i = star (P i k) := by
      have := congr_fun (congr_fun hPh.eq k) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hk]
  rw [h1, sum_re]
  refine Finset.sum_congr rfl fun k _ => re_mul_star_eq_norm_sq (P i k)

private lemma two_mul_norm_proj_le {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} (hPh : P.IsHermitian) (hPi : P * P = P) (i j : m) :
    2 * ‖P i j‖ ≤ (P i i).re + (P j j).re := by
  have h1 : P i j = ∑ k : m, P i k * star (P j k) := by
    conv_lhs => rw [← hPi]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : P k j = star (P j k) := by
      have := congr_fun (congr_fun hPh.eq k) j
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hk]
  have hle : ‖P i j‖ ≤ ∑ k : m, ‖P i k‖ * ‖P j k‖ := by
    rw [h1]
    calc ‖∑ k : m, P i k * star (P j k)‖
        ≤ ∑ k : m, ‖P i k * star (P j k)‖ := norm_sum_le _ _
      _ = ∑ k : m, ‖P i k‖ * ‖P j k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_star]
  rw [proj_diag_re hPh hPi i, proj_diag_re hPh hPi j, ← Finset.sum_add_distrib]
  calc 2 * ‖P i j‖
      ≤ 2 * ∑ k : m, ‖P i k‖ * ‖P j k‖ := by linarith
    _ = ∑ k : m, 2 * (‖P i k‖ * ‖P j k‖) := by rw [Finset.mul_sum]
    _ ≤ ∑ k : m, (‖P i k‖ ^ 2 + ‖P j k‖ ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        nlinarith [sq_nonneg (‖P i k‖ - ‖P j k‖)]

private lemma norm_trace_proj_mul_le {m : Type*} [Fintype m] [DecidableEq m]
    {P B : Matrix m m ℂ} (hPh : P.IsHermitian) (hPi : P * P = P)
    (hB01 : ∀ a b, B a b = 0 ∨ B a b = 1)
    (hBrow : ∀ a b₁ b₂, B a b₁ ≠ 0 → B a b₂ ≠ 0 → b₁ = b₂)
    (hBcol : ∀ a₁ a₂ b, B a₁ b ≠ 0 → B a₂ b ≠ 0 → a₁ = a₂) :
    ‖(P * B).trace‖ ≤ P.trace.re := by
  have hdiag_nonneg : ∀ i : m, 0 ≤ (P i i).re := fun i => by
    rw [proj_diag_re hPh hPi i]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hsum_row : ∀ j : m, ∑ i : m, ‖B j i‖ ≤ 1 := by
    intro j
    by_cases hex : ∃ i₀ : m, B j i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · rcases hB01 j i₀ with h0 | h1
        · exact absurd h0 hi₀
        · simp [h1]
      · intro i _ hi
        have h0 : B j i = 0 := by_contra fun hne => hi (hBrow j i i₀ hne hi₀)
        simp [h0]
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    · push_neg at hex
      simp [hex]
  have hsum_col : ∀ i : m, ∑ j : m, ‖B j i‖ ≤ 1 := by
    intro i
    by_cases hex : ∃ j₀ : m, B j₀ i ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      rw [Finset.sum_eq_single j₀]
      · rcases hB01 j₀ i with h0 | h1
        · exact absurd h0 hj₀
        · simp [h1]
      · intro j _ hj
        have h0 : B j i = 0 := by_contra fun hne => hj (hBcol j j₀ i hne hj₀)
        simp [h0]
      · intro h
        exact absurd (Finset.mem_univ j₀) h
    · push_neg at hex
      simp [hex]
  have htr : ‖(P * B).trace‖ ≤ ∑ i : m, ∑ j : m, ‖P i j‖ * ‖B j i‖ := by
    calc ‖(P * B).trace‖
        = ‖∑ i : m, ∑ j : m, P i j * B j i‖ := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ ≤ ∑ i : m, ‖∑ j : m, P i j * B j i‖ := norm_sum_le _ _
      _ ≤ ∑ i : m, ∑ j : m, ‖P i j * B j i‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : m, ∑ j : m, ‖P i j‖ * ‖B j i‖ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => norm_mul _ _
  have h2 : 2 * ‖(P * B).trace‖ ≤ 2 * P.trace.re := by
    have hP_tr : P.trace.re = ∑ i : m, (P i i).re := by
      simp only [Matrix.trace, Matrix.diag_apply, sum_re]
    calc 2 * ‖(P * B).trace‖
        ≤ 2 * ∑ i : m, ∑ j : m, ‖P i j‖ * ‖B j i‖ := by linarith
      _ = ∑ i : m, ∑ j : m, (2 * ‖P i j‖) * ‖B j i‖ := by
          simp only [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i : m, ∑ j : m, ((P i i).re + (P j j).re) * ‖B j i‖ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (two_mul_norm_proj_le hPh hPi i j) (norm_nonneg _)
      _ = (∑ i : m, ∑ j : m, (P i i).re * ‖B j i‖) +
            (∑ i : m, ∑ j : m, (P j j).re * ‖B j i‖) := by
          simp only [add_mul, Finset.sum_add_distrib]
      _ = (∑ i : m, (P i i).re * ∑ j : m, ‖B j i‖) +
            (∑ j : m, (P j j).re * ∑ i : m, ‖B j i‖) := by
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]
      _ ≤ (∑ i : m, (P i i).re * 1) + (∑ j : m, (P j j).re * 1) := by
          refine add_le_add ?_ ?_
          · exact Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hsum_col i) (hdiag_nonneg i)
          · exact Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hsum_row j) (hdiag_nonneg j)
      _ = 2 * P.trace.re := by
          rw [hP_tr]
          simp only [mul_one]
          ring
  linarith

private lemma norm_trace_proj_mul_embed_single_le {W V : Type*}
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {P : Op V} (hPh : P.IsHermitian) (hPi : P * P = P)
    (g : W → V) (s t : W → Bool) :
    ‖(P * embed g (Matrix.single s t 1)).trace‖ ≤ P.trace.re := by
  refine norm_trace_proj_mul_le hPh hPi ?_ ?_ ?_
  · intro a b
    by_cases h : ∀ v, v ∉ Set.range g → a v = b v
    · rw [embed_apply_of g _ h, Matrix.single_apply]
      split_ifs <;> simp
    · rw [embed_apply_of_not g _ h]
      exact Or.inl rfl
  · intro a b₁ b₂ h1 h2
    have ha1 : ∀ v, v ∉ Set.range g → a v = b₁ v :=
      by_contra fun hn => h1 (embed_apply_of_not g _ hn)
    have ha2 : ∀ v, v ∉ Set.range g → a v = b₂ v :=
      by_contra fun hn => h2 (embed_apply_of_not g _ hn)
    have hb1 : b₁ ∘ g = t := by
      rw [embed_apply_of g _ ha1, Matrix.single_apply] at h1
      split_ifs at h1 <;> simp_all
    have hb2 : b₂ ∘ g = t := by
      rw [embed_apply_of g _ ha2, Matrix.single_apply] at h2
      split_ifs at h2 <;> simp_all
    exact eq_of_agree (fun v hv => (ha1 v hv).symm.trans (ha2 v hv)) (hb1.trans hb2.symm)
  · intro a₁ a₂ b h1 h2
    have hb1 : ∀ v, v ∉ Set.range g → a₁ v = b v :=
      by_contra fun hn => h1 (embed_apply_of_not g _ hn)
    have hb2 : ∀ v, v ∉ Set.range g → a₂ v = b v :=
      by_contra fun hn => h2 (embed_apply_of_not g _ hn)
    have ha1 : a₁ ∘ g = s := by
      rw [embed_apply_of g _ hb1, Matrix.single_apply] at h1
      split_ifs at h1 <;> simp_all
    have ha2 : a₂ ∘ g = s := by
      rw [embed_apply_of g _ hb2, Matrix.single_apply] at h2
      split_ifs at h2 <;> simp_all
    exact eq_of_agree (fun v hv => (hb1 v hv).trans (hb2 v hv).symm) (ha1.trans ha2.symm)

private abbrev BasisIndex := Σ X : Finset Site, (X → Bool) × (X → Bool)

/-- For every anisotropy there is a periodic-limit ground state. -/
theorem exists_isPeriodicLimit (Δ : ℝ) : ∃ ω : State, IsPeriodicLimit Δ ω := by
  let D₀ : ℕ → PeriodicDomain := fun n => squareDomain (n + 1) (Nat.succ_pos n)
  have hD₀ : IsFolner (fun n => (D₀ n).cells) := isFolner_box
  let P₀ : ∀ n, Op (SiteOf (D₀ n).Torus) :=
    fun n => (exists_isGroundProjection ((D₀ n).hamiltonian_isHermitian Δ)).choose
  have hP₀ : ∀ n, IsGroundProjection ((D₀ n).hamiltonian Δ) (P₀ n) :=
    fun n => (exists_isGroundProjection ((D₀ n).hamiltonian_isHermitian Δ)).choose_spec
  have htr_pos : ∀ n, 0 < (P₀ n).trace.re ∧ (P₀ n).trace.im = 0 :=
    fun n => (hP₀ n).trace_pos ((D₀ n).hamiltonian_isHermitian Δ)
  have htr_ne : ∀ n, (P₀ n).trace ≠ 0 := fun n h =>
    ne_of_gt (htr_pos n).1 (by simp [h])
  have htr_norm : ∀ n, ‖(P₀ n).trace‖ = (P₀ n).trace.re := fun n => by
    have hcoe : (P₀ n).trace = ((P₀ n).trace.re : ℂ) :=
      Complex.ext (by rw [Complex.ofReal_re]) (by rw [(htr_pos n).2, Complex.ofReal_im])
    conv_lhs => rw [hcoe]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (htr_pos n).1]
  let f : ∀ (n : ℕ) (X : Finset Site), Op X →ₗ[ℂ] ℂ := fun n X =>
    { toFun := fun A => (P₀ n * embed (fun x : X => (D₀ n).proj x) A).trace / (P₀ n).trace
      map_add' := fun A B => by
        simp only [embed_add, mul_add, Matrix.trace_add, add_div]
      map_smul' := fun c A => by
        simp only [embed_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          RingHom.id_apply, mul_div_assoc] }
  have hf_bound : ∀ (n : ℕ) (X : Finset Site) (s t : X → Bool),
      ‖f n X (Matrix.single s t 1)‖ ≤ 1 := by
    intro n X s t
    change ‖(P₀ n * embed (fun x : X => (D₀ n).proj x) (Matrix.single s t 1)).trace /
        (P₀ n).trace‖ ≤ 1
    rw [norm_div, htr_norm n, div_le_one (htr_pos n).1]
    exact norm_trace_proj_mul_embed_single_le (hP₀ n).isHermitian (hP₀ n).idempotent
      (fun x : X => (D₀ n).proj x) s t
  let g : ℕ → (BasisIndex → ℂ) := fun n j => f n j.1 (Matrix.single j.2.1 j.2.2 1)
  let K : Set (BasisIndex → ℂ) := Set.pi Set.univ fun _ : BasisIndex => Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hgK : ∀ n, g n ∈ K := fun n j _ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hf_bound n j.1 j.2.1 j.2.2
  obtain ⟨a, _, φ, hφ, ha⟩ := hK.tendsto_subseq hgK
  let F : ∀ X : Finset Site, Op X →ₗ[ℂ] ℂ := fun X =>
    { toFun := fun A => ∑ s : X → Bool, ∑ t : X → Bool, A s t * a ⟨X, (s, t)⟩
      map_add' := fun A B => by
        simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hF_tendsto : ∀ (X : Finset Site) (A : Op X),
      Tendsto (fun k => f (φ k) X A) atTop (𝓝 (F X A)) := by
    intro X A
    have hlin : ∀ k, f (φ k) X A =
        ∑ s : X → Bool, ∑ t : X → Bool, A s t * f (φ k) X (Matrix.single s t 1) := by
      intro k
      conv_lhs => rw [op_eq_sum_single A]
      simp only [map_sum, map_smul, smul_eq_mul]
    simp_rw [hlin]
    refine tendsto_finset_sum _ fun s _ => tendsto_finset_sum _ fun t _ => ?_
    exact (tendsto_pi_nhds.mp ha ⟨X, (s, t)⟩).const_mul (A s t)
  have hcompat : ∀ {X Y : Finset Site} (h : X ≤ Y) (A : Op X), F Y (inclusion h A) = F X A := by
    intro X Y h A
    have hinj : ∀ᶠ k in atTop, Function.Injective fun y : Y => (D₀ (φ k)).proj y :=
      hφ.tendsto_atTop.eventually (eventually_injOn_proj hD₀ Y)
    have hev : (fun k => f (φ k) Y (inclusion h A)) =ᶠ[atTop] (fun k => f (φ k) X A) := by
      filter_upwards [hinj] with k hk
      change (P₀ (φ k) * embed (fun y : Y => (D₀ (φ k)).proj y)
          (embed (includeSites h) A)).trace / (P₀ (φ k)).trace =
        (P₀ (φ k) * embed (fun x : X => (D₀ (φ k)).proj x) A).trace / (P₀ (φ k)).trace
      rw [embed_embed hk (includeSites h) A]
      rfl
    exact tendsto_nhds_unique ((hF_tendsto Y (inclusion h A)).congr' hev) (hF_tendsto X A)
  have hone : ∀ X : Finset Site, F X 1 = 1 := by
    intro X
    have h1 : ∀ k, f (φ k) X 1 = 1 := fun k => by
      change (P₀ (φ k) * embed (fun x : X => (D₀ (φ k)).proj x) 1).trace / (P₀ (φ k)).trace = 1
      rw [embed_one, Matrix.mul_one, div_self (htr_ne (φ k))]
    have ht : Tendsto (fun k => f (φ k) X 1) atTop (𝓝 1) := by
      simp_rw [h1]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hF_tendsto X 1) ht
  have hpos : ∀ (X : Finset Site) (A : Op X), 0 ≤ F X (star A * A) := by
    intro X A
    have hinj : ∀ᶠ k in atTop, Function.Injective fun x : X => (D₀ (φ k)).proj x :=
      hφ.tendsto_atTop.eventually (eventually_injOn_proj hD₀ X)
    have hev : ∀ᶠ k in atTop,
        0 ≤ (f (φ k) X (star A * A)).re ∧ (f (φ k) X (star A * A)).im = 0 := by
      filter_upwards [hinj] with k hk
      let B := embed (fun x : X => (D₀ (φ k)).proj x) A
      have hB : embed (fun x : X => (D₀ (φ k)).proj x) (star A * A) = Bᴴ * B := by
        rw [embed_mul hk, Matrix.star_eq_conjTranspose, embed_conjTranspose]
      have hnn := trace_proj_mul_conjTranspose_mul_self_nonneg
        (hP₀ (φ k)).isHermitian (hP₀ (φ k)).idempotent B
      have hnum : (P₀ (φ k) * (Bᴴ * B)).trace = ((P₀ (φ k) * (Bᴴ * B)).trace.re : ℂ) :=
        Complex.ext (by rw [Complex.ofReal_re]) (by rw [hnn.2, Complex.ofReal_im])
      have hden : (P₀ (φ k)).trace = ((P₀ (φ k)).trace.re : ℂ) :=
        Complex.ext (by rw [Complex.ofReal_re]) (by rw [(htr_pos (φ k)).2, Complex.ofReal_im])
      have hval : f (φ k) X (star A * A) =
          (((P₀ (φ k) * (Bᴴ * B)).trace.re / (P₀ (φ k)).trace.re : ℝ) : ℂ) := by
        change (P₀ (φ k) * embed (fun x : X => (D₀ (φ k)).proj x) (star A * A)).trace /
            (P₀ (φ k)).trace = _
        rw [Complex.ofReal_div]
        conv_lhs => rw [hB, hnum, hden]
      rw [hval, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨div_nonneg hnn.1 (le_of_lt (htr_pos (φ k)).1), rfl⟩
    have hre : 0 ≤ (F X (star A * A)).re :=
      ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hF_tendsto X (star A * A)))
        (hev.mono fun _ h => h.1)
    have him : (F X (star A * A)).im = 0 := by
      have ht := (Complex.continuous_im.tendsto _).comp (hF_tendsto X (star A * A))
      exact tendsto_nhds_unique (ht.congr' (hev.mono fun _ h => h.2)) tendsto_const_nhds
    exact RCLike.nonneg_iff.mpr ⟨hre, him⟩
  obtain ⟨ω, hω⟩ := exists_state_of_family F hcompat hone hpos
  refine ⟨ω, fun k => D₀ (φ k), fun k => P₀ (φ k), ?_, fun k => hP₀ (φ k), ?_⟩
  · exact ⟨fun k => hD₀.1 (φ k), hD₀.2.comp hφ.tendsto_atTop⟩
  · intro X A
    rw [hω X A]
    exact hF_tendsto X A

end HoneycombXXZ
