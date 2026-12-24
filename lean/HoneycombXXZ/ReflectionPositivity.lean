-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.MatrixEnergy

/-!
# Reflection positivity at zero temperature

For a system that consists of two equal halves the operator
`K(A, C; B, D) = A ⊗ 1 + 1 ⊗ B̄ + ∑ i, c i • (C i ⊗ D̄ i)` with `c i ≥ 0` obeys
`2 λ(A, C; B, D) ≤ λ(A, C; A, C) + λ(B, D; B, D)` for its largest eigenvalue `λ`. Here `B̄` is the
entrywise complex conjugate. We state it for the ground-state energies of `-K`.
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker
open Matrix

noncomputable section

namespace HoneycombXXZ

variable {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]

/-- `K(A, C; B, D) = A ⊗ 1 + 1 ⊗ B̄ + ∑ c i • (C i ⊗ D̄ i)`. -/
def twoHalves (c : ι → ℝ) (A : Matrix m m ℂ) (C : ι → Matrix m m ℂ) (B : Matrix m m ℂ)
    (D : ι → Matrix m m ℂ) : Matrix (m × m) (m × m) ℂ :=
  A ⊗ₖ (1 : Matrix m m ℂ) + (1 : Matrix m m ℂ) ⊗ₖ (B.map star)
    + ∑ i, (c i : ℂ) • (C i ⊗ₖ (D i).map star)

private lemma re_star_mul_self_nonneg (z : ℂ) : 0 ≤ (star z * z).re := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

private lemma eq_zero_of_re_star_mul_self_eq_zero {z : ℂ} (h : (star z * z).re = 0) : z = 0 := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add] at h
  have hre : z.re * z.re = 0 := by linarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have him : z.im * z.im = 0 := by linarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  exact Complex.ext (by simp [mul_self_eq_zero.mp hre]) (by simp [mul_self_eq_zero.mp him])

private lemma star_mulVec_dotProduct {k n : Type*} [Fintype k] [Fintype n]
    (M : Matrix k n ℂ) (x : n → ℂ) (y : k → ℂ) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Mᴴ *ᵥ y := by
  simp only [dotProduct, mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma finsupp_quad_eq_dotProduct {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) (x : n →₀ ℂ) :
    (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      star (x : n → ℂ) ⬝ᵥ M *ᵥ (x : n → ℂ) := by
  rw [Finsupp.sum_fintype x _ (by intro i; simp [Finsupp.sum])]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype x _ (by intro j; simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma dotProduct_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (v : n → ℂ) :
    0 ≤ star v ⬝ᵥ A *ᵥ v := by
  let x : n →₀ ℂ := Finsupp.equivFunOnFinite.symm v
  have hx : (x : n → ℂ) = v := Finsupp.equivFunOnFinite.apply_symm_apply v
  have h1 : 0 ≤ star (x : n → ℂ) ⬝ᵥ A *ᵥ (x : n → ℂ) :=
    le_of_le_of_eq (hA.2 x) (finsupp_quad_eq_dotProduct A x)
  rwa [hx] at h1

private lemma posSemidef_conjTranspose_mul_self' {k n : Type*} [Fintype k] [Fintype n]
    (R : Matrix k n ℂ) : (Rᴴ * R).PosSemidef := by
  refine ⟨?_, ?_⟩
  · show (Rᴴ * R)ᴴ = Rᴴ * R
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  · intro x
    refine le_of_le_of_eq ?_ (finsupp_quad_eq_dotProduct (Rᴴ * R) x).symm
    have hEq : star (x : n → ℂ) ⬝ᵥ (Rᴴ * R) *ᵥ (x : n → ℂ) =
        star (R *ᵥ (x : n → ℂ)) ⬝ᵥ (R *ᵥ (x : n → ℂ)) := by
      rw [star_mulVec_dotProduct]
      simp only [Matrix.mulVec_mulVec]
    rw [hEq]
    show (0 : ℂ) ≤ ∑ i : k, star ((R *ᵥ (x : n → ℂ)) i) * (R *ᵥ (x : n → ℂ)) i
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum]
    refine ⟨Finset.sum_nonneg fun i _ => re_star_mul_self_nonneg _, ?_⟩
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

private lemma posSemidef_mul_mul_conjTranspose {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (B : Matrix n n ℂ) :
    (B * A * Bᴴ).PosSemidef := by
  refine ⟨?_, ?_⟩
  · show (B * A * Bᴴ)ᴴ = B * A * Bᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.1.eq,
      ← Matrix.mul_assoc]
  · intro x
    refine le_of_le_of_eq ?_ (finsupp_quad_eq_dotProduct (B * A * Bᴴ) x).symm
    have hEq : star (x : n → ℂ) ⬝ᵥ (B * A * Bᴴ) *ᵥ (x : n → ℂ) =
        star (Bᴴ *ᵥ (x : n → ℂ)) ⬝ᵥ A *ᵥ (Bᴴ *ᵥ (x : n → ℂ)) := by
      rw [star_mulVec_dotProduct, conjTranspose_conjTranspose]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hEq]
    exact dotProduct_nonneg_of_posSemidef hA (Bᴴ *ᵥ (x : n → ℂ))

private lemma diagonal_ofReal_conjTranspose {n : Type*} [DecidableEq n] (f : n → ℝ) :
    (diagonal (fun i => (f i : ℂ)))ᴴ = diagonal (fun i => (f i : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  · simp [h, Ne.symm h, Matrix.conjTranspose_apply, Matrix.diagonal_apply]

private lemma hermitian_spectral_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ (V : Matrix n n ℂ) (d : n → ℝ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      A = V * diagonal (fun i => (d i : ℂ)) * Vᴴ := by
  have hu := Unitary.mem_iff.mp hA.eigenvectorUnitary.2
  simp only [Matrix.star_eq_conjTranspose] at hu
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), hA.eigenvalues, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · have hspec := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hspec

private lemma posSemidef_exists_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ R : Matrix n n ℂ, A = Rᴴ * R := by
  obtain ⟨V, d, hV1, _, hEq⟩ := hermitian_spectral_decomp hA.1
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    let x : n → ℂ := V *ᵥ Pi.single i 1
    have hAx : A *ᵥ x = (d i : ℂ) • x := by
      calc A *ᵥ x
          = (V * diagonal (fun j => (d j : ℂ)) * Vᴴ) *ᵥ (V *ᵥ Pi.single i 1) := by rw [hEq]
        _ = V *ᵥ (diagonal (fun j => (d j : ℂ)) *ᵥ ((Vᴴ * V) *ᵥ Pi.single i 1)) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = V *ᵥ (diagonal (fun j => (d j : ℂ)) *ᵥ Pi.single i 1) := by
              rw [hV1, Matrix.one_mulVec]
        _ = V *ᵥ ((d i : ℂ) • Pi.single i 1) := by
              congr 1
              ext j
              rw [Matrix.mulVec_diagonal]
              by_cases hji : j = i <;> simp [hji, Pi.single_apply]
        _ = (d i : ℂ) • x := by rw [Matrix.mulVec_smul]
    have hxx : star x ⬝ᵥ x = 1 := by
      have hstar : star x ⬝ᵥ x = star (Pi.single i (1 : ℂ)) ⬝ᵥ (Vᴴ * V) *ᵥ Pi.single i 1 := by
        dsimp only [x]
        rw [star_mulVec_dotProduct]
        simp only [Matrix.mulVec_mulVec]
      rw [hstar, hV1, Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply]
    have h1 : star x ⬝ᵥ A *ᵥ x = (d i : ℂ) := by
      rw [hAx, dotProduct_smul, hxx, smul_eq_mul, mul_one]
    have hpos : (0 : ℂ) ≤ (d i : ℂ) := h1 ▸ dotProduct_nonneg_of_posSemidef hA x
    have hre := (Complex.le_def.mp hpos).1
    simpa using hre
  let D : Matrix n n ℂ := diagonal (fun i => (Real.sqrt (d i) : ℂ))
  refine ⟨D * Vᴴ, ?_⟩
  have hD_herm : Dᴴ = D := diagonal_ofReal_conjTranspose _
  have hDD : D * D = diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]
  calc A = V * diagonal (fun i => (d i : ℂ)) * Vᴴ := hEq
    _ = V * (D * D) * Vᴴ := by rw [hDD]
    _ = (V * Dᴴ) * (D * Vᴴ) := by rw [hD_herm]; simp only [Matrix.mul_assoc]
    _ = (D * Vᴴ)ᴴ * (D * Vᴴ) := by rw [conjTranspose_mul, conjTranspose_conjTranspose]

private lemma trace_conjTranspose_mul_self_re_nonneg {k n : Type*} [Fintype k] [Fintype n]
    (M : Matrix k n ℂ) : 0 ≤ (Mᴴ * M).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => re_star_mul_self_nonneg _

private lemma trace_mul_re_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨R, rfl⟩ := posSemidef_exists_conjTranspose_mul_self hA
  obtain ⟨S, rfl⟩ := posSemidef_exists_conjTranspose_mul_self hB
  have htr : (Rᴴ * R * (Sᴴ * S)).trace = ((S * Rᴴ)ᴴ * (S * Rᴴ)).trace := by
    calc (Rᴴ * R * (Sᴴ * S)).trace
        = (Rᴴ * (R * (Sᴴ * S))).trace := by rw [Matrix.mul_assoc]
      _ = ((R * (Sᴴ * S)) * Rᴴ).trace := Matrix.trace_mul_comm _ _
      _ = ((R * Sᴴ) * (S * Rᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((S * Rᴴ)ᴴ * (S * Rᴴ)).trace := by
            rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [htr]
  exact trace_conjTranspose_mul_self_re_nonneg (S * Rᴴ)

private lemma trace_fromBlocks' {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₁ ℂ) (B : Matrix n₁ n₂ ℂ) (C : Matrix n₂ n₁ ℂ) (D : Matrix n₂ n₂ ℂ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- For positive semidefinite `P, Q` and a matrix `Ψ` such that the block matrix
`[P, Ψ; Ψᴴ, Q]` is positive semidefinite,
`2 Re Tr(Ψᴴ C Ψ Dᴴ) ≤ Tr(P C P Cᴴ) + Tr(Q D Q Dᴴ)`. -/
theorem two_re_trace_le_of_fromBlocks_posSemidef (P Q Ψ C D : Matrix m m ℂ)
    (h : (Matrix.fromBlocks P Ψ Ψᴴ Q).PosSemidef) :
    2 * (Ψᴴ * C * Ψ * Dᴴ).trace.re ≤ (P * C * P * Cᴴ).trace.re + (Q * D * Q * Dᴴ).trace.re := by
  let G : Matrix (m ⊕ m) (m ⊕ m) ℂ := Matrix.fromBlocks P Ψ Ψᴴ Q
  let E : Matrix (m ⊕ m) (m ⊕ m) ℂ := Matrix.fromBlocks C 0 0 (-D)
  have hEGE : (E * G * Eᴴ).PosSemidef := posSemidef_mul_mul_conjTranspose h E
  have hnonneg : 0 ≤ (G * (E * G * Eᴴ)).trace.re :=
    trace_mul_re_nonneg_of_posSemidef h hEGE
  have hEG : E * G * Eᴴ =
      Matrix.fromBlocks (C * P * Cᴴ) (-(C * Ψ * Dᴴ)) (-(D * Ψᴴ * Cᴴ)) (D * Q * Dᴴ) := by
    have hEh : Eᴴ = Matrix.fromBlocks Cᴴ 0 0 (-Dᴴ) := by
      simp only [E, Matrix.fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_neg]
    rw [hEh, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have htr : (G * (E * G * Eᴴ)).trace =
      (P * C * P * Cᴴ).trace - (Ψ * D * Ψᴴ * Cᴴ).trace -
        (Ψᴴ * C * Ψ * Dᴴ).trace + (Q * D * Q * Dᴴ).trace := by
    rw [hEG, Matrix.fromBlocks_multiply, trace_fromBlocks']
    simp only [Matrix.trace_add, Matrix.trace_neg, Matrix.mul_neg, Matrix.mul_assoc]
    ring
  have htr_conj : ∀ M : Matrix m m ℂ, Mᴴ.trace.re = M.trace.re := fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.star_def, Complex.conj_re]
  have hmid : (Ψ * D * Ψᴴ * Cᴴ).trace.re = (Ψᴴ * C * Ψ * Dᴴ).trace.re := by
    calc (Ψ * D * Ψᴴ * Cᴴ).trace.re
        = (Ψ * (D * Ψᴴ * Cᴴ)).trace.re := by simp only [Matrix.mul_assoc]
      _ = ((D * Ψᴴ * Cᴴ) * Ψ).trace.re := by rw [Matrix.trace_mul_comm]
      _ = ((Ψᴴ * C * Ψ * Dᴴ)ᴴ).trace.re := by
            congr 2
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Ψᴴ * C * Ψ * Dᴴ).trace.re := htr_conj _
  rw [htr] at hnonneg
  simp only [Complex.add_re, Complex.sub_re] at hnonneg
  linarith

/-- For every matrix `Ψ` there are positive semidefinite `P, Q` with `P² = Ψ Ψᴴ`, `Q² = Ψᴴ Ψ` and
`[P, Ψ; Ψᴴ, Q]` positive semidefinite (`P = |Ψᴴ|`, `Q = |Ψ|`). -/
theorem exists_abs_blocks (Ψ : Matrix m m ℂ) :
    ∃ P Q : Matrix m m ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ P * P = Ψ * Ψᴴ ∧ Q * Q = Ψᴴ * Ψ ∧
      (Matrix.fromBlocks P Ψ Ψᴴ Q).PosSemidef := by
  have hH_psd : (Ψᴴ * Ψ).PosSemidef := posSemidef_conjTranspose_mul_self' Ψ
  obtain ⟨V, d, hV1, hV2, hH_eq⟩ := hermitian_spectral_decomp hH_psd.1
  have hPV : (Ψ * V)ᴴ * (Ψ * V) = diagonal (fun i => (d i : ℂ)) := by
    calc (Ψ * V)ᴴ * (Ψ * V)
        = Vᴴ * ((Ψᴴ * Ψ) * V) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Vᴴ * ((V * diagonal (fun i => (d i : ℂ)) * Vᴴ) * V) := by rw [hH_eq]
      _ = (Vᴴ * V) * diagonal (fun i => (d i : ℂ)) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => (d i : ℂ)) := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
  have hdiag : ∀ i, ((Ψ * V)ᴴ * (Ψ * V)) i i = (d i : ℂ) := fun i => by
    rw [hPV, Matrix.diagonal_apply_eq]
  have hsum_eq : ∀ i, ∑ r, (star ((Ψ * V) r i) * (Ψ * V) r i).re = d i := fun i => by
    have hre := congrArg Complex.re (hdiag i)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.ofReal_re] using hre
  have hd : ∀ i, 0 ≤ d i := fun i => by
    rw [← hsum_eq i]
    exact Finset.sum_nonneg fun r _ => re_star_mul_self_nonneg _
  have hzero : ∀ i, d i = 0 → ∀ r, (Ψ * V) r i = 0 := by
    intro i hdi r
    have h0 : ∑ k : m, (star ((Ψ * V) k i) * (Ψ * V) k i).re = 0 := by
      rw [hsum_eq i, hdi]
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      re_star_mul_self_nonneg ((Ψ * V) k i)).mp h0 r (Finset.mem_univ r)
    exact eq_zero_of_re_star_mul_self_eq_zero hk
  let σ : m → ℝ := fun i => Real.sqrt (d i)
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i => Real.sqrt_nonneg _
  have hσ_sq : ∀ i, σ i * σ i = d i := fun i => Real.mul_self_sqrt (hd i)
  let S : Matrix m m ℂ := diagonal (fun i => (σ i : ℂ))
  let D : Matrix m m ℂ := diagonal (fun i => (Real.sqrt (σ i) : ℂ))
  have hS_herm : Sᴴ = S := diagonal_ofReal_conjTranspose _
  have hD_herm : Dᴴ = D := diagonal_ofReal_conjTranspose _
  have hDD : D * D = S := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ_nonneg i)]
  have hSS : S * S = diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul, hσ_sq i]
  let U : Matrix m m ℂ := fun r i => if σ i = 0 then 0 else (σ i : ℂ)⁻¹ * (Ψ * V) r i
  have hUS : U * S = Ψ * V := by
    ext r i
    rw [Matrix.mul_diagonal]
    by_cases hσi : σ i = 0
    · simp only [U, S, hσi, ↓reduceIte, Complex.ofReal_zero, mul_zero]
      have hdi : d i = 0 := by rw [← hσ_sq i, hσi, mul_zero]
      exact (hzero i hdi r).symm
    · simp only [U, S, hσi, ↓reduceIte]
      have hσc : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσi
      rw [mul_right_comm, inv_mul_cancel₀ hσc, one_mul]
  have hUSV : U * S * Vᴴ = Ψ := by
    rw [hUS, Matrix.mul_assoc, hV2, Matrix.mul_one]
  have hVSU : V * S * Uᴴ = Ψᴴ := by
    calc V * S * Uᴴ
        = Vᴴᴴ * Sᴴ * Uᴴ := by rw [conjTranspose_conjTranspose, hS_herm]
      _ = (U * S * Vᴴ)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Ψᴴ := by rw [hUSV]
  have hUU : Uᴴ * U = diagonal (fun i => if σ i = 0 then (0 : ℂ) else 1) := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hσi : σ i = 0
    · simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      simp [U, hσi]
    · by_cases hσj : σ j = 0
      · simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        simp only [U, hσj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        by_cases hij : i = j
        · subst hij; exact absurd hσj hσi
        · simp [hij]
      · have hsum : ∑ r, Uᴴ i r * U r j =
            (σ i : ℂ)⁻¹ * (σ j : ℂ)⁻¹ * ((Ψ * V)ᴴ * (Ψ * V)) i j := by
          have hmul : ((Ψ * V)ᴴ * (Ψ * V)) i j = ∑ r, (Ψ * V)ᴴ i r * (Ψ * V) r j :=
            Matrix.mul_apply
          rw [hmul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Matrix.conjTranspose_apply]
          simp only [U, hσi, hσj, ↓reduceIte, Complex.star_def, map_mul, map_inv₀,
            Complex.conj_ofReal]
          ring
        rw [hsum, hPV]
        simp only [Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          have hσc : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσi
          have hdi : (d i : ℂ) = (σ i : ℂ) * (σ i : ℂ) := by
            rw [← Complex.ofReal_mul, hσ_sq i]
          simp only [↓reduceIte, hσi, hdi]
          calc (σ i : ℂ)⁻¹ * (σ i : ℂ)⁻¹ * ((σ i : ℂ) * (σ i : ℂ))
              = ((σ i : ℂ)⁻¹ * (σ i : ℂ)) * ((σ i : ℂ)⁻¹ * (σ i : ℂ)) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ hσc, one_mul]
        · simp [hij]
  let P : Matrix m m ℂ := U * S * Uᴴ
  let Q : Matrix m m ℂ := V * S * Vᴴ
  have hP_eq : P = (D * Uᴴ)ᴴ * (D * Uᴴ) := by
    calc P = U * (D * D) * Uᴴ := by rw [hDD]
      _ = (U * Dᴴ) * (D * Uᴴ) := by rw [hD_herm]; simp only [Matrix.mul_assoc]
      _ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hQ_eq : Q = (D * Vᴴ)ᴴ * (D * Vᴴ) := by
    calc Q = V * (D * D) * Vᴴ := by rw [hDD]
      _ = (V * Dᴴ) * (D * Vᴴ) := by rw [hD_herm]; simp only [Matrix.mul_assoc]
      _ = (D * Vᴴ)ᴴ * (D * Vᴴ) := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hSUS : S * (Uᴴ * U) * S = S * S := by
    rw [hUU, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    by_cases hσi : σ i = 0 <;> simp [hσi]
  have hPP : P * P = Ψ * Ψᴴ := by
    calc P * P
        = U * (S * (Uᴴ * U) * S) * Uᴴ := by simp only [P, Matrix.mul_assoc]
      _ = U * (S * S) * Uᴴ := by rw [hSUS]
      _ = (U * S) * (U * S)ᴴ := by simp only [conjTranspose_mul, hS_herm, Matrix.mul_assoc]
      _ = (Ψ * V) * (Ψ * V)ᴴ := by rw [hUS]
      _ = Ψ * (V * Vᴴ) * Ψᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Ψ * Ψᴴ := by rw [hV2, Matrix.mul_one]
  have hQQ : Q * Q = Ψᴴ * Ψ := by
    calc Q * Q
        = V * S * (Vᴴ * V) * S * Vᴴ := by simp only [Q, Matrix.mul_assoc]
      _ = V * (S * S) * Vᴴ := by rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun i => (d i : ℂ)) * Vᴴ := by rw [hSS]
      _ = Ψᴴ * Ψ := hH_eq.symm
  let Y : Matrix (m ⊕ m) (m ⊕ m) ℂ := Matrix.fromBlocks (D * Uᴴ) (D * Vᴴ) 0 0
  have hBlock : Matrix.fromBlocks P Ψ Ψᴴ Q = Yᴴ * Y := by
    have hY : Yᴴ = Matrix.fromBlocks (U * D) 0 (V * D) 0 := by
      simp only [Y, Matrix.fromBlocks_conjTranspose, conjTranspose_mul,
        conjTranspose_conjTranspose, conjTranspose_zero, hD_herm]
    rw [hY, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    congr 1
    · calc P = U * (D * D) * Uᴴ := by rw [hDD]
        _ = U * D * (D * Uᴴ) := by simp only [Matrix.mul_assoc]
    · calc Ψ = U * (D * D) * Vᴴ := by rw [hDD, hUSV]
        _ = U * D * (D * Vᴴ) := by simp only [Matrix.mul_assoc]
    · calc Ψᴴ = V * (D * D) * Uᴴ := by rw [hDD, hVSU]
        _ = V * D * (D * Uᴴ) := by simp only [Matrix.mul_assoc]
    · calc Q = V * (D * D) * Vᴴ := by rw [hDD]
        _ = V * D * (D * Vᴴ) := by simp only [Matrix.mul_assoc]
  refine ⟨P, Q, ?_, ?_, hPP, hQQ, ?_⟩
  · rw [hP_eq]; exact posSemidef_conjTranspose_mul_self' _
  · rw [hQ_eq]; exact posSemidef_conjTranspose_mul_self' _
  · rw [hBlock]; exact posSemidef_conjTranspose_mul_self' Y

private lemma dotProduct_kronecker_map_star_mulVec (Ψ X Y : Matrix m m ℂ) :
    star (Function.uncurry Ψ) ⬝ᵥ (X ⊗ₖ Y.map star) *ᵥ (Function.uncurry Ψ) =
      (Ψᴴ * X * Ψ * Yᴴ).trace := by
  have hL : star (Function.uncurry Ψ) ⬝ᵥ (X ⊗ₖ Y.map star) *ᵥ (Function.uncurry Ψ) =
      ∑ i : m, ∑ j : m, ∑ k : m, ∑ l : m,
        star (Ψ i j) * X i k * Ψ k l * star (Y j l) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Function.uncurry_apply_pair,
      Matrix.kroneckerMap_apply, Matrix.map_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    dsimp only [Function.uncurry]
    ring
  have hR : (Ψᴴ * X * Ψ * Yᴴ).trace =
      ∑ j : m, ∑ l : m, ∑ k : m, ∑ i : m,
        star (Ψ i j) * X i k * Ψ k l * star (Y j l) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
  rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  trans ∑ k : m, ∑ l : m, ∑ i : m, star (Ψ i j) * X i k * Ψ k l * star (Y j l)
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  · exact Finset.sum_comm

private lemma dotProduct_sum_mulVec {n κ : Type*} [Fintype n] (s : Finset κ)
    (F : κ → Matrix n n ℂ) (u v : n → ℂ) :
    u ⬝ᵥ (∑ i ∈ s, F i) *ᵥ v = ∑ i ∈ s, u ⬝ᵥ F i *ᵥ v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Matrix.add_mulVec, dotProduct_add, ih]

private lemma dotProduct_smul_mulVec {n : Type*} [Fintype n] (a : ℂ) (M : Matrix n n ℂ)
    (u v : n → ℂ) : u ⬝ᵥ (a • M) *ᵥ v = a * (u ⬝ᵥ M *ᵥ v) := by
  simp only [dotProduct, mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma normSq_uncurry (Ψ : Matrix m m ℂ) :
    normSq (Function.uncurry Ψ) = (Ψᴴ * Ψ).trace.re := by
  have h : star (Function.uncurry Ψ) ⬝ᵥ (Function.uncurry Ψ) = (Ψᴴ * Ψ).trace := by
    simp only [dotProduct, Fintype.sum_prod_type, Function.uncurry_apply_pair, Pi.star_apply,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  exact congrArg Complex.re h

private lemma energy_neg {n : Type*} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) :
    energy (-M) v = -energy M v := by
  simp only [energy, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]

private lemma energy_twoHalves (c : ι → ℝ) (A B : Matrix m m ℂ) (hB : B.IsHermitian)
    (C D : ι → Matrix m m ℂ) (Ψ : Matrix m m ℂ) :
    energy (twoHalves c A C B D) (Function.uncurry Ψ) =
      (A * (Ψ * Ψᴴ)).trace.re + (B * (Ψᴴ * Ψ)).trace.re +
        ∑ i, c i * (Ψᴴ * C i * Ψ * (D i)ᴴ).trace.re := by
  have h1 : (1 : Matrix m m ℂ).map star = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hA_term : star (Function.uncurry Ψ) ⬝ᵥ (A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ (Function.uncurry Ψ) =
      (A * (Ψ * Ψᴴ)).trace := by
    rw [← h1, dotProduct_kronecker_map_star_mulVec, conjTranspose_one, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hB_term : star (Function.uncurry Ψ) ⬝ᵥ ((1 : Matrix m m ℂ) ⊗ₖ B.map star) *ᵥ (Function.uncurry Ψ) =
      (B * (Ψᴴ * Ψ)).trace := by
    rw [dotProduct_kronecker_map_star_mulVec, Matrix.mul_one, hB.eq, Matrix.trace_mul_comm]
  have hval : star (Function.uncurry Ψ) ⬝ᵥ (twoHalves c A C B D) *ᵥ (Function.uncurry Ψ) =
      (A * (Ψ * Ψᴴ)).trace + (B * (Ψᴴ * Ψ)).trace +
        ∑ i, (c i : ℂ) * (Ψᴴ * C i * Ψ * (D i)ᴴ).trace := by
    simp only [twoHalves, Matrix.add_mulVec, dotProduct_add]
    rw [hA_term, hB_term, dotProduct_sum_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul_mulVec, dotProduct_kronecker_map_star_mulVec]
  have hre := congrArg Complex.re hval
  simpa only [energy, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using hre

/-- **Reflection positivity of the ground-state energy.** -/
theorem groundEnergy_twoHalves_ge [Nonempty m] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (A B : Matrix m m ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (C D : ι → Matrix m m ℂ) :
    groundEnergy (-twoHalves c A C A C) + groundEnergy (-twoHalves c B D B D)
      ≤ 2 * groundEnergy (-twoHalves c A C B D) := by
  have hhalf : (groundEnergy (-twoHalves c A C A C) + groundEnergy (-twoHalves c B D B D)) / 2 ≤
      groundEnergy (-twoHalves c A C B D) := by
    apply le_groundEnergy
    intro v
    let Ψ : Matrix m m ℂ := fun i j => v (i, j)
    have hv : Function.uncurry Ψ = v := by ext ⟨i, j⟩; rfl
    obtain ⟨P, Q, hP, hQ, hPP, hQQ, hBlock⟩ := exists_abs_blocks Ψ
    have hPh : Pᴴ = P := hP.1.eq
    have hQh : Qᴴ = Q := hQ.1.eq
    have hnp : normSq (Function.uncurry P) = normSq v := by
      rw [← hv, normSq_uncurry, normSq_uncurry, hPh, hPP, Matrix.trace_mul_comm]
    have hnq : normSq (Function.uncurry Q) = normSq v := by
      rw [← hv, normSq_uncurry, normSq_uncurry, hQh, hQQ]
    have hev : energy (twoHalves c A C B D) v =
        (A * (P * P)).trace.re + (B * (Q * Q)).trace.re +
          ∑ i, c i * (Ψᴴ * C i * Ψ * (D i)ᴴ).trace.re := by
      rw [← hv, energy_twoHalves c A B hB C D Ψ, hPP, hQQ]
    have hep : energy (twoHalves c A C A C) (Function.uncurry P) =
        2 * (A * (P * P)).trace.re +
          ∑ i, c i * (P * C i * P * (C i)ᴴ).trace.re := by
      rw [energy_twoHalves c A A hA C C P, hPh]
      ring
    have heq : energy (twoHalves c B D B D) (Function.uncurry Q) =
        2 * (B * (Q * Q)).trace.re +
          ∑ i, c i * (Q * D i * Q * (D i)ᴴ).trace.re := by
      rw [energy_twoHalves c B B hB D D Q, hQh]
      ring
    have hsum_le : 2 * ∑ i, c i * (Ψᴴ * C i * Ψ * (D i)ᴴ).trace.re ≤
        (∑ i, c i * (P * C i * P * (C i)ᴴ).trace.re) +
          (∑ i, c i * (Q * D i * Q * (D i)ᴴ).trace.re) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have htri := two_re_trace_le_of_fromBlocks_posSemidef P Q Ψ (C i) (D i) hBlock
      have hmul := mul_le_mul_of_nonneg_left htri (hc i)
      linarith
    have h2e : 2 * energy (twoHalves c A C B D) v ≤
        energy (twoHalves c A C A C) (Function.uncurry P) +
          energy (twoHalves c B D B D) (Function.uncurry Q) := by
      linarith
    have hgp : groundEnergy (-twoHalves c A C A C) * normSq v ≤
        -energy (twoHalves c A C A C) (Function.uncurry P) := by
      rw [← hnp, ← energy_neg]
      exact groundEnergy_mul_le _ (Function.uncurry P)
    have hgq : groundEnergy (-twoHalves c B D B D) * normSq v ≤
        -energy (twoHalves c B D B D) (Function.uncurry Q) := by
      rw [← hnq, ← energy_neg]
      exact groundEnergy_mul_le _ (Function.uncurry Q)
    rw [energy_neg]
    linarith
  linarith

end HoneycombXXZ
