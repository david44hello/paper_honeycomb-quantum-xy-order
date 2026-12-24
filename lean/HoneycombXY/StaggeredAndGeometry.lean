-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs

@[expose] public section

/-!
# Staggered-Frame Pullback, Bond XXZ Spectrum, Spin-Rotation Identity, and Seam Geometry

Proves `sec_5_1_staggered_frame_and_geometry_proof`:
1. Exact staggered-frame pullback of the two-site XXZ bond Hamiltonian under `I ⊗ σʸ`;
2. Skew-symmetry `J_yᵀ = -J_y`;
3. Exact global `π/2` spin-rotation average identity on a single bond;
4. Exact single-bond XXZ Rayleigh-quotient bounds, operator norm, and spectral width;
5. Cardinality and row-disjointness of the 8-site brick-wall seam-gate support for `W ≥ 4`.
-/

namespace HoneycombXY

open scoped Matrix BigOperators ComplexOrder

private lemma kron2_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A B * kron2 C D = kron2 (A * C) (B * D) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.mul_apply, kron2, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma kron2_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron2 A B).conjTranspose = kron2 A.conjTranspose B.conjTranspose := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.conjTranspose_apply, kron2, Matrix.of_apply, star_mul']

private lemma kron2_smul_both (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 (c • A) (c • B) = (c * c) • kron2 A B := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [kron2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma kron2_add_right (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A (B + C) = kron2 A B + kron2 A C := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [kron2, Matrix.of_apply, Matrix.add_apply]
  ring

private lemma kron2_neg_right (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A (-B) = -kron2 A B := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [kron2, Matrix.of_apply, Matrix.neg_apply]
  ring

private lemma kron2_neg_left (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 (-A) B = -kron2 A B := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [kron2, Matrix.of_apply, Matrix.neg_apply]
  ring

private lemma bondHam_eq_pauli (Δ : ℝ) :
    bondHam Δ = (1 / 4 : ℂ) • (kron2 pauliX pauliX + kron2 pauliY pauliY
      + (Δ : ℂ) • kron2 pauliZ pauliZ) := by
  unfold bondHam spinX spinY spinZ
  rw [kron2_smul_both, kron2_smul_both, kron2_smul_both]
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma inv_sqrt_two_sq_complex :
    ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = (1 / 2 : ℂ) := by
  have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [inv_pow, h2, one_div]

private lemma pauliY_conjTranspose : pauliY.conjTranspose = pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

private lemma pauliY_conj_pauliX : pauliY * pauliX * pauliY = -pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliY_conj_pauliY : pauliY * pauliY * pauliY = pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliY_conj_pauliZ : pauliY * pauliZ * pauliY = -pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliZ, pauliY, Matrix.mul_apply, Fin.sum_univ_two]

private lemma skewJy_eq_I_pauliY : skewJy = Complex.I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewJy, pauliY]

private lemma rotX_conj_pauliX : rotXPiHalf.conjTranspose * pauliX * rotXPiHalf = pauliX := by
  have hsq := inv_sqrt_two_sq_complex
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotXPiHalf, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [hsq] <;> ring

private lemma rotX_conj_pauliY : rotXPiHalf.conjTranspose * pauliY * rotXPiHalf = -pauliZ := by
  have hsq := inv_sqrt_two_sq_complex
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotXPiHalf, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    ring_nf <;> simp [hsq] <;> ring

private lemma rotX_conj_pauliZ : rotXPiHalf.conjTranspose * pauliZ * rotXPiHalf = pauliY := by
  have hsq := inv_sqrt_two_sq_complex
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotXPiHalf, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    ring_nf <;> simp [hsq] <;> ring

private lemma rotY_conj_pauliX : rotYPiHalf.conjTranspose * pauliX * rotYPiHalf = pauliZ := by
  have hsq := inv_sqrt_two_sq_complex
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotYPiHalf, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    ring_nf <;> simp [hsq]

private lemma rotY_conj_pauliY : rotYPiHalf.conjTranspose * pauliY * rotYPiHalf = pauliY := by
  have hsq := inv_sqrt_two_sq_complex
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotYPiHalf, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [hsq] <;> ring

private lemma rotY_conj_pauliZ : rotYPiHalf.conjTranspose * pauliZ * rotYPiHalf = -pauliX := by
  have hsq := inv_sqrt_two_sq_complex
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotYPiHalf, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    ring_nf <;> simp [hsq]

private lemma bondHam_apply_00 (Δ : ℝ) : bondHam Δ (0, 0) (0, 0) = ((Δ / 4 : ℝ) : ℂ) := by
  rw [bondHam_eq_pauli]; simp [kron2, pauliX, pauliY, pauliZ]; ring
private lemma bondHam_apply_11 (Δ : ℝ) : bondHam Δ (1, 1) (1, 1) = ((Δ / 4 : ℝ) : ℂ) := by
  rw [bondHam_eq_pauli]; simp [kron2, pauliX, pauliY, pauliZ]; ring
private lemma bondHam_apply_01_01 (Δ : ℝ) : bondHam Δ (0, 1) (0, 1) = ((-(Δ / 4) : ℝ) : ℂ) := by
  rw [bondHam_eq_pauli]; simp [kron2, pauliX, pauliY, pauliZ]; ring
private lemma bondHam_apply_10_10 (Δ : ℝ) : bondHam Δ (1, 0) (1, 0) = ((-(Δ / 4) : ℝ) : ℂ) := by
  rw [bondHam_eq_pauli]; simp [kron2, pauliX, pauliY, pauliZ]; ring
private lemma bondHam_apply_01_10 (Δ : ℝ) : bondHam Δ (0, 1) (1, 0) = ((1 / 2 : ℝ) : ℂ) := by
  rw [bondHam_eq_pauli]; simp [kron2, pauliX, pauliY, pauliZ]; ring
private lemma bondHam_apply_10_01 (Δ : ℝ) : bondHam Δ (1, 0) (0, 1) = ((1 / 2 : ℝ) : ℂ) := by
  rw [bondHam_eq_pauli]; simp [kron2, pauliX, pauliY, pauliZ]; ring

private lemma bondHam_off_zero (Δ : ℝ) (p q : Fin 2 × Fin 2)
    (h1 : p ≠ q) (h2 : ¬(p = (0, 1) ∧ q = (1, 0))) (h3 : ¬(p = (1, 0) ∧ q = (0, 1))) :
    bondHam Δ p q = 0 := by
  rcases p with ⟨i1, i2⟩; rcases q with ⟨j1, j2⟩
  rw [bondHam_eq_pauli]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp_all [kron2, pauliX, pauliY, pauliZ]

private lemma bondHam_quad_re (Δ : ℝ) (v : Fin 2 × Fin 2 → ℂ) :
    (star v ⬝ᵥ (bondHam Δ).mulVec v).re =
      (Δ / 4) * ((v (0, 0)).re ^ 2 + (v (0, 0)).im ^ 2 + (v (1, 1)).re ^ 2 + (v (1, 1)).im ^ 2)
      + ((2 - Δ) / 8) * (((v (0, 1)).re + (v (1, 0)).re) ^ 2 + ((v (0, 1)).im + (v (1, 0)).im) ^ 2)
      + (-(2 + Δ) / 8) * (((v (0, 1)).re - (v (1, 0)).re) ^ 2 + ((v (0, 1)).im - (v (1, 0)).im) ^ 2) := by
  have hz := bondHam_off_zero Δ
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    bondHam_apply_00, bondHam_apply_11, bondHam_apply_01_01, bondHam_apply_10_10,
    bondHam_apply_01_10, bondHam_apply_10_01]
  have h00_01 : bondHam Δ (0, 0) (0, 1) = 0 := hz (0, 0) (0, 1) (by decide) (by decide) (by decide)
  have h00_10 : bondHam Δ (0, 0) (1, 0) = 0 := hz (0, 0) (1, 0) (by decide) (by decide) (by decide)
  have h00_11 : bondHam Δ (0, 0) (1, 1) = 0 := hz (0, 0) (1, 1) (by decide) (by decide) (by decide)
  have h01_00 : bondHam Δ (0, 1) (0, 0) = 0 := hz (0, 1) (0, 0) (by decide) (by decide) (by decide)
  have h01_11 : bondHam Δ (0, 1) (1, 1) = 0 := hz (0, 1) (1, 1) (by decide) (by decide) (by decide)
  have h10_00 : bondHam Δ (1, 0) (0, 0) = 0 := hz (1, 0) (0, 0) (by decide) (by decide) (by decide)
  have h10_11 : bondHam Δ (1, 0) (1, 1) = 0 := hz (1, 0) (1, 1) (by decide) (by decide) (by decide)
  have h11_00 : bondHam Δ (1, 1) (0, 0) = 0 := hz (1, 1) (0, 0) (by decide) (by decide) (by decide)
  have h11_01 : bondHam Δ (1, 1) (0, 1) = 0 := hz (1, 1) (0, 1) (by decide) (by decide) (by decide)
  have h11_10 : bondHam Δ (1, 1) (1, 0) = 0 := hz (1, 1) (1, 0) (by decide) (by decide) (by decide)
  rw [h00_01, h00_10, h00_11, h01_00, h01_11, h10_00, h10_11, h11_00, h11_01, h11_10]
  simp only [zero_mul, add_zero, zero_add, Pi.star_apply, Complex.star_def,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma vec_normSq_re (v : Fin 2 × Fin 2 → ℂ) :
    (star v ⬝ᵥ v).re =
      (v (0, 0)).re ^ 2 + (v (0, 0)).im ^ 2
      + (v (1, 1)).re ^ 2 + (v (1, 1)).im ^ 2
      + (1 / 2 : ℝ) * (((v (0, 1)).re + (v (1, 0)).re) ^ 2 + ((v (0, 1)).im + (v (1, 0)).im) ^ 2)
      + (1 / 2 : ℝ) * (((v (0, 1)).re - (v (1, 0)).re) ^ 2 + ((v (0, 1)).im - (v (1, 0)).im) ^ 2) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

theorem sec_5_1_staggered_frame_and_geometry_proof (Δ : ℝ) :
    (bondOddY.conjTranspose * bondHam Δ * bondOddY
      = (-(1 / 4 : ℂ)) •
        (kron2 pauliX pauliX
          + kron2 skewJy skewJy
          + (Δ : ℂ) • kron2 pauliZ pauliZ)) ∧
    (skewJy.transpose = -skewJy) ∧
    (0 ≤ Δ →
      ((1 / 2 : ℂ) • (bondRotX.conjTranspose * bondHam Δ * bondRotX
        + bondRotY.conjTranspose * bondHam Δ * bondRotY))
      = (((1 + Δ) / 2 : ℝ) : ℂ) • bondHam (2 / (1 + Δ))) ∧
    (0 ≤ Δ →
      let lmin := -(2 + Δ) / 4
      let lmax := max (Δ / 4) ((2 - Δ) / 4)
      (∀ v : Fin 2 × Fin 2 → ℂ,
        (lmin : ℝ) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (bondHam Δ).mulVec v).re ∧
        (star v ⬝ᵥ (bondHam Δ).mulVec v).re ≤ (lmax : ℝ) * (star v ⬝ᵥ v).re) ∧
      max |lmin| |lmax| = (2 + Δ) / 4 ∧
      lmax - lmin = max (1 : ℝ) ((1 + Δ) / 2)) ∧
    (seamGateSupport.card = 8 ∧
      (∀ u ∈ seamGateSupport, -2 ≤ u.2 ∧ u.2 ≤ 1) ∧
      (∀ W : ℤ, 4 ≤ W →
        ∀ u ∈ seamGateSupport, ∀ v ∈ seamGateSupport,
          (u.1, u.2 + W) ≠ v)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bondHam_eq_pauli, bondOddY, kron2_conjTranspose, Matrix.conjTranspose_one,
      pauliY_conjTranspose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      kron2_mul, one_mul, mul_one, pauliY_conj_pauliX, pauliY_conj_pauliY, pauliY_conj_pauliZ,
      kron2_neg_right, skewJy_eq_I_pauliY, kron2_smul_both, Complex.I_mul_I]
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [skewJy]
  · intro hΔ
    have h1Δ : (1 + Δ : ℝ) ≠ 0 := by linarith
    have hprod : (((1 + Δ) / 2 : ℝ) : ℂ) * ((2 / (1 + Δ) : ℝ) : ℂ) = 1 := by
      have : ((1 + Δ) / 2 : ℝ) * (2 / (1 + Δ) : ℝ) = 1 := by field_simp [h1Δ]
      exact_mod_cast this
    rw [bondHam_eq_pauli Δ, bondHam_eq_pauli (2 / (1 + Δ)), bondRotX, bondRotY,
      kron2_conjTranspose, kron2_conjTranspose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      kron2_mul, rotX_conj_pauliX, rotX_conj_pauliY, rotX_conj_pauliZ,
      rotY_conj_pauliX, rotY_conj_pauliY, rotY_conj_pauliZ,
      kron2_neg_right, kron2_neg_left, neg_neg]
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : (((1 + Δ) / 2 : ℝ) : ℂ) = (1 + (Δ : ℂ)) / 2 := by push_cast; ring
    linear_combination
      -(1 / 4 : ℂ) * kron2 pauliX pauliX (i1, i2) (j1, j2) * h1
      - (1 / 4 : ℂ) * kron2 pauliY pauliY (i1, i2) (j1, j2) * h1
      - (1 / 4 : ℂ) * kron2 pauliZ pauliZ (i1, i2) (j1, j2) * hprod
  · intro hΔ
    refine ⟨?_, ?_, ?_⟩
    · intro v
      rw [bondHam_quad_re, vec_normSq_re]
      constructor
      · have h1 : 0 ≤ ((2 + 2 * Δ) / 4) *
            ((v (0, 0)).re ^ 2 + (v (0, 0)).im ^ 2 + (v (1, 1)).re ^ 2 + (v (1, 1)).im ^ 2) := by
          positivity
        have h2 : 0 ≤ (1 / 2 : ℝ) *
            (((v (0, 1)).re + (v (1, 0)).re) ^ 2 + ((v (0, 1)).im + (v (1, 0)).im) ^ 2) := by
          positivity
        linarith
      · set M := max (Δ / 4) ((2 - Δ) / 4)
        have hM1 : Δ / 4 ≤ M := le_max_left _ _
        have hM2 : (2 - Δ) / 4 ≤ M := le_max_right _ _
        have hM3 : -(2 + Δ) / 4 ≤ M := by linarith
        have ha : 0 ≤ (M - Δ / 4) *
            ((v (0, 0)).re ^ 2 + (v (0, 0)).im ^ 2 + (v (1, 1)).re ^ 2 + (v (1, 1)).im ^ 2) :=
          mul_nonneg (sub_nonneg.mpr hM1) (by positivity)
        have hb : 0 ≤ ((M - (2 - Δ) / 4) / 2) *
            (((v (0, 1)).re + (v (1, 0)).re) ^ 2 + ((v (0, 1)).im + (v (1, 0)).im) ^ 2) :=
          mul_nonneg (div_nonneg (sub_nonneg.mpr hM2) (by norm_num)) (by positivity)
        have hc : 0 ≤ ((M - (-(2 + Δ) / 4)) / 2) *
            (((v (0, 1)).re - (v (1, 0)).re) ^ 2 + ((v (0, 1)).im - (v (1, 0)).im) ^ 2) :=
          mul_nonneg (div_nonneg (sub_nonneg.mpr hM3) (by norm_num)) (by positivity)
        linarith
    · have hlmin : |-(2 + Δ) / 4| = (2 + Δ) / 4 := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [hlmin, max_eq_left]
      rw [abs_le]
      constructor
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact max_le (by linarith) (by linarith)
    · rcases le_total Δ 1 with hle | hge
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
  · refine ⟨by decide, by decide, ?_⟩
    intro W hW u hu v hv heq
    have hrow : ∀ w ∈ seamGateSupport, -2 ≤ w.2 ∧ w.2 ≤ 1 := by decide
    have hu2 := hrow u hu
    have hv2 := hrow v hv
    have hy : u.2 + W = v.2 := congrArg Prod.snd heq
    omega

end HoneycombXY
