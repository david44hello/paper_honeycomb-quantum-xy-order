-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs

@[expose] public section

/-!
# Exact Integer `C_{6v} × SU(2)` Reduction and Bipartite Marshall Positivity

Proves `prop_7_1_c6v_su2_marshall_proof`:
1. `D_6` character integrality, vanishing on reflections, and exact orthogonality for `E₁, E₂`;
2. Even-index Riordan numbers `R(0)=1, R(2)=1, R(4)=3, R(6)=15, R(8)=91`;
3. Bipartite Marshall gauge transformation `U_B^{(z)} h_{uv}(Δ) U_B^{(z)†}` with real nonpositive
   off-diagonal `Z`-basis entries and `σᶻ σˣ σᶻ = -σˣ`.
-/

namespace HoneycombXY

open scoped Matrix BigOperators

private lemma kron2_mul' (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A B * kron2 C D = kron2 (A * C) (B * D) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.mul_apply, kron2, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma kron2_conjTranspose' (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron2 A B).conjTranspose = kron2 A.conjTranspose B.conjTranspose := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.conjTranspose_apply, kron2, Matrix.of_apply, star_mul']

private lemma kron2_neg_right' (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A (-B) = -kron2 A B := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [kron2, Matrix.of_apply, Matrix.neg_apply]
  ring

private lemma pauliZ_conjTranspose : pauliZ.conjTranspose = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

private lemma pauliZ_conj_pauliX : pauliZ * pauliX * pauliZ = -pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZ_conj_pauliY : pauliZ * pauliY * pauliZ = -pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZ_conj_pauliZ : pauliZ * pauliZ * pauliZ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZ_conj_spinX : pauliZ * spinX * pauliZ = -spinX := by
  simp only [spinX, Matrix.mul_smul, Matrix.smul_mul, pauliZ_conj_pauliX, smul_neg]

private lemma pauliZ_conj_spinY : pauliZ * spinY * pauliZ = -spinY := by
  simp only [spinY, Matrix.mul_smul, Matrix.smul_mul, pauliZ_conj_pauliY, smul_neg]

private lemma pauliZ_conj_spinZ : pauliZ * spinZ * pauliZ = spinZ := by
  simp only [spinZ, Matrix.mul_smul, Matrix.smul_mul, pauliZ_conj_pauliZ]

theorem prop_7_1_c6v_su2_marshall_proof (Δ : ℝ) :
    (∀ g : DihedralGroup 6,
      charE1 g ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) ∧
      charE2 g ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) ∧
    (∀ k : ZMod 6, charE1 (DihedralGroup.sr k) = 0 ∧ charE2 (DihedralGroup.sr k) = 0) ∧
    ((∑ g : DihedralGroup 6, charE1 g ^ 2) = 12 ∧
      (∑ g : DihedralGroup 6, charE2 g ^ 2) = 12 ∧
      (∑ g : DihedralGroup 6, charE1 g * charE2 g) = 0) ∧
    (riordan 0 = 1 ∧ riordan 2 = 1 ∧ riordan 4 = 3 ∧ riordan 6 = 15 ∧ riordan 8 = 91) ∧
    (bondGaugeZ * bondHam Δ * bondGaugeZ.conjTranspose
      = -(kron2 spinX spinX + kron2 spinY spinY)
        + (Δ : ℂ) • kron2 spinZ spinZ) ∧
    (∀ p q : Fin 2 × Fin 2, p ≠ q →
      let Htilde := bondGaugeZ * bondHam Δ * bondGaugeZ.conjTranspose
      (Htilde p q).im = 0 ∧ (Htilde p q).re ≤ 0) ∧
    (pauliZ * pauliX * pauliZ = -pauliX) := by
  have hgauge : bondGaugeZ * bondHam Δ * bondGaugeZ.conjTranspose
      = -(kron2 spinX spinX + kron2 spinY spinY)
        + (Δ : ℂ) • kron2 spinZ spinZ := by
    rw [bondGaugeZ, bondHam, kron2_conjTranspose', Matrix.conjTranspose_one, pauliZ_conjTranspose]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      kron2_mul', one_mul, mul_one, pauliZ_conj_spinX, pauliZ_conj_spinY, pauliZ_conj_spinZ,
      kron2_neg_right']
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨by decide, by decide, by decide, by decide, hgauge, ?_, pauliZ_conj_pauliX⟩
  · intro p q hpq
    rw [hgauge]
    rcases p with ⟨i1, i2⟩
    rcases q with ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp_all [kron2, spinX, spinY, spinZ, pauliX, pauliY, pauliZ]

end HoneycombXY
