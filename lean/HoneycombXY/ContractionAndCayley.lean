-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs

@[expose] public section

/-!
# Exact Fixed-Point Contraction, Channel-Defect, and Cayley-Inverse Bounds

Proves `lem_5_2_contraction_and_cayley_proof`:
1. Gram defect `b_i`, reset bound `2 b_i / (1 + b_i) ≤ 2 b_i`, `1 + √(1 + b_i) ≤ 3`,
   and single-site transfer-defect inequality;
2. Nonnegativity and inductive step of the `5W`-step contraction recurrence `e_t` and `ε_entry`;
3. Skew-symmetric Cayley invertibility norm bound `‖(I + Ω) v‖² ≥ ‖v‖²` and per-axis `ρ_a` assembly.
-/

namespace HoneycombXY

open scoped Matrix

private lemma contractionErrRec_nonneg {bmax dVirt U : ℝ}
    (hb : 0 ≤ bmax) (hd : 0 ≤ dVirt) (hU : 0 < U) :
    ∀ t : ℕ, 0 ≤ contractionErrRec bmax dVirt U t
  | 0 => le_refl 0
  | t + 1 => by
    have ht := contractionErrRec_nonneg hb hd hU t
    simp only [contractionErrRec]
    have h1 : 0 ≤ 3 * bmax * (1 + contractionErrRec bmax dVirt U t) := by positivity
    have h2 : 0 ≤ 3 * dVirt * Real.sqrt dVirt / U := by positivity
    linarith

theorem lem_5_2_contraction_and_cayley_proof
    {n : ℕ} (C : ContractionNormData n) :
    let bi := (C.normR_F + C.dIn) / C.U
    let Ecut := contractionErrRec C.bMax C.dVirt C.U (5 * C.W)
    let εEntry := 2 * Ecut + Ecut ^ 2 + C.dVirt ^ 2 / (2 * C.U)
    let ηPair := 8 * εEntry
    let ηSide := 32 * Real.sqrt 32 * εEntry
    let ηProd := 2 * ηSide + ηSide ^ 2
    let ηGate := (2 + C.εgate) * C.εgate
    let ρa := ((6 * (C.W : ℝ) - 16) / (16 * (C.W : ℝ))) * ηPair
      + (1 / (C.W : ℝ)) * (ηGate + (1 + C.εgate) ^ 2 * ηProd)
    (0 ≤ bi ∧ 2 * bi / (1 + bi) ≤ 2 * bi ∧
      1 + Real.sqrt (1 + bi) ≤ 3 ∧
      (C.normN_F / C.U + C.dVirt * (1 + Real.sqrt (1 + bi)) / C.U) * Real.sqrt C.dOut + 3 * bi
        ≤ ((C.normN_F + 3 * C.dVirt) * Real.sqrt C.dOut) / C.U + 3 * bi) ∧
    (0 ≤ Ecut ∧ 0 ≤ εEntry ∧
      (∀ t : ℕ, contractionErrRec C.bMax C.dVirt C.U (t + 1)
        = contractionErrRec C.bMax C.dVirt C.U t
          + 3 * C.bMax * (1 + contractionErrRec C.bMax C.dVirt C.U t)
          + 3 * C.dVirt * Real.sqrt C.dVirt / C.U)) ∧
    (∀ v : Fin n → ℝ,
      dotProduct v v ≤ dotProduct (((1 : Matrix (Fin n) (Fin n) ℝ) + C.Ωskew).mulVec v)
        (((1 : Matrix (Fin n) (Fin n) ℝ) + C.Ωskew).mulVec v)) ∧
    (((6 * (C.W : ℝ) - 16) / (4 * (C.W : ℝ))) * (ηPair / 4)
      + (16 / (4 * (C.W : ℝ))) * ((ηGate + (1 + C.εgate) ^ 2 * ηProd) / 4) = ρa) := by
  have hbi_nonneg : 0 ≤ (C.normR_F + C.dIn) / C.U :=
    div_nonneg (add_nonneg C.hR_nonneg C.hdIn_nonneg) (le_of_lt C.hU_pos)
  have hbmax_nonneg : 0 ≤ C.bMax := le_trans hbi_nonneg C.hb_i_le
  have hsqrt_le : Real.sqrt (1 + (C.normR_F + C.dIn) / C.U) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [C.hb_i_small]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hbi_nonneg, ?_, by linarith, ?_⟩
    · rw [div_le_iff₀ (by linarith)]
      nlinarith
    · have h1 : C.dVirt * (1 + Real.sqrt (1 + (C.normR_F + C.dIn) / C.U)) / C.U
          ≤ C.dVirt * 3 / C.U := by
        apply div_le_div_of_nonneg_right _ (le_of_lt C.hU_pos)
        exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt C.hdVirt_pos)
      have h2 : (C.normN_F / C.U + C.dVirt * (1 + Real.sqrt (1 + (C.normR_F + C.dIn) / C.U)) / C.U)
          * Real.sqrt C.dOut
          ≤ (C.normN_F / C.U + C.dVirt * 3 / C.U) * Real.sqrt C.dOut := by
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have h3 : (C.normN_F / C.U + C.dVirt * 3 / C.U) * Real.sqrt C.dOut
          = ((C.normN_F + 3 * C.dVirt) * Real.sqrt C.dOut) / C.U := by ring
      linarith
  · have hEcut : 0 ≤ contractionErrRec C.bMax C.dVirt C.U (5 * C.W) :=
      contractionErrRec_nonneg hbmax_nonneg (le_of_lt C.hdVirt_pos) C.hU_pos (5 * C.W)
    refine ⟨hEcut, ?_, fun _ => rfl⟩
    have hU := C.hU_pos
    have hd := C.hdVirt_pos
    positivity
  · intro v
    have hskew : dotProduct v (C.Ωskew.mulVec v) = 0 := by
      have h1 : dotProduct v (C.Ωskew.mulVec v) = dotProduct (C.Ωskew.transpose.mulVec v) v := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [C.hΩ_skew, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm] at h1
      rw [dotProduct_comm] at h1
      linarith
    have hsq : 0 ≤ dotProduct (C.Ωskew.mulVec v) (C.Ωskew.mulVec v) := by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hexp :
        dotProduct (((1 : Matrix (Fin n) (Fin n) ℝ) + C.Ωskew).mulVec v)
          (((1 : Matrix (Fin n) (Fin n) ℝ) + C.Ωskew).mulVec v)
        = dotProduct v v + 2 * dotProduct v (C.Ωskew.mulVec v)
          + dotProduct (C.Ωskew.mulVec v) (C.Ωskew.mulVec v) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_dotProduct, dotProduct_add, dotProduct_add]
      rw [dotProduct_comm (C.Ωskew.mulVec v) v]
      ring
    linarith
  · have hW : (C.W : ℝ) ≠ 0 := by
      exact_mod_cast (by have := C.hW_ge; omega : C.W ≠ 0)
    field_simp [hW]
    ring

end HoneycombXY
