-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs

@[expose] public section

/-!
# Certified Two-Sided Full Hexagon Excitation Bounds on the 12-Site Cluster

Proves `prop_7_2_hexagon_excitation_brackets_proof`:
1. Perturbative excitation positivity implies exact ground-state stationarity;
2. Rank-1 nullspace quotient PSD lemma (symmetric `B` with `B v = 0`, `v r ≠ 0`, and
   strictly positive-definite principal submatrix deleting row/column `r` is PSD with
   `ker B = span {v}`);
3. Certified Table 5 upper bounds on `F_exc - S_stat` for all four objectives.
-/

namespace HoneycombXY

open scoped Matrix BigOperators

private lemma rank_one_quotient_psd
    {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : Fin (m + 1) → ℝ)
    (r : Fin (m + 1))
    (hsymm : B.IsSymm)
    (hBv : B.mulVec v = 0)
    (hvr : v r ≠ 0)
    (hSub : (B.submatrix r.succAbove r.succAbove).PosDef) :
    (∀ x : Fin (m + 1) → ℝ, 0 ≤ dotProduct x (B.mulVec x)) ∧
    (∀ x : Fin (m + 1) → ℝ, B.mulVec x = 0 ↔ ∃ c : ℝ, x = c • v) := by
  have hvB : ∀ x : Fin (m + 1) → ℝ, dotProduct v (B.mulVec x) = 0 := by
    intro x
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq,
      dotProduct_comm, hBv, dotProduct_zero]
  have hquad_eq : ∀ x : Fin (m + 1) → ℝ,
      let y : Fin (m + 1) → ℝ := x - (x r / v r) • v
      let z : Fin m → ℝ := fun i => y (r.succAbove i)
      dotProduct x (B.mulVec x) =
        dotProduct z ((B.submatrix r.succAbove r.succAbove).mulVec z) := by
    intro x
    dsimp only
    set c : ℝ := x r / v r
    set y : Fin (m + 1) → ℝ := x - c • v
    set z : Fin m → ℝ := fun i => y (r.succAbove i)
    have hyr : y r = 0 := by
      simp only [y, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hvr]
      ring
    have hBy : B.mulVec y = B.mulVec x := by
      simp only [y, Matrix.mulVec_sub, Matrix.mulVec_smul, hBv, smul_zero, sub_zero]
    have hxy : dotProduct x (B.mulVec x) = dotProduct y (B.mulVec y) := by
      rw [hBy]
      simp only [y, sub_dotProduct, smul_dotProduct, smul_eq_mul, hvB x, mul_zero, sub_zero]
    rw [hxy]
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, z]
    rw [Fin.sum_univ_succAbove _ r, hyr, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Fin.sum_univ_succAbove _ r, hyr, mul_zero, zero_add]
  refine ⟨?_, ?_⟩
  · intro x
    rw [hquad_eq x]
    set z : Fin m → ℝ := fun i => (x - (x r / v r) • v) (r.succAbove i)
    by_cases hz : z = 0
    · simp [hz]
    · exact le_of_lt (by simpa only [star_trivial] using hSub.dotProduct_mulVec_pos hz)
  · intro x
    constructor
    · intro hBx
      set c : ℝ := x r / v r
      set y : Fin (m + 1) → ℝ := x - c • v
      set z : Fin m → ℝ := fun i => y (r.succAbove i)
      have hquad0 : dotProduct z ((B.submatrix r.succAbove r.succAbove).mulVec z) = 0 := by
        rw [← hquad_eq x, hBx, dotProduct_zero]
      have hz0 : z = 0 := by
        by_contra hne
        have hpos : 0 < dotProduct z ((B.submatrix r.succAbove r.succAbove).mulVec z) := by
          simpa only [star_trivial] using hSub.dotProduct_mulVec_pos hne
        linarith
      have hy0 : y = 0 := by
        ext k
        refine Fin.succAboveCases r ?_ ?_ k
        · simp only [y, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          field_simp [hvr]
          ring
        · intro i
          exact congrFun hz0 i
      refine ⟨c, ?_⟩
      exact sub_eq_zero.mp hy0
    · rintro ⟨c, rfl⟩
      rw [Matrix.mulVec_smul, hBv, smul_zero]

theorem prop_7_2_hexagon_excitation_brackets_proof (H : HexagonBracketCertData) :
    (∀ s q : ℝ, (∀ t : ℝ, 0 ≤ t * s + t ^ 2 * q) → s = 0) ∧
    (∀ {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : Fin (m + 1) → ℝ)
      (r : Fin (m + 1)),
      B.IsSymm →
      B.mulVec v = 0 →
      v r ≠ 0 →
      (B.submatrix r.succAbove r.succAbove).PosDef →
      (∀ x : Fin (m + 1) → ℝ, 0 ≤ dotProduct x (B.mulVec x)) ∧
      (∀ x : Fin (m + 1) → ℝ, B.mulVec x = 0 ↔ ∃ c : ℝ, x = c • v)) ∧
    (H.F_exc 0 - H.S_stat 0 < (820 / 10000000000 : ℝ)) ∧
    (H.F_exc 1 - H.S_stat 1 < (533 / 10000000000 : ℝ)) ∧
    (H.F_exc 2 - H.S_stat 2 < (591 / 10000000000 : ℝ)) ∧
    (H.F_exc 3 - H.S_stat 3 < (495 / 10000000000 : ℝ)) := by
  refine ⟨?_, fun B v r => rank_one_quotient_psd B v r, ?_, ?_, ?_, ?_⟩
  · intro s q h
    by_contra hs
    set M : ℝ := |q| + 1
    have hM : 0 < M := by positivity
    have hq_le : q ≤ M := by linarith [le_abs_self q]
    set t : ℝ := -s / (2 * M)
    have ht := h t
    have hval : t * s + t ^ 2 * q ≤ -(s ^ 2 / (4 * M)) := by
      have h1 : t ^ 2 * q ≤ t ^ 2 * M := mul_le_mul_of_nonneg_left hq_le (sq_nonneg t)
      have h2 : t * s + t ^ 2 * M = -(s ^ 2 / (4 * M)) := by
        simp only [t]
        field_simp [ne_of_gt hM]
        ring
      linarith
    have hpos : 0 < s ^ 2 / (4 * M) := div_pos (sq_pos_of_ne_zero hs) (by linarith)
    linarith
  · linarith [H.hSF_bounds.1]
  · linarith [H.hSF_bounds.2.1]
  · linarith [H.hSF_bounds.2.2.1]
  · linarith [H.hSF_bounds.2.2.2]

end HoneycombXY
