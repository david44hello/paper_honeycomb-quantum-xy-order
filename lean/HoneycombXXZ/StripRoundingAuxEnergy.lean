-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripRoundingAuxBare
public import HoneycombXXZ.StripRoundingAuxGate

/-!
# The reference energies of the exact strip data
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

namespace Rounding

variable {D : StripInput 10} {χ : ℕ} {β γ : ℝ}

/-- The bound of the error of the reference energy for one axis. The first term is half of the one
in the paper: a signed permutation matrix of size four has only four entries. -/
def energyErr (γ ε : ℝ) : ℝ := 44 / 40 * ε + 1 / 10 * gateErr γ ε

/-- **The error of the reference energies.** -/
theorem abs_referenceEnergy_sub_le (hdim : ∀ i, D.dim i ≤ χ) (hβ' : ∀ i, D.gramBound i ≤ β)
    (hβ : β ≤ 3) (hγ : Real.sqrt (squareSum D.gateResidual) / 2 ^ 50 ≤ γ) (a : Axis) :
    |(stripData D).referenceEnergy (by norm_num) a - (D.energy (by norm_num) a : ℝ)|
      ≤ energyErr γ (entryBound χ β) := by
  set ε := entryBound χ β
  -- the two sums, bond by bond
  have h1 : |∑ b ∈ bareBonds 10, (((stripData D).bareValue (by norm_num) a b).re
      - -(D.bareSum (by norm_num) a b : ℝ) / (4 * 2 ^ 58))| ≤ 44 * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul (bareBonds 10) _ ε fun b hb => bare_close hdim hβ' hβ a hb
    rw [card_bareBonds, nsmul_eq_mul] at this
    exact_mod_cast this
  have h2 : |∑ b ∈ incidentBonds, (((stripData D).gateValue (by norm_num) a b).re
      - -(D.gateSum (by norm_num) a b : ℝ) / (4 * ((2 ^ 58) ^ 2 * (2 ^ 25) ^ 2)))|
      ≤ 4 * gateErr γ ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul incidentBonds (fun b =>
        |((stripData D).gateValue (by norm_num) a b).re
          - -(D.gateSum (by norm_num) a b : ℝ) / (4 * ((2 ^ 58) ^ 2 * (2 ^ 25) ^ 2))|)
      (1 / 4 * gateErr γ ε) fun b hb => by
        have h3 := gate_close hdim hβ' hβ hγ a hb
        rw [gateValue_eq D a hb, Complex.ofReal_re, gateSum_eq]
        have h4 : ∀ x y : ℝ, -1 / 4 * x - -((2 ^ 58) ^ 2 * (2 ^ 25) ^ 2 * y)
            / (4 * ((2 ^ 58) ^ 2 * (2 ^ 25) ^ 2)) = 1 / 4 * (y - x) := fun x y => by
          field_simp; ring
        rw [h4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        linarith
    rw [card_incidentBonds, nsmul_eq_mul] at this
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have h3 : (stripData D).referenceEnergy (by norm_num) a - (D.energy (by norm_num) a : ℝ)
      = 1 / 40 * (∑ b ∈ bareBonds 10, (((stripData D).bareValue (by norm_num) a b).re
          - -(D.bareSum (by norm_num) a b : ℝ) / (4 * 2 ^ 58))
        + ∑ b ∈ incidentBonds, (((stripData D).gateValue (by norm_num) a b).re
          - -(D.gateSum (by norm_num) a b : ℝ) / (4 * ((2 ^ 58) ^ 2 * (2 ^ 25) ^ 2)))) := by
    rw [StripData.referenceEnergy, StripInput.energy, Complex.add_re, Complex.re_sum,
      Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    push_cast
    ring
  rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40), energyErr]
  have h4 := abs_add_le (∑ b ∈ bareBonds 10, (((stripData D).bareValue (by norm_num) a b).re
          - -(D.bareSum (by norm_num) a b : ℝ) / (4 * 2 ^ 58)))
    (∑ b ∈ incidentBonds, (((stripData D).gateValue (by norm_num) a b).re
          - -(D.gateSum (by norm_num) a b : ℝ) / (4 * ((2 ^ 58) ^ 2 * (2 ^ 25) ^ 2))))
  linarith

/-- A simple bound of the iterated error. -/
theorem iterate_stepErr_le {χ β k : ℝ} {n : ℕ} (hβ : 0 ≤ β) (hk : 0 ≤ k)
    (h : 3 * β * (1 + n * k) + 3 * χ * Real.sqrt χ / 2 ^ 58 ≤ k) : (stepErr χ β)^[n] 0 ≤ n * k := by
  have key : ∀ j : ℕ, j ≤ n → (stepErr χ β)^[j] 0 ≤ j * k := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      rw [Function.iterate_succ_apply']
      have h2 : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le hj
      have h3 : (j : ℝ) * k ≤ n * k := mul_le_mul_of_nonneg_right h2 hk
      generalize (stepErr χ β)^[j] 0 = x at h1 ⊢
      unfold stepErr
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (h1.trans h3) hβ]
  exact key n le_rfl

end Rounding

end HoneycombXXZ
