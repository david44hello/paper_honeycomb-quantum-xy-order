-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.StripDefs
public import HoneycombXXZ.StatementsA

/-!
# Exact statement of Theorem 5.1 (proof elsewhere)
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

/-- **Theorem 5.1 (thermodynamic energy certificate of a strip state).** For every even width
`W ≥ 6`, all strip data, every bound `δ` of the transfer defect, all nominal values `e a` with errors
at most `ρ a`, and every permutation `π` of the spin axes: for `Δ ≥ 0` the bound for every even patch
length `L ≥ 10`, the affine ceilings for `0 ≤ Δ ≤ 1` and for `Δ ≥ 1`, the rotation inequality for
`0 ≤ Δ < 1`, and the optimal length: for `δ > 0` the length `√(16 / (3 δ))` minimizes, among all real
lengths `L > 0`, the two terms of the isotropic bound that depend on `L`. -/
def Statement51 : Prop :=
  (∀ (W : ℕ) (hW : 0 < W), Even W → 6 ≤ W → ∀ (S : StripData W) (δ : ℝ) (e ρ : Axis → ℝ),
    S.transferDefect ≤ δ → (∀ a, |S.referenceEnergy hW a - e a| ≤ ρ a) →
    ∀ (π : Equiv.Perm Axis) (L : ℕ), Even L → 10 ≤ L →
      (∀ Δ ε₀ : ℝ, 0 ≤ Δ → IsGroundEnergyDensity Δ ε₀ →
        ε₀ ≤ (e (π .X) + e (π .Y) + Δ * e (π .Z)) + (ρ (π .X) + ρ (π .Y) + Δ * ρ (π .Z))
          + 3 * (2 + Δ) / 4 * (L + 5) * δ + 12 * max 1 ((1 + Δ) / 2) / L) ∧
      ∀ r : ℝ, ρ .X + ρ .Y + ρ .Z + 9 / 4 * (L + 5) * δ + 12 / L ≤ r →
        (∀ Δ ε₀ : ℝ, 0 ≤ Δ → Δ ≤ 1 → IsGroundEnergyDensity Δ ε₀ →
          ε₀ ≤ (e (π .X) + e (π .Y) + r) + Δ * e (π .Z)) ∧
        ∀ Δ ε₀ : ℝ, 1 ≤ Δ → IsGroundEnergyDensity Δ ε₀ →
          ε₀ ≤ (e (π .X) + e (π .Y)) + Δ * (e (π .Z) + r)) ∧
  (∀ Δ ε₀ ε₁ : ℝ, 0 ≤ Δ → Δ < 1 → IsGroundEnergyDensity Δ ε₀ →
    IsGroundEnergyDensity (2 / (1 + Δ)) ε₁ → ε₀ ≤ (1 + Δ) / 2 * ε₁) ∧
  ∀ δ L : ℝ, 0 < δ → 0 < L →
    9 / 4 * (Real.sqrt (16 / (3 * δ)) + 5) * δ + 12 / Real.sqrt (16 / (3 * δ))
      ≤ 9 / 4 * (L + 5) * δ + 12 / L

end HoneycombXXZ
