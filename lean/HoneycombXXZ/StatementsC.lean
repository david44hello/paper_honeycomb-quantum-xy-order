-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.Circuits
public import HoneycombXXZ.Caps

/-!
# Exact statement of Theorem 6.2 (proof elsewhere)
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

/-- **Theorem 6.2(1).** For every `Δ ∈ [2, 11/4]` every periodic-limit ground state has the squared
Néel order parameter `m_Z² > 1/25 - (1919/1000) (1/50) = 81/50000`. The two named checks are the
exact energy of the three-layer circuit and the enclosures of two integrals. -/
def Statement62Part1 : Prop :=
  CircuitCheck .Z pointCircuit (-2 * pointX) (-pointZ) → AxisPointCheck →
    ∀ Δ : ℝ, 2 ≤ Δ → Δ ≤ 11 / 4 → ∀ ω : State, IsPeriodicLimit Δ ω →
      ∃ m : ℝ, IsOrderParameter ω .Z m ∧ 1 / 25 - 1919 / 1000 * (1 / 50) < m

/-- **Theorem 6.2(2).** The integral `I_BZ` (its integrand grows only like `1/|k|` at `k = 0`) is below
`31/20`, and for every `Δ ≥ 11/4` every
periodic-limit ground state has
`m_Z² ≥ 1/4 - I_BZ / √(24 (Δ - 1)) ≥ 1/4 - I_BZ / √42 > 0.0108 > 1/100`. No computer check. -/
def Statement62Part2 : Prop :=
  constantCapIntegral < 31 / 20 ∧
  ∀ Δ : ℝ, 11 / 4 ≤ Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    ∃ m : ℝ, IsOrderParameter ω .Z m ∧
      1 / 4 - constantCapIntegral / Real.sqrt (24 * (Δ - 1)) ≤ m ∧
      1 / 4 - constantCapIntegral / Real.sqrt 42
        ≤ 1 / 4 - constantCapIntegral / Real.sqrt (24 * (Δ - 1)) ∧
      0.0108 < 1 / 4 - constantCapIntegral / Real.sqrt 42

end HoneycombXXZ
