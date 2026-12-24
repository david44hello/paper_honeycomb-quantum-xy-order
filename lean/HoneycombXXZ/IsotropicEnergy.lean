-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripRounding
public import HoneycombXXZ.StripState

/-!
# The energy of the isotropic Heisenberg point
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

/-- **The energy at the isotropic point (abstract and Table 1).** Given the named computer check, the ground-state
energy per site of the Heisenberg antiferromagnet `Δ = 1` is at most `-0.543039`. -/
def StatementIsotropic : Prop :=
  IsotropicStripCheck → ∀ ε₀ : ℝ, IsGroundEnergyDensity 1 ε₀ → ε₀ ≤ -0.543039

/-- **The energy at the isotropic point.** -/
theorem isotropicEnergy : StatementIsotropic := by
  intro h ε₀ hε
  obtain ⟨h0', S, hδ, hS⟩ := stripCheck_sharp (by norm_num) h
  have herr := energyErr_le (χ := 2048) (β := ((15587513 / 10 ^ 20 : ℚ) : ℝ))
    (γ := ((214269980287543 / 10 ^ 20 : ℚ) : ℝ)) (k := 145 / 10 ^ 14) (ε := 153 / 10 ^ 12) (sq := 45.26) h0'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have key := (statement51.1 10 (by norm_num) (by decide) (by norm_num) S _
    (fun a => (isotropicStripEnergy a : ℝ)) (fun _ => _) hδ (fun a => (hS a).trans herr) 1 427914 (by decide)
    (by norm_num)).1 1 ε₀ zero_le_one hε
  refine key.trans ?_
  norm_num [isotropicStripEnergy]

end HoneycombXXZ
