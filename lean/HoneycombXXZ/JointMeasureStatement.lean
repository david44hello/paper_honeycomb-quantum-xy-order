-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.JointMeasure
public import HoneycombXXZ.Kraus

/-!
# Theorem 3.1(3)
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

/-- **Theorem 3.1(3).** -/
theorem statement31Part3 : Statement31Part3 := by
  intro Δ a hΔ hg ω hω
  have h := hω.isInfraredState hΔ hg
  exact ⟨h.exists_jointSpectralMeasure, fun ν D hν c S hS hB => h.infrared_bound hg hν c S hS hB⟩

end HoneycombXXZ
