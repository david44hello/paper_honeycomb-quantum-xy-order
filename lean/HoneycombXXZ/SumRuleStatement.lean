-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Kraus
public import HoneycombXXZ.SumRule

/-!
# Theorem 4.1(2) for periodic-limit ground states
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

/-- **Theorem 4.1(2) (two-band sum rule).** -/
theorem statement41Part2 : Statement41Part2 := by
  intro Δ a hΔ hg ω hω
  obtain ⟨m, S, horder, hregular, hcaps⟩ := (hω.isInfraredState hΔ hg).sumRule hg
  exact ⟨m, S, horder, hregular, hcaps, fun W hW c hc hint => hregular.sumRule W hW c hc hint⟩

end HoneycombXXZ
