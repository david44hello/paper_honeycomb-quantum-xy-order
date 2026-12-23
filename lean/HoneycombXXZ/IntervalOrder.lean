-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.PointOrder
public import HoneycombXXZ.SegmentOrder
public import HoneycombXXZ.StripRounding
public import HoneycombXXZ.StripState

/-!
# Theorem 6.1
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

/-- A checked segment has order, if its energy line is an upper bound of the ground-state energy. -/
theorem SegmentCheck.hasOrderAbove {a : Comp} {lo hi b : ℚ} {E : SegmentRecord → Prop} (h : SegmentCheck a lo hi b E)
    (hE : ∀ r, E r → ∀ Δ ε₀ : ℝ, (lo : ℝ) ≤ Δ → Δ ≤ hi → IsGroundEnergyDensity Δ ε₀ →
      ε₀ ≤ (r.energyConst : ℝ) + (r.energySlope : ℝ) * Δ)
    {Δ : ℝ} (h0 : (lo : ℝ) ≤ Δ) (h1 : Δ ≤ hi) : HasOrderAbove a Δ (b : ℝ) := by
  obtain ⟨r, rfl, rfl, rfl, rfl, hadm, he, hI, hP⟩ := h
  exact SegmentRecord.hasOrderAbove hadm hI (@hP) (hE r he) h0 h1

/-- Order on the segments with a circuit. -/
theorem circuit_segment_order (h : IntervalChecks) {a : Comp} {lo hi b : ℚ} (hs : (a, lo, hi, b) ∈ circuitSegments) {Δ : ℝ}
    (h0 : (lo : ℝ) ≤ Δ) (h1 : Δ ≤ hi) : HasOrderAbove a Δ (b : ℝ) :=
  SegmentCheck.hasOrderAbove (h.circuits (a, lo, hi, b) hs) (fun _ he _ _ _ _ hε => circuit_ceiling he hε) h0 h1

/-- Order on the segment with the strip state for the easy plane. -/
theorem plane_segment_order (h : IntervalChecks) {Δ : ℝ} (h0 : ((821 / 2000 : ℚ) : ℝ) ≤ Δ) (h1 : Δ ≤ ((47 / 100 : ℚ) : ℝ)) :
    HasOrderAbove .X Δ ((1 / 100000 : ℚ) : ℝ) := by
  refine h.planeSegment.hasOrderAbove (fun r he Δ' ε₀ h2 h3 hε => ?_) h0 h1
  obtain ⟨e1, e2⟩ := Prod.ext_iff.mp he
  refine (planeStrip_ceiling statement51 h.planeStrip ?_ ?_ hε).trans (le_of_eq ?_)
  · exact le_trans (by norm_num) h2
  · exact h3.trans (by norm_num)
  · simp only at e1 e2
    rw [e1, e2]
    norm_num [planeStripLine, planeStripEnergy]

/-- Order on the segment with the strip state for the easy axis. -/
theorem axis_segment_order (h : IntervalChecks) {Δ : ℝ} (h0 : ((13399 / 10000 : ℚ) : ℝ) ≤ Δ)
    (h1 : Δ ≤ ((2731 / 2000 : ℚ) : ℝ)) : HasOrderAbove .Z Δ ((1 / 200000 : ℚ) : ℝ) := by
  refine h.axisSegment.hasOrderAbove (fun r he Δ' ε₀ h2 h3 hε => ?_) h0 h1
  obtain ⟨e1, e2⟩ := Prod.ext_iff.mp he
  refine (axisStrip_ceiling statement51 h.axisStrip ?_ hε).trans (le_of_eq ?_)
  · exact le_trans (by norm_num) h2
  · simp only at e1 e2
    rw [e1, e2]
    norm_num [axisStripLine, axisStripEnergy]

/-- **Theorem 6.1.** -/
theorem statement61 : Statement61 := by
  intro h
  have seg : ∀ (a : Comp) (lo hi b : ℚ), (a, lo, hi, b) ∈ circuitSegments → ∀ (lo' hi' b' Δ : ℝ),
      (lo : ℝ) = lo' → (hi : ℝ) = hi' → (b : ℝ) = b' → lo' ≤ Δ → Δ ≤ hi' → HasOrderAbove a Δ b' := by
    rintro a lo hi b hs lo' hi' b' Δ rfl rfl rfl h0 h1
    exact circuit_segment_order h hs h0 h1
  refine ⟨⟨order_at_zero h.planePointEnergy h.planePoint, ?_, ?_, ?_⟩,
    order_at_two h.axisPointEnergy h.axisPoint, ?_, ?_, ?_⟩
  · intro Δ h0 h1
    exact seg .X 0 (8 / 25) (1 / 1000) (by simp [circuitSegments]) _ _ _ Δ (by norm_num) (by norm_num) (by norm_num) h0 h1
  · intro Δ h0 h1
    exact seg .X (8 / 25) (2 / 5) (1 / 20000) (by simp [circuitSegments]) _ _ _ Δ (by norm_num) (by norm_num) (by norm_num) h0 h1
  · intro Δ h0 h1
    rcases le_total Δ (203 / 500) with h2 | h2
    · exact seg .X (2 / 5) (203 / 500) (1 / 100000) (by simp [circuitSegments]) _ _ _ Δ (by norm_num) (by norm_num) (by norm_num) h0 h2
    rcases le_total Δ (821 / 2000) with h3 | h3
    · exact seg .X (203 / 500) (821 / 2000) (1 / 100000) (by simp [circuitSegments]) _ _ _ Δ (by norm_num) (by norm_num) (by norm_num) h2 h3
    · have h4 := plane_segment_order h (Δ := Δ) (by push_cast; exact h3) (by push_cast; exact h1)
      push_cast at h4
      exact h4
  · intro Δ h0 h1
    exact seg .Z (7 / 5) 2 (1 / 1000) (by simp [circuitSegments]) _ _ _ Δ (by norm_num) (by norm_num) (by norm_num) h0 h1
  · intro Δ h0 h1
    rcases le_total Δ (11 / 8) with h2 | h2
    · exact seg .Z (1367 / 1000) (11 / 8) (1 / 10000) (by simp [circuitSegments]) _ _ _ Δ (by norm_num) (by norm_num) (by norm_num) h0 h2
    · exact seg .Z (11 / 8) (7 / 5) (1 / 10000) (by simp [circuitSegments]) _ _ _ Δ (by norm_num) (by norm_num) (by norm_num) h2 h1
  · intro Δ h0 h1
    rcases le_total Δ (2731 / 2000) with h2 | h2
    · have h4 := axis_segment_order h (Δ := Δ) (by push_cast; exact h0) (by push_cast; exact h2)
      push_cast at h4
      exact h4
    · exact seg .Z (2731 / 2000) (1367 / 1000) (1 / 200000) (by simp [circuitSegments]) _ _ _ Δ (by norm_num) (by norm_num) (by norm_num) h2 h1

end HoneycombXXZ
