-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.ClusterData
public import HoneycombXXZ.StatementsC
public import HoneycombXXZ.StripInteger

/-!
# Exact statement of Theorem 6.1 (proof elsewhere)

The theorem rests on named computer checks. Each of them is a statement about explicit finite data:
the exact rational energy of a list of gates, rational enclosures of integrals over the Brillouin
zone, the positive pivots of explicit integer matrices, and the output of an exact integer program
for the tensors of two strip states.
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

namespace SegmentRecord

/-- **Named computer check (circuit energy of a segment).** The energy of the circuit of the record is
`c₀ + c₁ Δ`. The two segments without a circuit use a strip state. -/
def EnergyCheck (r : SegmentRecord) : Prop :=
  r.layers ≠ [] → CircuitCheck r.comp r.layers r.energyConst r.energySlope

end SegmentRecord

/-- **Theorem 6.1 (order on `[0, 47/100]` and `[13399/10000, 2]`).** Given the named computer checks,
every periodic-limit ground state has long-range Néel order with the stated bounds, for the component
`X` in the easy-plane part and for the component `Z` in the easy-axis part. -/
def Statement61 : Prop :=
  IntervalChecks →
    (HasOrderAbove .X 0 (1 / 100) ∧
      (∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 8 / 25 → HasOrderAbove .X Δ (1 / 1000)) ∧
      (∀ Δ : ℝ, 8 / 25 ≤ Δ → Δ ≤ 2 / 5 → HasOrderAbove .X Δ (1 / 20000)) ∧
      ∀ Δ : ℝ, 2 / 5 ≤ Δ → Δ ≤ 47 / 100 → HasOrderAbove .X Δ (1 / 100000)) ∧
    (HasOrderAbove .Z 2 (1 / 25) ∧
      (∀ Δ : ℝ, 7 / 5 ≤ Δ → Δ ≤ 2 → HasOrderAbove .Z Δ (1 / 1000)) ∧
      (∀ Δ : ℝ, 1367 / 1000 ≤ Δ → Δ ≤ 7 / 5 → HasOrderAbove .Z Δ (1 / 10000)) ∧
      ∀ Δ : ℝ, 13399 / 10000 ≤ Δ → Δ ≤ 1367 / 1000 → HasOrderAbove .Z Δ (1 / 200000))

/-- The segments of the records cover the two intervals without gaps, with the targets of the
theorem. -/
theorem segmentRecords_cover :
    segmentRecords.map (fun r => (r.comp, r.lo, r.hi, r.target)) =
      [(.X, 0, 8 / 25, 1 / 1000), (.X, 8 / 25, 2 / 5, 1 / 20000), (.X, 2 / 5, 203 / 500, 1 / 100000),
        (.X, 203 / 500, 821 / 2000, 1 / 100000), (.X, 821 / 2000, 47 / 100, 1 / 100000),
        (.Z, 13399 / 10000, 2731 / 2000, 1 / 200000), (.Z, 2731 / 2000, 1367 / 1000, 1 / 200000),
        (.Z, 1367 / 1000, 11 / 8, 1 / 10000), (.Z, 11 / 8, 7 / 5, 1 / 10000),
        (.Z, 7 / 5, 2, 1 / 1000)] := by
  rfl

/-- The two segments without a circuit have the energy lines of the strip states. -/
theorem strip_energy_lines :
    (segment5.energyConst, segment5.energySlope) =
      (planeStripEnergy .Z + planeStripEnergy .X
          + 866942121400662217554319041446212940918697030837164109824121
            / 28544953854119197621165719388989902727654932480000000000000000000,
        planeStripEnergy .Y) ∧
    (segment6.energyConst, segment6.energySlope) =
      (axisStripEnergy .X + axisStripEnergy .Y,
        axisStripEnergy .Z + 2662486768922786531417880080703772428675011901860458992670671
          / 71362384635297994052914298472474756819137331200000000000000000000) := by
  constructor <;> refine Prod.ext ?_ ?_ <;>
    norm_num [segment5, segment6, planeStripEnergy, axisStripEnergy]

/-- The records of the certified segments give the checks of the statement file. -/
theorem SegmentRecord.segmentCheck {r : SegmentRecord} (hr : r ∈ segmentRecords) {E : SegmentRecord → Prop} (hE : E r)
    (hI : r.IntegralCheck) (hP : r.PivotCheck) : SegmentCheck r.comp r.lo r.hi r.target E :=
  ⟨r, rfl, rfl, rfl, rfl, segmentRecords_admissible r hr, hE, hI, @hP⟩

end HoneycombXXZ
