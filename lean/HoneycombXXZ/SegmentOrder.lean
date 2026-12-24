-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.ClusterPositive
public import HoneycombXXZ.ClusterFormAux
public import HoneycombXXZ.ClusterSpinAux
public import HoneycombXXZ.CapBound
public import HoneycombXXZ.Kraus
public import HoneycombXXZ.StatementsD
public import HoneycombXXZ.SegmentOrderAuxCap
public import HoneycombXXZ.SegmentOrderAuxComm

/-!
# Order on a certified segment
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- The expectation value of the matrix of the certificate in a symmetric state. -/
theorem IsSymmetricState.clusterValue_witness {Δ : ℝ} {ω : State} (r : SegmentRecord)
    (hω : IsSymmetricState Δ r.comp ω) {cX cZ : ℝ}
    (hc : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = cX ∧
      ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = cX ∧
      ω (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) = cZ) :
    clusterValue ω (r.clusterWitnessReal Δ)
      = r.capData.staticValue ω r.comp
        - (r.capConst.eval Δ (r.secant Δ) + r.capX.eval Δ (r.secant Δ) * (-cX)
          + r.capZ.eval Δ (r.secant Δ) * (-cZ))
        - r.muQ * (2 * (-cX) + Δ * (-cZ)
          + 2 / 3 * ((r.energyConst : ℝ) + (r.energySlope : ℝ) * Δ))
        - r.target := by
  have hX : shellCorr ω .X 4 = -cX := hω.shellCorr_four .X (hc (0, 0) 0).1
  have hZ : shellCorr ω .Z 4 = -cZ := hω.shellCorr_four .Z (hc (0, 0) 0).2.2
  rw [SegmentRecord.clusterWitnessReal, SegmentRecord.witnessAt_eq]
  simp only [map_add, map_sub, map_smul, clusterValue_one, hω.clusterValue_staticPart,
    hω.clusterValue_averageX, hω.clusterValue_averageZ, hω.clusterValue_pairNull,
    hω.clusterValue_fourNull, hω.clusterValue_stationarySum, hX, hZ, smul_eq_mul, mul_one, add_zero]

/-- **Order on a certified segment.** The enclosures of the integrals, the positive pivots at the two
ends and an upper bound of the ground-state energy give the bound of the record on the whole
segment. -/
theorem SegmentRecord.hasOrderAbove {r : SegmentRecord} (hadm : r.Admissible)
    (hI : r.IntegralCheck) (hP : r.PivotCheck)
    (hE : ∀ Δ ε₀ : ℝ, (r.lo : ℝ) ≤ Δ → Δ ≤ r.hi → IsGroundEnergyDensity Δ ε₀ →
      ε₀ ≤ (r.energyConst : ℝ) + (r.energySlope : ℝ) * Δ)
    {Δ : ℝ} (hlo : (r.lo : ℝ) ≤ Δ) (hhi : Δ ≤ r.hi) :
    HasOrderAbove r.comp Δ (r.target : ℝ) := by
  intro ω hω
  obtain ⟨-, -, -, hmu, -, -, hlt, hplane, haxis⟩ := id hadm
  -- the signs of the couplings
  have hΔ : 0 ≤ Δ ∧ 0 < r.comp.coupling Δ := by
    rcases hcomp : r.comp with _ | _
    · exact ⟨le_trans (by exact_mod_cast (hplane hcomp).1) hlo, one_pos⟩
    · have h1 : (0 : ℚ) < r.lo := lt_trans one_pos (haxis hcomp).1
      have h2 : 0 < Δ := lt_of_lt_of_le (by exact_mod_cast h1) hlo
      exact ⟨h2.le, h2⟩
  -- a symmetric state with the same order parameter
  obtain ⟨ω', hsym, horder⟩ := exists_symmetricState hω (hω.isInfraredState hΔ.1 hΔ.2)
  obtain ⟨cX, cZ, hcX, hcZ, hc, henergy⟩ := hsym.exists_correlations
  -- the energy
  obtain ⟨ε₀, hε₀⟩ := exists_isEnergyDensity Δ .X isPeriodicField_zero
  have h1 := henergy ε₀ hε₀
  have h2 := hE Δ ε₀ hlo hhi hε₀
  have hmu' : (0 : ℝ) ≤ r.muQ := by
    have : (0 : ℚ) ≤ r.muQ := div_nonneg (by exact_mod_cast hmu) (by positivity)
    exact_mod_cast this
  have h3 : 0 ≤ r.muQ * (2 * (-cX) + Δ * (-cZ)
      + 2 / 3 * ((r.energyConst : ℝ) + (r.energySlope : ℝ) * Δ)) :=
    mul_nonneg hmu' (by linarith)
  -- the positive matrix and the cap
  -- `@hP` keeps the elaborator from unfolding the check
  have hpd : (r.clusterWitnessReal Δ).PosDef := r.clusterWitnessReal_posDef (@hP) hlt hlo hhi
  have h4 := clusterValue_pos ω' hpd
  rw [hsym.clusterValue_witness r hc] at h4
  obtain ⟨m, hm, hcap⟩ := r.exists_order_ge hadm hI hlo hhi hsym hcX hcZ hc
  exact ⟨m, horder m hm, by linarith⟩

end HoneycombXXZ
