-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.InfraredState
public import HoneycombXXZ.StatementsA
public import HoneycombXXZ.JointMeasureAuxField

/-!
# Theorem 3.1(3): the joint momentum-energy spectral measure and the infrared bound
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- The resolvent commutes with translations: matrix elements between translated staggered spins
depend only on the difference of the cells. -/
theorem IsInfraredState.exists_jointSpectralMeasure {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsInfraredState Δ a ω) : ∃ ν D, IsJointSpectralMeasure ω Δ a ν D :=
  hω.exists_jointMeasure

/-- The Fourier transform `ĥ_α(k) = ∑_R h(R, α) e^{-i k·R}` of a complex field of finite support. -/
def fieldTransform (h : Site →₀ ℂ) (k : ℝ × ℝ) : Bool → ℂ :=
  fun α => h.sum fun u z => if u.2 = α then z * phase k u.1 else 0

theorem fieldTransform_eq (h : Site →₀ ℂ) (k : ℝ × ℝ) : fieldTransform h k = siteTransform k h :=
  funext fun α => (siteTransform_apply k h α).symm

/-- For a real field the spectral measure of `F Ω` is the image of the joint measure. -/
theorem IsInfraredState.lintegral_inverse_le {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ) {ν : Measure ((ℝ × ℝ) × ℝ)}
    {D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ} (hD : IsJointSpectralMeasure ω Δ a ν D)
    (h : Site →₀ ℂ) :
    2 * ∫⁻ p, ENNReal.ofReal (star (blochK p.1 *ᵥ fieldTransform h p.1) ⬝ᵥ
          D p *ᵥ (blochK p.1 *ᵥ fieldTransform h p.1)).re / ENNReal.ofReal p.2 ∂ν
      ≤ ENNReal.ofReal (∫ k, (star (fieldTransform h k) ⬝ᵥ
          blochK k *ᵥ fieldTransform h k).re / a.coupling Δ ∂bzMeasure) := by
  simp only [fieldTransform_eq]
  exact hω.lintegral_inverse_field_le hg hD h

/-- **The two-band infrared bound** for every infrared state. -/
theorem IsInfraredState.infrared_bound {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ) {ν : Measure ((ℝ × ℝ) × ℝ)}
    {D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ} (hD : IsJointSpectralMeasure ω Δ a ν D)
    (c : Bool → ℂ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hSb : S ⊆ brillouin) :
    2 * ∫⁻ p in S ×ˢ Set.univ, ENNReal.ofReal (star (blochK p.1 *ᵥ c) ⬝ᵥ
          D p *ᵥ (blochK p.1 *ᵥ c)).re / ENNReal.ofReal p.2 ∂ν
      ≤ ENNReal.ofReal (∫ k in S, (star c ⬝ᵥ blochK k *ᵥ c).re / a.coupling Δ ∂bzMeasure) :=
  hω.infrared_bound_aux hg hD c S hS

end HoneycombXXZ
