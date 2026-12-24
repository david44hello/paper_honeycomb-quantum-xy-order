-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.JointMeasure
public import HoneycombXXZ.GraphBall
public import HoneycombXXZ.WeightSum
public import HoneycombXXZ.SumRuleAuxOrder

/-!
# Theorem 4.1(2): the order parameter, the regular structure factor, the caps, and the sum rule
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- The conclusions of Theorem 4.1(2) for every infrared state. -/
theorem IsInfraredState.sumRule {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ) :
    ∃ (m : ℝ) (S : ℝ × ℝ → Matrix Bool Bool ℂ),
      IsOrderParameter ω a m ∧ IsRegularStructureFactor ω a m S ∧
      (∀ s : Bool, ∀ᵐ k ∂bzMeasure,
        let χ := chiBar (a.coupling Δ) s k / 2
        let m₁ := bandValue s k (momentMatrix ω Δ a 1 k)
        let m₃ := bandValue s k (momentMatrix ω Δ a 3 k)
        let m₅ := bandValue s k (momentMatrix ω Δ a 5 k)
        bandValue s k (S k) ≤ Real.sqrt (m₁ * χ) ∧
        (∀ γ : ℝ, 0 < γ → bandValue s k (S k) ≤ (γ * m₁ + χ / γ) / 2) ∧
        ∀ ξ₁ ξ₂ : ℝ, 0 < ξ₁ → 0 < ξ₂ →
          let σ := ξ₁ + ξ₂
          let p := ξ₁ * ξ₂
          bandValue s k (S k) ≤ j3Lambda ξ₁ ξ₂ * χ
            + (σ ^ 4 - p * σ ^ 2 + 3 * p ^ 2) / (2 * p * σ ^ 3) * m₁
            + (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3) * m₃ + 1 / (2 * p * σ ^ 3) * m₅) := by
  obtain ⟨ν, D, hD⟩ := hω.exists_jointSpectralMeasure
  -- the part of the joint spectral measure away from `k = 0` is an integral over the momenta
  have hfin := isFiniteMeasure_fibreMeasure hD
  obtain ⟨L, hLs, -, hL⟩ := exists_kernel_of_fst (hω.fst_fibreMeasure hg hD)
  exact ⟨atomMass ν D, structureFactor L D, hω.isOrderParameter hg hD,
    hω.isRegularStructureFactor hg hD hL, fun s => hω.ae_caps hg hD hL s⟩

end HoneycombXXZ
