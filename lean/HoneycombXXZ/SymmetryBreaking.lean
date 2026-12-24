-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.SumRuleStatement
public import HoneycombXXZ.SymmetricState
public import HoneycombXXZ.SymmetryBreakingAuxVector

/-!
# Spontaneous symmetry breaking (Section 1 of the paper)
-/

@[expose] public section

open scoped ComplexOrder

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- **Spontaneous symmetry breaking (Section 1.1).** For `Δ ≥ 0` and an ordering component with coupling
`g > 0`: if the squared order parameter `m` of a periodic-limit ground state is positive, then there are
two infinite-volume ground states with the opposite staggered magnetizations `± 2 m / (1 + m)` at every
site. -/
def StatementSymmetryBreaking : Prop :=
  ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    ∀ m : ℝ, IsOrderParameter ω a m → 0 < m →
      ∃ ω₁ ω₂ : State, IsGroundState Δ ω₁ ∧ IsGroundState Δ ω₂ ∧
        ∀ u : Site, ω₁ (staggeredAt a u) = ((2 * m / (1 + m) : ℝ) : ℂ) ∧
          ω₂ (staggeredAt a u) = ((-(2 * m / (1 + m)) : ℝ) : ℂ)

/-- A rotation of all spins by `π` about an axis perpendicular to the ordering component leaves every
periodic-limit ground state invariant. So observables that this rotation negates have expectation
zero. -/
theorem IsPeriodicLimit.expect_staggered_zero {Δ : ℝ} {ω : State} (hω : IsPeriodicLimit Δ ω)
    (a : Comp) (u v w : Site) :
    ω (staggeredAt a u) = 0 ∧ ω (staggeredAt a u * staggeredAt a v * staggeredAt a w) = 0 := by
  cases a with
  | X => exact hω.expect_staggered_zero_X u v w
  | Z => exact hω.expect_staggered_zero_Z u v w

/-- **Spontaneous symmetry breaking.** -/
theorem symmetryBreaking : StatementSymmetryBreaking := by
  intro Δ a hΔ hg ω hω m hm hpos
  have hI := hω.isInfraredState hΔ hg
  have hodd := hω.expect_staggered_zero a
  obtain ⟨ω₁, h₁, hτ₁⟩ := hI.exists_broken_state hg hodd hm hpos (s := 1) (by norm_num)
  obtain ⟨ω₂, h₂, hτ₂⟩ := hI.exists_broken_state hg hodd hm hpos (s := -1) (by norm_num)
  refine ⟨ω₁, ω₂, h₁, h₂, fun u => ⟨?_, ?_⟩⟩
  · rw [hτ₁, one_mul]
  · rw [hτ₂, neg_one_mul]

end HoneycombXXZ
