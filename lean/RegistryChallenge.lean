/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs

/-! # Removing the top even order from a Stieltjes cap

Proposition 4.2, with a pointwise square certificate. For energy x ≥ 0
the cap polynomial is P(x²) − x. The comparison holds at every order
without a supplied quadrature formula. Magnetic order and numerical
interval certificates are outside this statement.
-/

@[expose] public section
noncomputable section
namespace StieltjesCap
open Polynomial

/-- Every feasible cap of order at most 2k can be reduced to order
at most 2k−1 by subtracting one square. Its factors have positive
knots, possibly repeated. The reduction works simultaneously for
all moment functionals nonnegative on squares. -/
theorem even_order (k : ℕ) (hk : 1 ≤ k) (P : ℝ[X]) (hdeg : P.natDegree ≤ 2*k)
    (hcap : ∀ x : ℝ, 0 ≤ x → x ≤ P.eval (x^2)) :
    ∃ (Q : ℝ[X]) (c : ℝ) (a : Fin k → ℝ),
      Q.natDegree < 2*k ∧ (∀ x : ℝ, 0 ≤ x → x ≤ Q.eval (x^2)) ∧
      0 ≤ c ∧ (∀ i, 0 < a i) ∧
      P = Q + (C c * ∏ i, (X - C (a i)))^2 ∧
      (P.natDegree = 2*k →
        0 < c ∧ ∃ u : ℝ, 0 < u ∧ Q.eval (u^2) = P.eval (u^2) ∧
          ∀ x : ℝ, 0 ≤ x → P.eval (u^2) - u ≤ Q.eval (x^2) - x) ∧
      ∀ L : ℝ[X] →ₗ[ℝ] ℝ, (∀ R : ℝ[X], 0 ≤ L (R^2)) → L Q ≤ L P := by
  sorry

end StieltjesCap
