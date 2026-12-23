-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Removing the top even order from a Stieltjes cap

Proposition 4.2, with a pointwise square certificate. For energy x ≥ 0
the cap polynomial is P(x²) − x. The comparison holds at every order
without a supplied quadrature formula. Magnetic order and numerical
interval certificates are outside this statement.
-/

noncomputable section
namespace StieltjesCap
open Polynomial

open Set Filter Topology

/-! ## Positive remainders in the energy variable

Start with −x. Taking the negative divided difference in t = x²
at a positive point a² gives 1/(x+a). Further negative divided
differences stay in the class below, including their diagonal
values. All identities are needed only on the nonnegative ray. -/
inductive Kernel : (ℝ → ℝ) → Prop where
  | atom {b : ℝ} (hb : 0 < b) : Kernel (fun x => (x+b)⁻¹)
  | scale {c : ℝ} {f : ℝ → ℝ} (hc : 0 < c) (hf : Kernel f) : Kernel (fun x => c * f x)
  | add {f g : ℝ → ℝ} (hf : Kernel f) (hg : Kernel g) : Kernel (fun x => f x + g x)
  | mul {f g : ℝ → ℝ} (hf : Kernel f) (hg : Kernel g) : Kernel (fun x => f x * g x)

variable {f g : ℝ → ℝ} {a : ℝ}

theorem Kernel.pos (hf : Kernel f) (x : ℝ) (hx : 0 ≤ x) : 0 < f x := by
  induction hf with
  | atom hb => exact inv_pos.mpr (by linarith)
  | scale hc _ ih => exact mul_pos hc ih
  | add _ _ ih ig => exact add_pos ih ig
  | mul _ _ ih ig => exact mul_pos ih ig

theorem Kernel.cont (hf : Kernel f) (x : ℝ) (hx : 0 ≤ x) : ContinuousAt f x := by
  induction hf with
  | @atom b hb =>
    exact (continuousAt_id.add (continuousAt_const (y := b))).inv₀ (by change x+b ≠ 0; linarith)
  | scale _ _ ih => exact continuousAt_const.mul ih
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig

theorem Kernel.drop (hf : Kernel f) (ha : 0 ≤ a) :
    ∃ g, Kernel g ∧ ∀ x : ℝ, 0 ≤ x → f x = f a - (x-a) * g x := by
  induction hf with
  | @atom b hb =>
    refine ⟨_, (Kernel.atom hb).scale (inv_pos.mpr (show 0 < a+b by linarith)), ?_⟩
    intro x hx
    have h : 0 < x+b := by linarith
    have h' : 0 < a+b := by linarith
    field_simp
    ring
  | scale hc _ ih =>
    obtain ⟨r, hr, he⟩ := ih
    refine ⟨_, hr.scale hc, fun x hx => ?_⟩
    dsimp only
    rw [he x hx]
    ring
  | add _ _ ih ig =>
    obtain ⟨r, hr, he⟩ := ih
    obtain ⟨s, hs, he'⟩ := ig
    refine ⟨_, hr.add hs, fun x hx => ?_⟩
    dsimp only
    rw [he x hx, he' x hx]
    ring
  | mul hf hg ih ig =>
    obtain ⟨r, hr, he⟩ := ih
    obtain ⟨s, hs, he'⟩ := ig
    refine ⟨_, (hr.mul hg).add (hs.scale (hf.pos a ha)), fun x hx => ?_⟩
    dsimp only
    rw [he x hx, he' x hx]
    ring

def Tail (f : ℝ → ℝ) := f = (fun x => -x) ∨ Kernel f

theorem Tail.cont (hf : Tail f) (x : ℝ) (hx : 0 ≤ x) : ContinuousAt f x := by
  rcases hf with rfl|h
  · exact continuousAt_id.neg
  · exact h.cont x hx

theorem Tail.drop (hf : Tail f) (ha : 0 < a) :
    ∃ g, Kernel g ∧ ∀ x : ℝ, 0 ≤ x → f x = f a - (x^2-a^2) * g x := by
  rcases hf with rfl|h
  · refine ⟨_, Kernel.atom ha, fun x hx => ?_⟩
    have hxa : 0 < x+a := by linarith
    field_simp
    ring
  obtain ⟨g, hg, he⟩ := h.drop ha.le
  refine ⟨_, hg.mul (Kernel.atom ha), fun x hx => ?_⟩
  have hxa : 0 < x+a := by linarith
  rw [he x hx]
  field_simp
  ring

/-! ## Existence of a minimizer at positive energy -/

def shift (P : ℝ[X]) (t : ℝ) := P /ₘ (X - C t)

theorem expandAt (P : ℝ[X]) (t : ℝ) : P = C (P.eval t) + (X - C t) * shift P t := by
  rw [← modByMonic_X_sub_C_eq_C_eval P t, shift, modByMonic_add_div]

theorem evalShift (P : ℝ[X]) (t x : ℝ) :
    P.eval x = P.eval t + (x-t) * (shift P t).eval x := by
  simpa using congrArg (eval x) (expandAt P t)

theorem shiftDeg (P : ℝ[X]) (t : ℝ) : (shift P t).natDegree = P.natDegree - 1 := by
  rw [shift, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]

theorem shiftLead {P : ℝ[X]} (hp : 0 < P.natDegree) (t : ℝ) :
    (shift P t).leadingCoeff = P.leadingCoeff :=
  leadingCoeff_divByMonic_X_sub_C P (natDegree_pos_iff_degree_pos.mp hp).ne' t

theorem capLead {P : ℝ[X]} (hd : 0 < P.natDegree)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ P.eval (x^2)) : 0 < P.leadingCoeff := by
  by_contra! hn
  have ht := P.tendsto_atBot_of_leadingCoeff_nonpos
    (natDegree_pos_iff_degree_pos.mp hd) hn
  have hh := ht.comp (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide))
  obtain ⟨x,hx,he⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hh.eventually_lt_atBot 0)).exists
  exact (hx.trans (h x hx)).not_gt he

theorem goesUp {P : ℝ[X]} (hd : 0 < P.natDegree) (hp : 0 < P.leadingCoeff) :
    Tendsto (fun x : ℝ => P.eval (x^2) - x) atTop atTop := by
  have lt : (X : ℝ[X]).natDegree < (P.comp (X^2)).natDegree := by
    rw [natDegree_comp, natDegree_X_pow, natDegree_X]
    omega
  let B := P.comp (X^2) - X
  have hb : 0 < B.natDegree := by
    rw [show B = P.comp (X^2) - X from rfl, natDegree_sub_eq_left_of_natDegree_lt lt]
    omega
  have hl : 0 < B.leadingCoeff := by
    unfold B
    have hn : P.comp (X^2) ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at lt
      omega
    have hlt : (X : ℝ[X]).degree < (P.comp (X^2)).degree := by
      rw [degree_eq_natDegree hn, ← natDegree_lt_iff_degree_lt X_ne_zero]
      exact lt
    rw [leadingCoeff_sub_of_degree_lt hlt,
      leadingCoeff_comp (by simp)]
    simpa using hp
  simpa [B] using B.tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp hb) hl.le

theorem polyCont (P : ℝ[X]) (x : ℝ) : ContinuousAt (fun t => P.eval (t^2)) x :=
  P.continuous.continuousAt.comp (continuousAt_id.pow 2)

theorem minExists {P : ℝ[X]} (hd : 0 < P.natDegree) (hp : 0 < P.leadingCoeff)
    (hf : Tail f) : ∃ a : ℝ, 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x →
      P.eval (a^2) + f a ≤ P.eval (x^2) + f x := by
  let F := fun x : ℝ => P.eval (x^2) + f x
  obtain ⟨b, hb⟩ := eventually_atTop.mp ((goesUp hd hp).eventually_ge_atTop (F 0))
  have hc : ContinuousOn F (Icc 0 (max b 0)) :=
    fun x hx => ((polyCont P x).add (hf.cont x hx.1)).continuousWithinAt
  have h0 : (0 : ℝ) ∈ Icc 0 (max b 0) := ⟨le_rfl, le_max_right _ _⟩
  obtain ⟨a, ha, hm⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hc
  refine ⟨a, ha.1, fun x hx => ?_⟩
  by_cases hxb : x ≤ max b 0
  · exact hm ⟨hx, hxb⟩
  have ht := hb x ((le_max_left _ _).trans (le_of_not_ge hxb))
  refine (hm h0).trans (ht.trans ?_)
  rcases hf with rfl|h
  · exact (sub_eq_add_neg _ _).le
  · linarith [h.pos x hx]

theorem fromRight {p : ℝ → ℝ} (hc : ContinuousAt p a)
    (h : ∀ x, a < x → 0 ≤ p x) : 0 ≤ p a := by
  apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
  exact eventually_mem_nhdsWithin.mono fun x hx => h x hx

theorem minPos {P : ℝ[X]} (hf : Tail f) (ha : 0 ≤ a)
    (hm : ∀ x : ℝ, 0 ≤ x → P.eval (a^2) + f a ≤ P.eval (x^2) + f x) :
    0 < a := by
  rcases ha.eq_or_lt with rfl|ha
  · have hd : ∃ r : ℝ → ℝ, 0 < r 0 ∧ ContinuousAt r 0 ∧
        ∀ x, 0 ≤ x → f x = f 0 - x * r x := by
      rcases hf with rfl|h
      · exact ⟨fun _ => 1, zero_lt_one, continuousAt_const, fun x _ => by simp⟩
      obtain ⟨r, hr, he⟩ := h.drop (a := 0) le_rfl
      exact ⟨r, hr.pos _ le_rfl, hr.cont _ le_rfl, fun x hx => by simpa using he x hx⟩
    obtain ⟨r, hr, hc, he⟩ := hd
    have ht : 0 ≤ 0 * (shift P 0).eval ((0 : ℝ)^2) - r 0 := by
      apply fromRight (p := fun x => x * (shift P 0).eval (x^2) - r x)
        ((continuousAt_id.mul (polyCont _ _)).sub hc)
      intro x hx
      have ht := hm x hx.le
      rw [he x hx.le, evalShift P 0 (x^2), zero_pow (by decide : 2 ≠ 0)] at ht
      apply nonneg_of_mul_nonneg_right _ hx
      nlinarith
    simp only [zero_mul, zero_sub] at ht
    linarith
  · exact ha

/-! ## Removing two degrees at the minimum -/

theorem zeroSlope {p : ℝ → ℝ} (ha : 0 < a) (hc : ContinuousAt p a)
    (h : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x^2-a^2) * p x) : p a = 0 := by
  apply le_antisymm
  · apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio a)))
    have hpos : ∀ᶠ x in 𝓝[<] a, 0 < x :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
    filter_upwards [hpos, eventually_mem_nhdsWithin] with x hx hxa
    change x < a at hxa
    have hs : x^2 - a^2 < 0 := by nlinarith
    exact nonpos_of_mul_nonneg_right (h x hx.le) hs
  · apply fromRight hc
    intro x hx
    exact nonneg_of_mul_nonneg_right (h x (ha.trans hx).le) (by nlinarith)

def second (P : ℝ[X]) (t : ℝ) := shift (shift P t) t

theorem peel {P : ℝ[X]} (hf : Tail f) (ha : 0 < a)
    (hm : ∀ x : ℝ, 0 ≤ x → P.eval (a^2) + f a ≤ P.eval (x^2) + f x) :
    ∃ g, Kernel g ∧
      (∀ x : ℝ, 0 ≤ x → P.eval (x^2) + f x = P.eval (a^2) + f a +
        (x^2-a^2)^2 * ((second P (a^2)).eval (x^2) + g x)) ∧
      ∀ x : ℝ, 0 ≤ x → 0 ≤ (second P (a^2)).eval (x^2) + g x := by
  obtain ⟨h, hh, ht⟩ := hf.drop ha
  obtain ⟨g, hg, hu⟩ := Tail.drop (Or.inr hh) ha
  let R := shift P (a^2)
  have hz : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x^2-a^2) * (R.eval (x^2) - h x) := by
    intro x hx
    have h1 := hm x hx
    rw [evalShift P (a^2) (x^2), ht x hx] at h1
    unfold R
    linarith
  have hzero : R.eval (a^2) - h a = 0 :=
    zeroSlope (p := fun x => R.eval (x^2) - h x) ha
      ((polyCont R a).sub (hh.cont a ha.le)) hz
  have hdecomp (x : ℝ) (hx : 0 ≤ x) : P.eval (x^2) + f x = P.eval (a^2) + f a +
        (x^2-a^2)^2 * ((second P (a^2)).eval (x^2) + g x) := by
    rw [evalShift P (a^2) (x^2), ht x hx, hu x hx, ← sub_eq_zero.mp hzero]
    unfold second
    rw [evalShift (shift P (a^2)) (a^2) (x^2)]
    unfold R
    ring
  refine ⟨g, hg, hdecomp, ?_⟩
  have he (x : ℝ) (hx : 0 ≤ x) (hne : x ≠ a) :
      0 ≤ (second P (a^2)).eval (x^2) + g x := by
    have hn : x^2-a^2 ≠ 0 := by
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · exact ne_of_lt (by nlinarith)
      · exact ne_of_gt (by nlinarith)
    have hi := hm x hx
    rw [hdecomp x hx] at hi
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hn)
    linarith only [hi]
  intro x hx
  by_cases h : x = a
  · subst x
    exact fromRight (p := fun t => (second P (a^2)).eval (t^2) + g t)
      ((polyCont _ a).add (hg.cont _ ha.le)) fun t ht => he t (ha.trans ht).le ht.ne'
  · exact he x hx h

def restore (P : ℝ[X]) (t : ℝ) (S : ℝ[X]) : ℝ[X] :=
  C (P.eval t) + (X - C t) * (C ((shift P t).eval t) + (X - C t) * S)

theorem restoreDeg (P : ℝ[X]) (t : ℝ) {S : ℝ[X]} {n : ℕ}
    (hs : S = 0 ∨ S.natDegree < 2*n) : (restore P t S).natDegree < 2*(n+1) := by
  unfold restore
  have h : ((X - C t) * S).natDegree ≤ 2*n := by
    rcases hs with rfl|hs
    · simp
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C]
    omega
  have h' := natDegree_add_le_of_degree_le (p := C ((shift P t).eval t)) (by simp) h
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  apply max_lt
  · simp
  · apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_sub_C]
    omega

theorem restoreEq (P : ℝ[X]) (t : ℝ) (S : ℝ[X]) :
    P = restore P t S + (X-C t)^2 * (second P t - S) := by
  calc
    P = C (P.eval t) + (X-C t) * shift P t := expandAt P t
    _ = C (P.eval t) + (X-C t) * (C ((shift P t).eval t) + (X-C t) * second P t) := by
      exact congrArg (fun R => C (P.eval t) + (X-C t) * R) (expandAt (shift P t) t)
    _ = _ := by unfold restore; ring

theorem restoreBound {P S : ℝ[X]} {f g : ℝ → ℝ} {u : ℝ}
    (he : ∀ x : ℝ, 0 ≤ x → P.eval (x^2) + f x = P.eval (u^2) + f u +
      (x^2-u^2)^2 * ((second P (u^2)).eval (x^2) + g x))
    (hs : ∀ x : ℝ, 0 ≤ x → 0 ≤ S.eval (x^2) + g x) (x : ℝ) (hx : 0 ≤ x) :
    P.eval (u^2) + f u ≤ (restore P (u^2) S).eval (x^2) + f x := by
  have ha := congrArg (eval (x^2)) (restoreEq P (u^2) S)
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at ha
  linarith only [ha, he x hx, mul_nonneg (sq_nonneg (x^2-u^2)) (hs x hx)]

/-! ## Induction

Apply the same reduction to the residual problem in degree 2n−2.
On restoring the two degrees the removed square acquires precisely
one new factor inside it. -/

theorem reduceCap (n : ℕ) {P : ℝ[X]} (hd : P.natDegree = 2*n)
    (hl : 0 < P.leadingCoeff) (hf : Tail f) (hstart : 0 < n ∨ Kernel f)
    (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ P.eval (x^2) + f x) :
    ∃ (Q : ℝ[X]) (c : ℝ) (v : Fin n → ℝ),
      (Q = 0 ∨ Q.natDegree < 2*n) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ Q.eval (x^2) + f x) ∧
      0 < c ∧ (∀ i, 0 < v i) ∧
      P = Q + (C c * ∏ i, (X - C (v i)))^2 ∧
      (0 < n → ∃ u : ℝ, 0 < u ∧ Q.eval (u^2) = P.eval (u^2) ∧
        ∀ x : ℝ, 0 ≤ x → P.eval (u^2) + f u ≤ Q.eval (x^2) + f x) := by
  induction n generalizing P f with
  | zero =>
    have hg := hstart.resolve_left (lt_irrefl 0)
    obtain ⟨b, rfl⟩ := natDegree_eq_zero.mp (show P.natDegree = 0 by omega)
    rw [leadingCoeff_C] at hl
    refine ⟨0, Real.sqrt b, fun _ => 1, Or.inl rfl, ?_, Real.sqrt_pos_of_pos hl,
      fun _ => zero_lt_one, ?_, fun h => (lt_irrefl _ h).elim⟩
    · intro x hx
      simpa using (hg.pos x hx).le
    · simp [← map_pow, Real.sq_sqrt hl.le]
  | succ n ih =>
    have hp : 0 < P.natDegree := by omega
    obtain ⟨u, hu, hm⟩ := minExists hp hl hf
    have hu' := minPos hf hu hm
    obtain ⟨g, hg, he, hpos⟩ := peel hf hu' hm
    have hd' : (second P (u^2)).natDegree = 2*n := by
      rw [second, shiftDeg, shiftDeg]; omega
    have hl' : 0 < (second P (u^2)).leadingCoeff := by
      rw [second, shiftLead (by rw [shiftDeg]; omega), shiftLead hp]
      exact hl
    obtain ⟨S, c, v, hs, hS, hc, hv, hi, _⟩ := ih hd' hl' (.inr hg) (.inr hg) hpos
    let w : Fin (n+1) → ℝ := Fin.cons (u^2) v
    have hr := restoreBound he hS
    refine ⟨restore P (u^2) S, c, w, Or.inr (restoreDeg P _ hs),
      fun x hx => (hn u hu).trans (hr x hx), hc, ?_, ?_, fun _ => ⟨u, hu', ?_, hr⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [w] using pow_pos hu' 2
      | succ i => simpa [w] using hv i
    · have hi' := restoreEq P (u^2) S
      rw [hi] at hi'
      refine hi'.trans ?_
      rw [Fin.prod_univ_succ]
      simp only [w, Fin.cons_zero, Fin.cons_succ]
      ring
    · simp [restore]

end StieltjesCap
end

@[expose] public section
noncomputable section
namespace StieltjesCap
open Polynomial

/-- Every feasible cap of order at most 2k, k ≥ 1, can be reduced to order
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
  rcases hdeg.eq_or_lt with hd|hd
  · have hp : 0 < P.natDegree := by omega
    have hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ P.eval (x^2) + (-x) := by
      intro x hx
      linarith [hcap x hx]
    obtain ⟨Q, c, v, hQ, hq, hc, hv, he, hm⟩ :=
      reduceCap k (f := fun x => -x) hd (capLead hp hcap) (.inl rfl) (.inl hk) hn
    refine ⟨Q, c, v, ?_, ?_, hc.le, hv, he, fun _ => ⟨hc, ?_⟩, ?_⟩
    · rcases hQ with rfl|h
      · rw [natDegree_zero]; omega
      · exact h
    · intro x hx
      linarith [hq x hx]
    · simpa only [sub_eq_add_neg] using hm hk
    · intro L hL
      rw [he, map_add]
      exact le_add_of_nonneg_right (hL _)
  · exact ⟨P, 0, fun _ => 1, hd, hcap, le_rfl, fun _ => zero_lt_one, by simp,
      fun h => (hd.ne h).elim, fun _ _ => le_rfl⟩

end StieltjesCap
