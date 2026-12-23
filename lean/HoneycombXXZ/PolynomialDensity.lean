-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Polynomials are dense in `L²(μ)` for a measure with an exponential moment, and the inverse-moment bound
-/

@[expose] public section

open scoped InnerProductSpace
open MeasureTheory

noncomputable section

namespace HoneycombXXZ

/-! ### Elementary factorial and Taylor-series helpers -/

private lemma sq_factorial_le_double_factorial (m : ℕ) :
    m.factorial ^ 2 ≤ (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, mul_pow]
    have h2 : (m + 1) ^ 2 ≤ (2 * m + 1 + 1) * (2 * m + 1) := by nlinarith
    calc (m + 1) ^ 2 * m.factorial ^ 2
        ≤ ((2 * m + 1 + 1) * (2 * m + 1)) * (2 * m).factorial :=
          Nat.mul_le_mul h2 ih
      _ = (2 * m + 1 + 1) * ((2 * m + 1) * (2 * m).factorial) := by ring

private lemma factorial_add_le (a b : ℕ) :
    (a + b).factorial ≤ a.factorial * (a + b) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    calc (a + b + 1) * (a + b).factorial
        ≤ (a + b + 1) * (a.factorial * (a + b) ^ b) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + b + 1) * (a.factorial * (a + b + 1) ^ b) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) b))
      _ = a.factorial * ((a + b + 1) ^ b * (a + b + 1)) := by ring

private lemma add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma geom_sum_half_le (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n ≤ 2 := by
  have h : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n = 2 - 2 * (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma tendsto_pow_div_factorial_zero (x : ℝ) (hx : 0 ≤ x) :
    Filter.Tendsto (fun N : ℕ => x ^ N / (N.factorial : ℝ)) Filter.atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * x)
  have hstep : ∀ d : ℕ,
      x ^ (M + d) / ((M + d).factorial : ℝ) ≤ (x ^ M / (M.factorial : ℝ)) * (1 / 2 : ℝ) ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hMd_pos : (0 : ℝ) < (M + d + 1 : ℕ) := by positivity
      have hfac_pos : (0 : ℝ) < ((M + d).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hhalf : x / ((M + d + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hMd_pos (by norm_num : (0 : ℝ) < 2)]
        have : (M : ℝ) ≤ ((M + d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ M + d + 1)
        linarith
      have h_eq : x ^ (M + d) * x / (((M + d + 1 : ℕ) : ℝ) * ((M + d).factorial : ℝ)) =
          (x / ((M + d + 1 : ℕ) : ℝ)) * (x ^ (M + d) / ((M + d).factorial : ℝ)) := by ring
      rw [h_eq, pow_succ]
      calc (x / ((M + d + 1 : ℕ) : ℝ)) * (x ^ (M + d) / ((M + d).factorial : ℝ))
          ≤ (1 / 2 : ℝ) * ((x ^ M / (M.factorial : ℝ)) * (1 / 2 : ℝ) ^ d) :=
            mul_le_mul hhalf ih (by positivity) (by norm_num)
        _ = (x ^ M / (M.factorial : ℝ)) * ((1 / 2 : ℝ) ^ d * (1 / 2 : ℝ)) := by ring
  have hdom : ∀ᶠ N : ℕ in Filter.atTop,
      x ^ N / (N.factorial : ℝ) ≤ ((x ^ M / (M.factorial : ℝ)) * (2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ N := by
    refine Filter.eventually_atTop.mpr ⟨M, fun N hN => ?_⟩
    have hEq : N = M + (N - M) := (Nat.add_sub_of_le hN).symm
    have hbound := hstep (N - M)
    rw [← hEq] at hbound
    have hpow : (1 / 2 : ℝ) ^ (N - M) = (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ N := by
      have : (1 / 2 : ℝ) ^ N = (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (N - M) := by
        rw [← pow_add, ← hEq]
      rw [this, ← mul_assoc, ← mul_pow]
      norm_num
    rw [hpow] at hbound
    linarith
  have hzero : Filter.Tendsto
      (fun N : ℕ => ((x ^ M / (M.factorial : ℝ)) * (2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ N)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul ((x ^ M / (M.factorial : ℝ)) * (2 : ℝ) ^ M)
  exact squeeze_zero' (Filter.Eventually.of_forall fun N => by positivity) hdom hzero

private def expPoly (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), t ^ n / (n.factorial : ℝ)

private lemma expPoly_zero (N : ℕ) : expPoly N 0 = 1 := by
  induction N with
  | zero => simp [expPoly]
  | succ N ih =>
    unfold expPoly at ih ⊢
    rw [Finset.sum_range_succ, ih, zero_pow (Nat.succ_ne_zero N), zero_div, add_zero]

private lemma hasDerivAt_expPoly (N : ℕ) (t : ℝ) :
    HasDerivAt (expPoly N) (∑ n ∈ Finset.range N, t ^ n / (n.factorial : ℝ)) t := by
  induction N with
  | zero =>
    have hfun : expPoly 0 = fun _ => (1 : ℝ) := by
      ext x; simp [expPoly]
    rw [hfun]
    simpa using hasDerivAt_const t (1 : ℝ)
  | succ N ih =>
    have hfun : expPoly (N + 1) =
        fun x => expPoly N x + x ^ (N + 1) / ((N + 1).factorial : ℝ) := by
      ext x; simp [expPoly, Finset.sum_range_succ]
    rw [hfun, Finset.sum_range_succ]
    have hterm : HasDerivAt (fun x : ℝ => x ^ (N + 1) / ((N + 1).factorial : ℝ))
        (t ^ N / (N.factorial : ℝ)) t := by
      convert ((hasDerivAt_pow (N + 1) t).div_const ((N + 1).factorial : ℝ)) using 1
      rw [Nat.add_sub_cancel, Nat.factorial_succ N, Nat.cast_mul]
      have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      field_simp <;> ring
    exact ih.add hterm

private lemma hasDerivAt_exp_neg_mul_expPoly (N : ℕ) (t : ℝ) :
    HasDerivAt (fun x => Real.exp (-x) * expPoly N x)
      (-Real.exp (-t) * (t ^ N / (N.factorial : ℝ))) t := by
  have hexp : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    convert h1 using 1
    ring
  convert hexp.mul (hasDerivAt_expPoly N t) using 1
  simp only [expPoly, Finset.sum_range_succ]
  ring

private lemma expPoly_le_exp (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    expPoly N x ≤ Real.exp x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [expPoly_zero]
  · let F : ℝ → ℝ := fun t => Real.exp (-t) * expPoly N t
    let F' : ℝ → ℝ := fun t => -Real.exp (-t) * (t ^ N / (N.factorial : ℝ))
    have hderiv : ∀ t, HasDerivAt F (F' t) t := hasDerivAt_exp_neg_mul_expPoly N
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hxpos
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => hderiv t)
    have hF0 : F 0 = 1 := by
      simp [F, expPoly_zero]
    have hFc_nonpos : F' c ≤ 0 := by
      have hc0 : 0 ≤ c := le_of_lt hc.1
      have h1 : 0 ≤ Real.exp (-c) * (c ^ N / (N.factorial : ℝ)) := by positivity
      dsimp [F']
      linarith
    have hFx_le : F x ≤ 1 := by
      rw [hF0, sub_zero] at hslope
      have hdiv : (F x - 1) / x ≤ 0 := hslope ▸ hFc_nonpos
      have hsub : F x - 1 ≤ 0 := (div_nonpos_iff.mp hdiv).elim
        (fun h => absurd h.2 (not_le_of_gt hxpos)) (fun h => h.1)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hFx_le (le_of_lt (Real.exp_pos x))
    dsimp [F] at hmul
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
    exact hmul

private lemma pow_div_factorial_le_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  calc x ^ n / (n.factorial : ℝ)
      ≤ expPoly n x :=
        Finset.single_le_sum (f := fun k => x ^ k / (k.factorial : ℝ))
          (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    _ ≤ Real.exp x := expPoly_le_exp n hx

private lemma tendsto_expPoly (y : ℝ) :
    Filter.Tendsto (fun N => expPoly N y) Filter.atTop (nhds (Real.exp y)) := by
  have hbound : ∀ N : ℕ, |expPoly N y - Real.exp y| ≤
      (Real.exp y * max 1 (Real.exp (-y)) * |y|) * (|y| ^ N / (N.factorial : ℝ)) := by
    intro N
    rcases lt_trichotomy y 0 with hyneg | rfl | hypos
    · let F : ℝ → ℝ := fun t => Real.exp (-t) * expPoly N t
      let F' : ℝ → ℝ := fun t => -Real.exp (-t) * (t ^ N / (N.factorial : ℝ))
      have hderiv : ∀ t, HasDerivAt F (F' t) t := hasDerivAt_exp_neg_mul_expPoly N
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hyneg
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => hderiv t)
      have hF0 : F 0 = 1 := by simp [F, expPoly_zero]
      have hdiff : 1 - F y = (-y) * F' c := by
        rw [hF0, zero_sub] at hslope
        have hny : -y ≠ 0 := by linarith
        rw [eq_div_iff hny] at hslope
        linarith
      have hEq : expPoly N y - Real.exp y = -Real.exp y * (1 - F y) := by
        dsimp [F]
        have h1 : Real.exp y * Real.exp (-y) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc expPoly N y - Real.exp y
            = (Real.exp y * Real.exp (-y)) * expPoly N y - Real.exp y := by rw [h1, one_mul]
          _ = -Real.exp y * (1 - Real.exp (-y) * expPoly N y) := by ring
      rw [hEq, hdiff, abs_mul, abs_neg, abs_of_pos (Real.exp_pos y), abs_mul]
      have habs_y : |-y| = |y| := abs_neg y
      have hFc : |F' c| ≤ max 1 (Real.exp (-y)) * (|y| ^ N / (N.factorial : ℝ)) := by
        dsimp [F']
        rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos (-c)), abs_div, abs_pow,
          show |(N.factorial : ℝ)| = (N.factorial : ℝ) from
            abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))]
        have hexpc : Real.exp (-c) ≤ max 1 (Real.exp (-y)) :=
          le_trans (Real.exp_le_exp.mpr (by linarith [hc.1])) (le_max_right _ _)
        have habsc : |c| ≤ |y| := by
          rw [abs_of_neg hc.2, abs_of_neg hyneg]; linarith [hc.1]
        exact mul_le_mul hexpc (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg c) habsc N)
          (by positivity)) (by positivity) (by positivity)
      rw [habs_y]
      calc Real.exp y * (|y| * |F' c|)
          ≤ Real.exp y * (|y| * (max 1 (Real.exp (-y)) * (|y| ^ N / (N.factorial : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFc (abs_nonneg y))
              (le_of_lt (Real.exp_pos y))
        _ = (Real.exp y * max 1 (Real.exp (-y)) * |y|) * (|y| ^ N / (N.factorial : ℝ)) := by ring
    · simp [expPoly_zero]
    · let F : ℝ → ℝ := fun t => Real.exp (-t) * expPoly N t
      let F' : ℝ → ℝ := fun t => -Real.exp (-t) * (t ^ N / (N.factorial : ℝ))
      have hderiv : ∀ t, HasDerivAt F (F' t) t := hasDerivAt_exp_neg_mul_expPoly N
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hypos
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => hderiv t)
      have hF0 : F 0 = 1 := by simp [F, expPoly_zero]
      have hdiff : F y - 1 = y * F' c := by
        rw [hF0, sub_zero] at hslope
        have hyne : y ≠ 0 := ne_of_gt hypos
        rw [eq_div_iff hyne] at hslope
        linarith
      have hEq : expPoly N y - Real.exp y = Real.exp y * (F y - 1) := by
        dsimp [F]
        have h1 : Real.exp y * Real.exp (-y) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc expPoly N y - Real.exp y
            = (Real.exp y * Real.exp (-y)) * expPoly N y - Real.exp y := by rw [h1, one_mul]
          _ = Real.exp y * (Real.exp (-y) * expPoly N y - 1) := by ring
      rw [hEq, hdiff, abs_mul, abs_of_pos (Real.exp_pos y), abs_mul]
      have hFc : |F' c| ≤ max 1 (Real.exp (-y)) * (|y| ^ N / (N.factorial : ℝ)) := by
        dsimp [F']
        rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos (-c)), abs_div, abs_pow,
          show |(N.factorial : ℝ)| = (N.factorial : ℝ) from
            abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))]
        have hexpc : Real.exp (-c) ≤ max 1 (Real.exp (-y)) := by
          have : Real.exp (-c) ≤ 1 := by
            rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [hc.1])
          exact le_trans this (le_max_left _ _)
        have habsc : |c| ≤ |y| := by
          rw [abs_of_pos hc.1, abs_of_pos hypos]; exact le_of_lt hc.2
        exact mul_le_mul hexpc (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg c) habsc N)
          (by positivity)) (by positivity) (by positivity)
      calc Real.exp y * (|y| * |F' c|)
          ≤ Real.exp y * (|y| * (max 1 (Real.exp (-y)) * (|y| ^ N / (N.factorial : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFc (abs_nonneg y))
              (le_of_lt (Real.exp_pos y))
        _ = (Real.exp y * max 1 (Real.exp (-y)) * |y|) * (|y| ^ N / (N.factorial : ℝ)) := by ring
  have hzero : Filter.Tendsto (fun N => |expPoly N y - Real.exp y|) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N => abs_nonneg _) hbound ?_
    simpa using (tendsto_pow_div_factorial_zero |y| (abs_nonneg y)).const_mul
      (Real.exp y * max 1 (Real.exp (-y)) * |y|)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hzero

private lemma expPoly_add_neg (N : ℕ) (y : ℝ) :
    expPoly (2 * N + 1) y + expPoly (2 * N + 1) (-y) =
      2 * ∑ n ∈ Finset.range (N + 1), y ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  have hsum : ∀ M : ℕ,
      ∑ k ∈ Finset.range (2 * M), (y ^ k / (k.factorial : ℝ) + (-y) ^ k / (k.factorial : ℝ)) =
        2 * ∑ n ∈ Finset.range M, y ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have h2 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have heven : (-y) ^ (2 * M) = y ^ (2 * M) := Even.neg_pow (even_two_mul M) y
      have hodd : (-y) ^ (2 * M + 1) = -(y ^ (2 * M + 1)) := Odd.neg_pow ⟨M, rfl⟩ y
      rw [heven, hodd]
      ring
  have hidx : 2 * N + 1 + 1 = 2 * (N + 1) := by omega
  simp only [expPoly, hidx, ← Finset.sum_add_distrib]
  exact hsum (N + 1)

private lemma iSup_ofReal_eq_of_tendsto {u : ℕ → ℝ} {L : ℝ}
    (hmono : Monotone u) (htend : Filter.Tendsto u Filter.atTop (nhds L)) :
    (⨆ n : ℕ, ENNReal.ofReal (u n)) = ENNReal.ofReal L := by
  apply le_antisymm
  · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
    exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n, fun m hm => hmono hm⟩)
  · have htend' : Filter.Tendsto (fun n => ENNReal.ofReal (u n)) Filter.atTop
        (nhds (ENNReal.ofReal L)) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto).comp htend
    exact le_of_tendsto htend' (Filter.Eventually.of_forall fun n => le_iSup (fun m => ENNReal.ofReal (u m)) n)

/-- Factorial growth of the even moments gives an exponential moment. -/
theorem integrable_exp_of_moments {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : ∀ n : ℕ, Integrable (fun E : ℝ => E ^ n) μ) {C : ℝ} {k : ℕ} (hC : 0 < C)
    (hgrowth : ∀ n : ℕ, ∫ E, E ^ (2 * n) ∂μ ≤ (C ^ (n + 1) * (n + k).factorial) ^ 2) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun E : ℝ => Real.exp (a * |E|)) μ := by
  let a : ℝ := 1 / (2 * C * (2 : ℝ) ^ k)
  have ha : 0 < a := by positivity
  refine ⟨a, ha, ?_⟩
  let g : ℕ → ℝ → ℝ := fun N E =>
    2 * ∑ n ∈ Finset.range (N + 1), (a * E) ^ (2 * n) / ((2 * n).factorial : ℝ)
  let B : ℝ := 4 * C ^ 2 * ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k)
  have hg_nonneg : ∀ N E, 0 ≤ g N E := fun N E => by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro n _
    have : 0 ≤ (a * E) ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
    exact div_nonneg this (Nat.cast_nonneg _)
  have hg_mono : ∀ E, Monotone (fun N => g N E) := by
    intro E N₁ N₂ hN
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hN 1))
    intro n _ _
    have : 0 ≤ (a * E) ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
    exact div_nonneg this (Nat.cast_nonneg _)
  have hg_cont : ∀ N, Continuous (g N) := fun N => by
    dsimp [g]
    fun_prop
  have hg_int : ∀ N, Integrable (g N) μ := by
    intro N
    have hsum : Integrable (fun E => ∑ n ∈ Finset.range (N + 1),
        (a ^ (2 * n) / ((2 * n).factorial : ℝ)) * E ^ (2 * n)) μ :=
      integrable_finset_sum _ fun n _ => (hint (2 * n)).const_mul _
    have heq : g N = fun E => 2 * ∑ n ∈ Finset.range (N + 1),
        (a ^ (2 * n) / ((2 * n).factorial : ℝ)) * E ^ (2 * n) := by
      ext E
      dsimp [g]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_pow]; ring
    rw [heq]
    exact hsum.const_mul 2
  have hg_int_le : ∀ N, ∫ E, g N E ∂μ ≤ B := by
    intro N
    have heq : g N = fun E => 2 * ∑ n ∈ Finset.range (N + 1),
        (a ^ (2 * n) / ((2 * n).factorial : ℝ)) * E ^ (2 * n) := by
      ext E
      dsimp [g]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_pow]; ring
    rw [heq, integral_const_mul, integral_finset_sum _ (fun n _ => (hint (2 * n)).const_mul _)]
    have hterm : ∀ n : ℕ,
        ∫ E, (a ^ (2 * n) / ((2 * n).factorial : ℝ)) * E ^ (2 * n) ∂μ ≤
          (C ^ 2 * ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k)) * (1 / 2 : ℝ) ^ n := by
      intro n
      rw [integral_const_mul]
      have hfac_nat : (n + k).factorial ^ 2 ≤
          (2 * n).factorial * (2 * (k + 1)) ^ (2 * k) * (2 ^ (2 * k)) ^ n := by
        have h1 := sq_factorial_le_double_factorial (n + k)
        have h2 := factorial_add_le (2 * n) (2 * k)
        have h3 : 2 * n + 2 * k ≤ 2 * (k + 1) * 2 ^ n := by
          have hpow := add_one_le_two_pow n
          calc 2 * n + 2 * k ≤ 2 * (k + 1) * (n + 1) := by nlinarith
            _ ≤ 2 * (k + 1) * 2 ^ n := Nat.mul_le_mul_left _ hpow
        have h4 : (2 * n + 2 * k) ^ (2 * k) ≤ (2 * (k + 1)) ^ (2 * k) * (2 ^ (2 * k)) ^ n := by
          calc (2 * n + 2 * k) ^ (2 * k)
              ≤ (2 * (k + 1) * 2 ^ n) ^ (2 * k) := Nat.pow_le_pow_left h3 _
            _ = (2 * (k + 1)) ^ (2 * k) * (2 ^ n) ^ (2 * k) := mul_pow _ _ _
            _ = (2 * (k + 1)) ^ (2 * k) * (2 ^ (2 * k)) ^ n := by
                congr 1
                rw [← pow_mul, mul_comm n (2 * k), pow_mul]
        calc (n + k).factorial ^ 2
            ≤ (2 * (n + k)).factorial := h1
          _ = (2 * n + 2 * k).factorial := by ring_nf
          _ ≤ (2 * n).factorial * (2 * n + 2 * k) ^ (2 * k) := h2
          _ ≤ (2 * n).factorial * ((2 * (k + 1)) ^ (2 * k) * (2 ^ (2 * k)) ^ n) :=
              Nat.mul_le_mul_left _ h4
          _ = (2 * n).factorial * (2 * (k + 1)) ^ (2 * k) * (2 ^ (2 * k)) ^ n := by ring
      have hfac_real : ((n + k).factorial : ℝ) ^ 2 / ((2 * n).factorial : ℝ) ≤
          ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k)) ^ n := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        have hcast : (((n + k).factorial ^ 2 : ℕ) : ℝ) ≤
            ((((2 * n).factorial * (2 * (k + 1)) ^ (2 * k) * (2 ^ (2 * k)) ^ n : ℕ)) : ℝ) := by
          exact_mod_cast hfac_nat
        push_cast at hcast ⊢
        linarith
      have hstep1 : (a ^ (2 * n) / ((2 * n).factorial : ℝ)) * ∫ E, E ^ (2 * n) ∂μ ≤
          (a ^ (2 * n) / ((2 * n).factorial : ℝ)) * (C ^ (n + 1) * ((n + k).factorial : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hgrowth n) (by positivity)
      have hrewrite : (a ^ (2 * n) / ((2 * n).factorial : ℝ)) *
            (C ^ (n + 1) * ((n + k).factorial : ℝ)) ^ 2 =
          (C ^ 2 * (a * C) ^ (2 * n)) *
            (((n + k).factorial : ℝ) ^ 2 / ((2 * n).factorial : ℝ)) := by
        rw [mul_pow, mul_pow, ← pow_mul]
        have : (n + 1) * 2 = 2 * n + 2 := by ring
        rw [this, pow_add]
        ring
      have hstep2 : (C ^ 2 * (a * C) ^ (2 * n)) *
            (((n + k).factorial : ℝ) ^ 2 / ((2 * n).factorial : ℝ)) ≤
          (C ^ 2 * (a * C) ^ (2 * n)) *
            (((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k)) ^ n) :=
        mul_le_mul_of_nonneg_left hfac_real (by positivity)
      have hbase : (a * C) ^ (2 * n) * ((2 : ℝ) ^ (2 * k)) ^ n = (1 / 4 : ℝ) ^ n := by
        have h1 : a * C * (2 : ℝ) ^ k = 1 / 2 := by
          dsimp [a]
          have hCne : C ≠ 0 := ne_of_gt hC
          have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp
        have h2 : (a * C) ^ (2 * n) * ((2 : ℝ) ^ (2 * k)) ^ n =
            ((a * C * (2 : ℝ) ^ k) ^ 2) ^ n := by
          calc (a * C) ^ (2 * n) * ((2 : ℝ) ^ (2 * k)) ^ n
              = ((a * C) ^ 2) ^ n * (((2 : ℝ) ^ k) ^ 2) ^ n := by
                rw [pow_mul (a * C) 2 n, mul_comm 2 k, pow_mul (2 : ℝ) k 2]
            _ = ((a * C) ^ 2 * ((2 : ℝ) ^ k) ^ 2) ^ n := (mul_pow _ _ n).symm
            _ = ((a * C * (2 : ℝ) ^ k) ^ 2) ^ n := by rw [← mul_pow]
        rw [h2, h1]
        norm_num
      have hquarter : (1 / 4 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) n
      calc (a ^ (2 * n) / ((2 * n).factorial : ℝ)) * ∫ E, E ^ (2 * n) ∂μ
          ≤ (C ^ 2 * (a * C) ^ (2 * n)) *
              (((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k)) ^ n) := by
            linarith [hstep1, hrewrite, hstep2]
        _ = (C ^ 2 * ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k)) *
              ((a * C) ^ (2 * n) * ((2 : ℝ) ^ (2 * k)) ^ n) := by ring
        _ = (C ^ 2 * ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k)) * (1 / 4 : ℝ) ^ n := by rw [hbase]
        _ ≤ (C ^ 2 * ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k)) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hquarter (by positivity)
    calc 2 * ∑ n ∈ Finset.range (N + 1),
            ∫ E, (a ^ (2 * n) / ((2 * n).factorial : ℝ)) * E ^ (2 * n) ∂μ
        ≤ 2 * ∑ n ∈ Finset.range (N + 1),
            (C ^ 2 * ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k)) * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hterm n) (by norm_num)
      _ = 2 * ((C ^ 2 * ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k)) *
            ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ n) := by
          congr 1
          rw [← Finset.mul_sum]
      _ ≤ 2 * ((C ^ 2 * ((2 * (k + 1) : ℕ) : ℝ) ^ (2 * k)) * 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (geom_sum_half_le (N + 1)) (by positivity)) (by norm_num)
      _ = B := by dsimp [B]; ring
  have hg_tendsto : ∀ E : ℝ,
      Filter.Tendsto (fun N => g N E) Filter.atTop (nhds (Real.exp (a * E) + Real.exp (-(a * E)))) := by
    intro E
    have hsub : Filter.Tendsto (fun N : ℕ => 2 * N + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have h1 := (tendsto_expPoly (a * E)).comp hsub
    have h2 := (tendsto_expPoly (-(a * E))).comp hsub
    have heq : (fun N => g N E) = (fun N => expPoly (2 * N + 1) (a * E) + expPoly (2 * N + 1) (-(a * E))) := by
      ext N; exact (expPoly_add_neg N (a * E)).symm
    rw [heq]
    exact h1.add h2
  have hlint_cosh : ∫⁻ E, ENNReal.ofReal (Real.exp (a * E) + Real.exp (-(a * E))) ∂μ ≤
      ENNReal.ofReal B := by
    have hsup : (fun E => ENNReal.ofReal (Real.exp (a * E) + Real.exp (-(a * E)))) =
        fun E => ⨆ N : ℕ, ENNReal.ofReal (g N E) := by
      ext E
      exact (iSup_ofReal_eq_of_tendsto (hg_mono E) (hg_tendsto E)).symm
    rw [hsup, lintegral_iSup (fun N => (hg_cont N).measurable.ennreal_ofReal)
      (fun N₁ N₂ hN E => ENNReal.ofReal_le_ofReal (hg_mono E hN))]
    refine iSup_le fun N => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int N)
      (Filter.Eventually.of_forall (hg_nonneg N))]
    exact ENNReal.ofReal_le_ofReal (hg_int_le N)
  have hmeas : AEStronglyMeasurable (fun E : ℝ => Real.exp (a * |E|)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
  refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun E => le_of_lt (Real.exp_pos _))).mpr ?_⟩
  have hle : ∫⁻ E, ENNReal.ofReal (Real.exp (a * |E|)) ∂μ ≤
      ∫⁻ E, ENNReal.ofReal (Real.exp (a * E) + Real.exp (-(a * E))) ∂μ := by
    refine lintegral_mono fun E => ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt 0 E with hE | hE
    · rw [abs_of_nonneg hE]
      linarith [Real.exp_pos (-(a * E))]
    · rw [abs_of_neg hE, mul_neg]
      linarith [Real.exp_pos (a * E)]
  exact lt_of_le_of_lt (le_trans hle hlint_cosh) ENNReal.ofReal_lt_top

/-! ### Taylor series for `exp (I * x)` and density of polynomials -/

private def cosPoly (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n * t ^ (2 * n) / ((2 * n).factorial : ℝ)

private def sinPoly (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)

private lemma cosPoly_zero (N : ℕ) : cosPoly N 0 = 1 := by
  induction N with
  | zero => simp [cosPoly]
  | succ N ih =>
    unfold cosPoly at ih ⊢
    rw [Finset.sum_range_succ, ih, zero_pow (by omega : 2 * (N + 1) ≠ 0), mul_zero, zero_div, add_zero]

private lemma sinPoly_zero (N : ℕ) : sinPoly N 0 = 0 := by
  induction N with
  | zero => simp [sinPoly]
  | succ N ih =>
    unfold sinPoly at ih ⊢
    rw [Finset.sum_range_succ, ih, zero_pow (by omega : 2 * N + 1 ≠ 0), mul_zero, zero_div, add_zero]

private lemma hasDerivAt_cosPoly (N : ℕ) (t : ℝ) :
    HasDerivAt (cosPoly N) (-sinPoly N t) t := by
  induction N with
  | zero =>
    have hfun : cosPoly 0 = fun _ => (1 : ℝ) := by ext x; simp [cosPoly]
    rw [hfun]
    simpa [sinPoly] using hasDerivAt_const t (1 : ℝ)
  | succ N ih =>
    have hfun : cosPoly (N + 1) =
        fun x => cosPoly N x + (-1 : ℝ) ^ (N + 1) * x ^ (2 * (N + 1)) / ((2 * (N + 1)).factorial : ℝ) := by
      ext x; simp [cosPoly, Finset.sum_range_succ]
    rw [hfun]
    have hterm : HasDerivAt
        (fun x : ℝ => (-1 : ℝ) ^ (N + 1) * x ^ (2 * (N + 1)) / ((2 * (N + 1)).factorial : ℝ))
        (-((-1 : ℝ) ^ N * t ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ))) t := by
      have hidx : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
      rw [hidx]
      convert (((hasDerivAt_pow ((2 * N + 1) + 1) t).const_mul ((-1 : ℝ) ^ (N + 1))).div_const
        ((((2 * N + 1) + 1).factorial : ℝ))) using 1
      rw [Nat.add_sub_cancel, Nat.factorial_succ (2 * N + 1), Nat.cast_mul, pow_succ (-1 : ℝ) N]
      have hpos : (((2 * N + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : (((2 * N + 1).factorial : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp <;> ring
    convert ih.add hterm using 1
    simp [sinPoly, Finset.sum_range_succ]
    ring

private lemma hasDerivAt_sinPoly (N : ℕ) (t : ℝ) :
    HasDerivAt (sinPoly N)
      (cosPoly N t - (-1 : ℝ) ^ N * t ^ (2 * N) / ((2 * N).factorial : ℝ)) t := by
  suffices h : HasDerivAt (sinPoly N)
      (∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * t ^ (2 * n) / ((2 * n).factorial : ℝ)) t by
    simpa [cosPoly, Finset.sum_range_succ] using h
  induction N with
  | zero =>
    have hfun : sinPoly 0 = fun _ => (0 : ℝ) := by ext x; simp [sinPoly]
    rw [hfun]
    simpa using hasDerivAt_const t (0 : ℝ)
  | succ N ih =>
    have hfun : sinPoly (N + 1) =
        fun x => sinPoly N x + (-1 : ℝ) ^ N * x ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ) := by
      ext x; simp [sinPoly, Finset.sum_range_succ]
    rw [hfun, Finset.sum_range_succ]
    have hterm : HasDerivAt
        (fun x : ℝ => (-1 : ℝ) ^ N * x ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ))
        ((-1 : ℝ) ^ N * t ^ (2 * N) / ((2 * N).factorial : ℝ)) t := by
      convert (((hasDerivAt_pow (2 * N + 1) t).const_mul ((-1 : ℝ) ^ N)).div_const
        (((2 * N + 1).factorial : ℝ))) using 1
      rw [Nat.add_sub_cancel, Nat.factorial_succ (2 * N), Nat.cast_mul]
      have hpos : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : (((2 * N).factorial : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp <;> ring
    exact ih.add hterm

private lemma tendsto_cosPoly_sinPoly (x : ℝ) :
    Filter.Tendsto (fun N => cosPoly N x) Filter.atTop (nhds (Real.cos x)) ∧
    Filter.Tendsto (fun N => sinPoly N x) Filter.atTop (nhds (Real.sin x)) := by
  have hUV : ∀ N : ℕ,
      |Real.cos x * cosPoly N x + Real.sin x * sinPoly N x - 1| ≤
        |x| * (|x| ^ (2 * N) / ((2 * N).factorial : ℝ)) ∧
      |-Real.sin x * cosPoly N x + Real.cos x * sinPoly N x| ≤
        |x| * (|x| ^ (2 * N) / ((2 * N).factorial : ℝ)) := by
    intro N
    let U : ℝ → ℝ := fun t => Real.cos t * cosPoly N t + Real.sin t * sinPoly N t
    let U' : ℝ → ℝ := fun t => -Real.sin t * ((-1 : ℝ) ^ N * t ^ (2 * N) / ((2 * N).factorial : ℝ))
    let V : ℝ → ℝ := fun t => -Real.sin t * cosPoly N t + Real.cos t * sinPoly N t
    let V' : ℝ → ℝ := fun t => -Real.cos t * ((-1 : ℝ) ^ N * t ^ (2 * N) / ((2 * N).factorial : ℝ))
    have hU : ∀ t, HasDerivAt U (U' t) t := fun t => by
      convert ((Real.hasDerivAt_cos t).mul (hasDerivAt_cosPoly N t)).add
        ((Real.hasDerivAt_sin t).mul (hasDerivAt_sinPoly N t)) using 1
      dsimp [U']
      ring
    have hV : ∀ t, HasDerivAt V (V' t) t := fun t => by
      convert (((Real.hasDerivAt_sin t).neg).mul (hasDerivAt_cosPoly N t)).add
        ((Real.hasDerivAt_cos t).mul (hasDerivAt_sinPoly N t)) using 1
      dsimp [V']
      ring
    have hU0 : U 0 = 1 := by
      simp [U, cosPoly_zero, sinPoly_zero]
    have hV0 : V 0 = 0 := by
      simp [V, cosPoly_zero, sinPoly_zero]
    have hbound_aux : ∀ (F F' : ℝ → ℝ),
        (∀ t, HasDerivAt F (F' t) t) →
        (∀ t, |F' t| ≤ |t| ^ (2 * N) / ((2 * N).factorial : ℝ)) →
        |F x - F 0| ≤ |x| * (|x| ^ (2 * N) / ((2 * N).factorial : ℝ)) := by
      intro F F' hF hF'
      rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hxneg
          (fun t _ => (hF t).continuousAt.continuousWithinAt) (fun t _ => hF t)
        have hEq : F x - F 0 = x * F' c := by
          have hne : 0 - x ≠ 0 := by linarith
          rw [eq_div_iff hne] at hslope
          linarith
        rw [hEq, abs_mul]
        have habsc : |c| ≤ |x| := by
          rw [abs_of_neg hc.2, abs_of_neg hxneg]; linarith [hc.1]
        exact mul_le_mul_of_nonneg_left
          (le_trans (hF' c) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg c) habsc _)
            (Nat.cast_nonneg _))) (abs_nonneg x)
      · simp
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hxpos
          (fun t _ => (hF t).continuousAt.continuousWithinAt) (fun t _ => hF t)
        have hEq : F x - F 0 = x * F' c := by
          have hne : x - 0 ≠ 0 := by linarith
          rw [eq_div_iff hne] at hslope
          linarith
        rw [hEq, abs_mul]
        have habsc : |c| ≤ |x| := by
          rw [abs_of_pos hc.1, abs_of_pos hxpos]; exact le_of_lt hc.2
        exact mul_le_mul_of_nonneg_left
          (le_trans (hF' c) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg c) habsc _)
            (Nat.cast_nonneg _))) (abs_nonneg x)
    have hU'bound : ∀ t, |U' t| ≤ |t| ^ (2 * N) / ((2 * N).factorial : ℝ) := fun t => by
      dsimp [U']
      rw [abs_mul, abs_neg, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, show |((2 * N).factorial : ℝ)| = ((2 * N).factorial : ℝ) from
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      calc |Real.sin t| * (|t| ^ (2 * N) / ((2 * N).factorial : ℝ))
          ≤ 1 * (|t| ^ (2 * N) / ((2 * N).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (by positivity)
        _ = |t| ^ (2 * N) / ((2 * N).factorial : ℝ) := one_mul _
    have hV'bound : ∀ t, |V' t| ≤ |t| ^ (2 * N) / ((2 * N).factorial : ℝ) := fun t => by
      dsimp [V']
      rw [abs_mul, abs_neg, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, show |((2 * N).factorial : ℝ)| = ((2 * N).factorial : ℝ) from
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      calc |Real.cos t| * (|t| ^ (2 * N) / ((2 * N).factorial : ℝ))
          ≤ 1 * (|t| ^ (2 * N) / ((2 * N).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (by positivity)
        _ = |t| ^ (2 * N) / ((2 * N).factorial : ℝ) := one_mul _
    constructor
    · have h := hbound_aux U U' hU hU'bound
      rw [hU0] at h
      exact h
    · have h := hbound_aux V V' hV hV'bound
      rw [hV0, sub_zero] at h
      exact h
  have hsub_tendsto : Filter.Tendsto (fun N : ℕ => 2 * |x| * (|x| ^ (2 * N) / ((2 * N).factorial : ℝ)))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    simpa using ((tendsto_pow_div_factorial_zero |x| (abs_nonneg x)).comp h2).const_mul (2 * |x|)
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hsub_tendsto
    rw [Real.norm_eq_abs]
    have hEq : cosPoly N x - Real.cos x =
        Real.cos x * (Real.cos x * cosPoly N x + Real.sin x * sinPoly N x - 1) -
        Real.sin x * (-Real.sin x * cosPoly N x + Real.cos x * sinPoly N x) := by
      have hcs := Real.cos_sq_add_sin_sq x
      calc cosPoly N x - Real.cos x
          = (Real.cos x ^ 2 + Real.sin x ^ 2) * cosPoly N x - Real.cos x := by rw [hcs, one_mul]
        _ = Real.cos x * (Real.cos x * cosPoly N x + Real.sin x * sinPoly N x - 1) -
            Real.sin x * (-Real.sin x * cosPoly N x + Real.cos x * sinPoly N x) := by ring
    rw [hEq]
    calc |Real.cos x * (Real.cos x * cosPoly N x + Real.sin x * sinPoly N x - 1) -
            Real.sin x * (-Real.sin x * cosPoly N x + Real.cos x * sinPoly N x)|
        ≤ |Real.cos x * (Real.cos x * cosPoly N x + Real.sin x * sinPoly N x - 1)| +
            |Real.sin x * (-Real.sin x * cosPoly N x + Real.cos x * sinPoly N x)| :=
          abs_sub _ _
      _ = |Real.cos x| * |Real.cos x * cosPoly N x + Real.sin x * sinPoly N x - 1| +
            |Real.sin x| * |-Real.sin x * cosPoly N x + Real.cos x * sinPoly N x| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (|x| * (|x| ^ (2 * N) / ((2 * N).factorial : ℝ))) +
            1 * (|x| * (|x| ^ (2 * N) / ((2 * N).factorial : ℝ))) :=
          add_le_add (mul_le_mul (Real.abs_cos_le_one x) (hUV N).1 (abs_nonneg _) zero_le_one)
            (mul_le_mul (Real.abs_sin_le_one x) (hUV N).2 (abs_nonneg _) zero_le_one)
      _ = 2 * |x| * (|x| ^ (2 * N) / ((2 * N).factorial : ℝ)) := by ring
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hsub_tendsto
    rw [Real.norm_eq_abs]
    have hEq : sinPoly N x - Real.sin x =
        Real.sin x * (Real.cos x * cosPoly N x + Real.sin x * sinPoly N x - 1) +
        Real.cos x * (-Real.sin x * cosPoly N x + Real.cos x * sinPoly N x) := by
      have hcs := Real.cos_sq_add_sin_sq x
      calc sinPoly N x - Real.sin x
          = (Real.cos x ^ 2 + Real.sin x ^ 2) * sinPoly N x - Real.sin x := by rw [hcs, one_mul]
        _ = Real.sin x * (Real.cos x * cosPoly N x + Real.sin x * sinPoly N x - 1) +
            Real.cos x * (-Real.sin x * cosPoly N x + Real.cos x * sinPoly N x) := by ring
    rw [hEq]
    calc |Real.sin x * (Real.cos x * cosPoly N x + Real.sin x * sinPoly N x - 1) +
            Real.cos x * (-Real.sin x * cosPoly N x + Real.cos x * sinPoly N x)|
        ≤ |Real.sin x * (Real.cos x * cosPoly N x + Real.sin x * sinPoly N x - 1)| +
            |Real.cos x * (-Real.sin x * cosPoly N x + Real.cos x * sinPoly N x)| :=
          abs_add_le _ _
      _ = |Real.sin x| * |Real.cos x * cosPoly N x + Real.sin x * sinPoly N x - 1| +
            |Real.cos x| * |-Real.sin x * cosPoly N x + Real.cos x * sinPoly N x| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (|x| * (|x| ^ (2 * N) / ((2 * N).factorial : ℝ))) +
            1 * (|x| * (|x| ^ (2 * N) / ((2 * N).factorial : ℝ))) :=
          add_le_add (mul_le_mul (Real.abs_sin_le_one x) (hUV N).1 (abs_nonneg _) zero_le_one)
            (mul_le_mul (Real.abs_cos_le_one x) (hUV N).2 (abs_nonneg _) zero_le_one)
      _ = 2 * |x| * (|x| ^ (2 * N) / ((2 * N).factorial : ℝ)) := by ring

private lemma sum_I_mul_pow_div_factorial (N : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (2 * N + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ) =
      (cosPoly N x : ℂ) + Complex.I * (sinPoly N x : ℂ) := by
  induction N with
  | zero => simp [cosPoly, sinPoly]
  | succ N ih =>
    have hidx : 2 * (N + 1) + 1 = ((2 * N + 1) + 1) + 1 := by omega
    rw [hidx, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [cosPoly, sinPoly, Finset.sum_range_succ, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hodd : (Complex.I * (x : ℂ)) ^ (2 * N + 1) =
        Complex.I * ((-1 : ℂ) ^ N * (x : ℂ) ^ (2 * N + 1)) := by
      rw [mul_pow, pow_succ, pow_mul, hI2]; ring
    have heven : (Complex.I * (x : ℂ)) ^ (2 * N + 2) =
        (-1 : ℂ) ^ (N + 1) * (x : ℂ) ^ (2 * (N + 1)) := by
      have h2 : 2 * (N + 1) = 2 * N + 2 := by omega
      rw [h2, mul_pow, ← h2, pow_mul, hI2]
    have hidx2 : 2 * N + 1 + 1 = 2 * N + 2 := by omega
    have hidx3 : 2 * (N + 1) = 2 * N + 2 := by omega
    rw [hidx2, hodd, heven, hidx3]
    ring

private lemma tendsto_sum_exp_I_mul (x : ℝ) :
    Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (2 * N + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ))
      Filter.atTop (nhds (Complex.exp (Complex.I * (x : ℂ)))) := by
  have ⟨hcos, hsin⟩ := tendsto_cosPoly_sinPoly x
  have h1 : Filter.Tendsto (fun N => (cosPoly N x : ℂ)) Filter.atTop (nhds (Real.cos x : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto).comp hcos
  have h2 : Filter.Tendsto (fun N => Complex.I * (sinPoly N x : ℂ)) Filter.atTop
      (nhds (Complex.I * (Real.sin x : ℂ))) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto).comp hsin).const_mul Complex.I
  have hlim : (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) = Complex.exp (Complex.I * (x : ℂ)) := by
    rw [mul_comm Complex.I (x : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  simpa only [sum_I_mul_pow_div_factorial, hlim] using h1.add h2

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  have h : ‖z‖ ^ 2 = (⟪z, z⟫_ℂ).re := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) z
  rw [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
  rw [h]
  ring

private lemma integrable_exp_half_mul_norm {μ : Measure ℝ} {a : ℝ}
    (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    Integrable (fun E : ℝ => Real.exp ((a / 2) * |E|) * ‖f E‖) μ := by
  have hdom : Integrable (fun E : ℝ => (Real.exp (a * |E|) + ‖f E‖ ^ 2) / 2) μ :=
    (hexp.add hf.norm.integrable_sq).div_const 2
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun E => ?_)
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable.norm
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (norm_nonneg _))]
    have hsq : Real.exp ((a / 2) * |E|) ^ 2 = Real.exp (a * |E|) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp ((a / 2) * |E|) - ‖f E‖)]

private lemma integrable_pow_mul_of_exp_mul_norm {μ : Measure ℝ} {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f μ)
    (hdom : Integrable (fun E : ℝ => Real.exp (b * |E|) * ‖f E‖) μ) (k : ℕ) :
    Integrable (fun E : ℝ => ((E ^ k : ℝ) : ℂ) * f E) μ := by
  have hmeas : AEStronglyMeasurable (fun E : ℝ => ((E ^ k : ℝ) : ℂ) * f E) μ :=
    ((Complex.continuous_ofReal.comp (continuous_pow k)).aestronglyMeasurable).mul hf_meas
  refine (hdom.const_mul ((k.factorial : ℝ) / b ^ k)).mono' hmeas
    (Filter.Eventually.of_forall fun E => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
  have hpow := pow_div_factorial_le_exp k (mul_nonneg (le_of_lt hb) (abs_nonneg E))
  rw [mul_pow] at hpow
  have hle : |E| ^ k ≤ ((k.factorial : ℝ) / b ^ k) * Real.exp (b * |E|) := by
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hbpow : (0 : ℝ) < b ^ k := pow_pos hb k
    rw [div_le_iff₀ hfac] at hpow
    rw [div_mul_eq_mul_div, le_div_iff₀ hbpow]
    rw [mul_comm (|E| ^ k), mul_comm (k.factorial : ℝ)]
    exact hpow
  calc |E| ^ k * ‖f E‖
      ≤ (((k.factorial : ℝ) / b ^ k) * Real.exp (b * |E|)) * ‖f E‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = ((k.factorial : ℝ) / b ^ k) * (Real.exp (b * |E|) * ‖f E‖) := by ring

private lemma ae_eq_zero_of_moments_real {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a)
    (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) {g : ℝ → ℝ} (hg : MemLp g 2 μ)
    (horth : ∀ n : ℕ, ∫ E : ℝ, E ^ n * g E ∂μ = 0) : g =ᵐ[μ] 0 := by
  let gc : ℝ → ℂ := fun E => (g E : ℂ)
  have hgc : MemLp gc 2 μ := by
    have hmeas : AEStronglyMeasurable gc μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr (by
      simpa [gc, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hg.integrable_sq)
  let b : ℝ := a / 2
  have hb : 0 < b := half_pos ha
  have hdom : Integrable (fun E : ℝ => Real.exp (b * |E|) * ‖gc E‖) μ :=
    integrable_exp_half_mul_norm hexp hgc
  let P : ℝ → Prop := fun t => ∀ k : ℕ,
    ∫ E : ℝ, ((E ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) * gc E ∂μ = 0
  have hnorm_exp_I : ∀ (t E : ℝ), ‖Complex.exp (Complex.I * (t : ℂ) * (E : ℂ))‖ = 1 := by
    intro t E
    rw [Complex.norm_exp]
    simp
  have hP0 : P 0 := by
    intro k
    have hint_k : Integrable (fun E : ℝ => E ^ k * g E) μ := by
      have h1 := integrable_pow_mul_of_exp_mul_norm hb hgc.aestronglyMeasurable hdom k
      have h2 := Complex.reCLM.integrable_comp h1
      refine h2.congr (Filter.Eventually.of_forall fun E => ?_)
      simp only [Function.comp_apply, Complex.reCLM_apply, gc, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_k
    rw [horth k] at hcomm
    simpa [gc, Complex.ofRealCLM_apply, Complex.ofReal_mul] using hcomm
  have hstep : ∀ (t h : ℝ), |h| ≤ b / 2 → P t → P (t + h) := by
    intro t h hh hPt k
    let F : ℕ → ℝ → ℂ := fun N E =>
      ∑ n ∈ Finset.range (2 * N + 1),
        ((Complex.I * (h : ℂ)) ^ n / (n.factorial : ℂ)) *
        (((E ^ (k + n) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) * gc E)
    have hterm_int : ∀ n : ℕ, Integrable
        (fun E : ℝ => ((Complex.I * (h : ℂ)) ^ n / (n.factorial : ℂ)) *
          (((E ^ (k + n) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) * gc E)) μ := by
      intro n
      apply Integrable.const_mul
      have hdom_t : Integrable (fun E : ℝ => Real.exp (b * |E|) * ‖Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) * gc E‖) μ := by
        simpa [norm_mul, hnorm_exp_I] using hdom
      have hmeas_t : AEStronglyMeasurable (fun E : ℝ => Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) * gc E) μ :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
          hgc.aestronglyMeasurable
      simpa [mul_assoc] using integrable_pow_mul_of_exp_mul_norm hb hmeas_t hdom_t (k + n)
    have hF_meas : ∀ N, AEStronglyMeasurable (F N) μ := fun N =>
      (integrable_finset_sum _ fun n _ => hterm_int n).aestronglyMeasurable
    have hF_int_zero : ∀ N, ∫ E, F N E ∂μ = 0 := by
      intro N
      dsimp [F]
      rw [integral_finset_sum _ fun n _ => hterm_int n]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [integral_const_mul, hPt (k + n), mul_zero]
    let bound : ℝ → ℝ := fun E =>
      ((k.factorial : ℝ) / (b / 2) ^ k) * (Real.exp (b * |E|) * ‖gc E‖)
    have hbound_int : Integrable bound μ := hdom.const_mul _
    have hF_bound : ∀ N, ∀ᵐ E ∂μ, ‖F N E‖ ≤ bound E := fun N => Filter.Eventually.of_forall fun E => by
      dsimp [F, bound]
      have hsum_le : ‖∑ n ∈ Finset.range (2 * N + 1),
            ((Complex.I * (h : ℂ)) ^ n / (n.factorial : ℂ)) *
            (((E ^ (k + n) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) * gc E)‖ ≤
          ∑ n ∈ Finset.range (2 * N + 1),
            ((|h| * |E|) ^ n / (n.factorial : ℝ)) * (|E| ^ k * ‖gc E‖) := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_pow, hnorm_exp_I, mul_one, pow_add, mul_pow]
        exact le_of_eq (by ring)
      rw [← Finset.sum_mul] at hsum_le
      have hexp_h : ∑ n ∈ Finset.range (2 * N + 1), (|h| * |E|) ^ n / (n.factorial : ℝ) ≤
          Real.exp ((b / 2) * |E|) :=
        le_trans (expPoly_le_exp (2 * N) (mul_nonneg (abs_nonneg h) (abs_nonneg E)))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh (abs_nonneg E)))
      have hpow_k : |E| ^ k ≤ ((k.factorial : ℝ) / (b / 2) ^ k) * Real.exp ((b / 2) * |E|) := by
        have h1 := pow_div_factorial_le_exp k (mul_nonneg (le_of_lt (half_pos hb)) (abs_nonneg E))
        rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (half_pos hb) k)]
        rw [mul_comm (|E| ^ k), mul_comm (k.factorial : ℝ)]
        exact h1
      calc ‖∑ n ∈ Finset.range (2 * N + 1),
              ((Complex.I * (h : ℂ)) ^ n / (n.factorial : ℂ)) *
              (((E ^ (k + n) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) * gc E)‖
          ≤ (∑ n ∈ Finset.range (2 * N + 1), (|h| * |E|) ^ n / (n.factorial : ℝ)) *
              (|E| ^ k * ‖gc E‖) := hsum_le
        _ ≤ Real.exp ((b / 2) * |E|) *
              ((((k.factorial : ℝ) / (b / 2) ^ k) * Real.exp ((b / 2) * |E|)) * ‖gc E‖) :=
            mul_le_mul hexp_h (mul_le_mul_of_nonneg_right hpow_k (norm_nonneg _))
              (by positivity) (le_of_lt (Real.exp_pos _))
        _ = ((k.factorial : ℝ) / (b / 2) ^ k) *
              ((Real.exp ((b / 2) * |E|) * Real.exp ((b / 2) * |E|)) * ‖gc E‖) := by ring
        _ = ((k.factorial : ℝ) / (b / 2) ^ k) * (Real.exp (b * |E|) * ‖gc E‖) := by
            have hadd : (b / 2) * |E| + (b / 2) * |E| = b * |E| := by ring
            rw [← Real.exp_add, hadd]
    have hF_lim : ∀ᵐ E ∂μ, Filter.Tendsto (fun N => F N E) Filter.atTop
        (nhds (((E ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * (E : ℂ)) * gc E)) :=
      Filter.Eventually.of_forall fun E => by
        have hEq_N : ∀ N : ℕ, F N E =
            (∑ n ∈ Finset.range (2 * N + 1), (Complex.I * ((h * E : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) *
            (((E ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) * gc E) := by
          intro N
          dsimp [F]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [Complex.ofReal_pow, Complex.ofReal_mul, pow_add, mul_pow]
          ring
        have hEq_lim : Complex.exp (Complex.I * ((h * E : ℝ) : ℂ)) *
            (((E ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) * gc E) =
            ((E ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * (E : ℂ)) * gc E := by
          have hexp_mul : Complex.exp (Complex.I * ((h * E : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) =
              Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * (E : ℂ)) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc Complex.exp (Complex.I * ((h * E : ℝ) : ℂ)) *
                (((E ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) * gc E)
              = ((E ^ k : ℝ) : ℂ) * (Complex.exp (Complex.I * ((h * E : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * (t : ℂ) * (E : ℂ))) * gc E := by ring
            _ = ((E ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * ((t + h : ℝ) : ℂ) * (E : ℂ)) * gc E := by
                rw [hexp_mul]
        simp_rw [hEq_N]
        rw [← hEq_lim]
        exact (tendsto_sum_exp_I_mul (h * E)).mul_const _
    have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
    have hconst : Filter.Tendsto (fun N => ∫ E, F N E ∂μ) Filter.atTop (nhds 0) := by
      simpa [hF_int_zero] using tendsto_const_nhds
    exact tendsto_nhds_unique htend hconst
  have hPall : ∀ t : ℝ, P t := by
    intro t
    obtain ⟨m, hm⟩ := exists_nat_ge (|t| / (b / 2))
    let h : ℝ := t / ((m + 1 : ℕ) : ℝ)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hh : |h| ≤ b / 2 := by
      dsimp [h]
      rw [abs_div, show |((m + 1 : ℕ) : ℝ)| = ((m + 1 : ℕ) : ℝ) from abs_of_pos hm1_pos,
        div_le_iff₀ hm1_pos]
      have h1 : |t| ≤ (b / 2) * (m : ℝ) := by
        have := (div_le_iff₀ (half_pos hb)).mp hm
        linarith
      have h2 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      nlinarith
    have hind : ∀ j : ℕ, P ((j : ℝ) * h) := by
      intro j
      induction j with
      | zero => simpa using hP0
      | succ j ih =>
        have hadd : ((j + 1 : ℕ) : ℝ) * h = (j : ℝ) * h + h := by push_cast; ring
        rw [hadd]
        exact hstep ((j : ℝ) * h) h hh ih
    have hfinal : ((m + 1 : ℕ) : ℝ) * h = t := by
      dsimp [h]
      exact mul_div_cancel₀ t (ne_of_gt hm1_pos)
    rw [← hfinal]
    exact hind (m + 1)
  -- Now use measurable version `g'` and characteristic functions of positive/negative parts
  have hg_int : Integrable g μ := hg.integrable one_le_two
  let g' : ℝ → ℝ := hg_int.aestronglyMeasurable.mk g
  have hg'_meas : Measurable g' := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[μ] g' := hg_int.aestronglyMeasurable.ae_eq_mk
  have hg'_int : Integrable g' μ := hg_int.congr hg_ae
  let gpos : ℝ → ℝ := fun E => max (g' E) 0
  let gneg : ℝ → ℝ := fun E => max (-g' E) 0
  have hgpos_meas : Measurable gpos := hg'_meas.max measurable_const
  have hgneg_meas : Measurable gneg := hg'_meas.neg.max measurable_const
  have hgpos_nonneg : ∀ E, 0 ≤ gpos E := fun E => le_max_right _ _
  have hgneg_nonneg : ∀ E, 0 ≤ gneg E := fun E => le_max_right _ _
  have hgpos_int : Integrable gpos μ := by
    refine hg'_int.norm.mono' hgpos_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun E => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hgpos_nonneg E), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hgneg_int : Integrable gneg μ := by
    refine hg'_int.norm.mono' hgneg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun E => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hgneg_nonneg E), Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  let μpos : Measure ℝ := μ.withDensity (fun E => ENNReal.ofReal (gpos E))
  let μneg : Measure ℝ := μ.withDensity (fun E => ENNReal.ofReal (gneg E))
  haveI : IsFiniteMeasure μpos := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hgpos_nonneg)).mp
      hgpos_int.hasFiniteIntegral⟩
  haveI : IsFiniteMeasure μneg := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hgneg_nonneg)).mp
      hgneg_int.hasFiniteIntegral⟩
  have hcf : charFun μpos = charFun μneg := by
    ext t
    rw [charFun_apply, charFun_apply]
    dsimp only [μpos, μneg]
    rw [integral_withDensity_eq_integral_toReal_smul hgpos_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rw [integral_withDensity_eq_integral_toReal_smul hgneg_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcexp_meas : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I)) μ :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const)).aestronglyMeasurable
    have hcexp_norm : ∀ x : ℝ, ‖Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I)‖ = 1 := fun x => by
      rw [Complex.norm_exp]; simp
    have hint_pos : Integrable
        (fun x : ℝ => (ENNReal.ofReal (gpos x)).toReal • Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I)) μ := by
      refine hgpos_int.mono' (hgpos_meas.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul hcexp_meas)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_smul, Real.norm_eq_abs, ENNReal.toReal_ofReal (hgpos_nonneg x),
        abs_of_nonneg (hgpos_nonneg x), hcexp_norm, mul_one]
    have hint_neg : Integrable
        (fun x : ℝ => (ENNReal.ofReal (gneg x)).toReal • Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I)) μ := by
      refine hgneg_int.mono' (hgneg_meas.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul hcexp_meas)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_smul, Real.norm_eq_abs, ENNReal.toReal_ofReal (hgneg_nonneg x),
        abs_of_nonneg (hgneg_nonneg x), hcexp_norm, mul_one]
    apply sub_eq_zero.mp
    rw [← integral_sub hint_pos hint_neg]
    have hcongr : (fun x : ℝ =>
        (ENNReal.ofReal (gpos x)).toReal • Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I) -
        (ENNReal.ofReal (gneg x)).toReal • Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I)) =ᵐ[μ]
        (fun x : ℝ => ((x ^ 0 : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * gc x) := by
      filter_upwards [hg_ae] with x hx
      rw [ENNReal.toReal_ofReal (hgpos_nonneg x), ENNReal.toReal_ofReal (hgneg_nonneg x),
        Complex.real_smul, Complex.real_smul, pow_zero, Complex.ofReal_one, one_mul]
      have hdiff : gpos x - gneg x = g' x := by
        dsimp [gpos, gneg]
        rcases le_total (g' x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      have hphase : ((⟪x, t⟫_ℝ : ℝ) : ℂ) * Complex.I = Complex.I * (t : ℂ) * (x : ℂ) := by
        rw [RCLike.inner_apply]
        have hconj : (starRingEnd ℝ) x = x := by simp
        rw [hconj]
        push_cast
        ring
      rw [hphase]
      dsimp [gc]
      rw [hx, ← hdiff, Complex.ofReal_sub]
      ring
    rw [integral_congr_ae hcongr]
    exact hPall t 0
  have hmeas_eq : μpos = μneg := Measure.ext_of_charFun hcf
  have hle0 : ∀ᵐ E ∂μ, g' E ≤ 0 := by
    let s : Set ℝ := {E | 0 < g' E}
    have hs : MeasurableSet s := measurableSet_lt measurable_const hg'_meas
    have hμneg_s : μneg s = 0 := by
      rw [withDensity_apply _ hs]
      have h0 : ∀ E ∈ s, ENNReal.ofReal (gneg E) = 0 := by
        intro E hE
        have : gneg E = 0 := max_eq_right (by linarith [Set.mem_setOf.mp hE])
        simp [this]
      exact (lintegral_eq_zero_iff hgneg_meas.ennreal_ofReal).mpr
        ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall h0))
    have hμpos_s : ∫⁻ E in s, ENNReal.ofReal (gpos E) ∂μ = 0 := by
      calc ∫⁻ E in s, ENNReal.ofReal (gpos E) ∂μ
          = μpos s := (withDensity_apply _ hs).symm
        _ = μneg s := congrArg (fun ν => ν s) hmeas_eq
        _ = 0 := hμneg_s
    have hae_s : ∀ᵐ E ∂μ, E ∈ s → ENNReal.ofReal (gpos E) = 0 :=
      (ae_restrict_iff' hs).mp ((lintegral_eq_zero_iff hgpos_meas.ennreal_ofReal).mp hμpos_s)
    filter_upwards [hae_s] with E hE
    by_contra hlt
    push_neg at hlt
    have hzero : ENNReal.ofReal (gpos E) = 0 := hE hlt
    have hle : gpos E ≤ 0 := ENNReal.ofReal_eq_zero.mp hzero
    have : g' E ≤ gpos E := le_max_left _ _
    linarith
  have hge0 : ∀ᵐ E ∂μ, 0 ≤ g' E := by
    let s : Set ℝ := {E | g' E < 0}
    have hs : MeasurableSet s := measurableSet_lt hg'_meas measurable_const
    have hμpos_s : μpos s = 0 := by
      rw [withDensity_apply _ hs]
      have h0 : ∀ E ∈ s, ENNReal.ofReal (gpos E) = 0 := by
        intro E hE
        have : gpos E = 0 := max_eq_right (le_of_lt (Set.mem_setOf.mp hE))
        simp [this]
      exact (lintegral_eq_zero_iff hgpos_meas.ennreal_ofReal).mpr
        ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall h0))
    have hμneg_s : ∫⁻ E in s, ENNReal.ofReal (gneg E) ∂μ = 0 := by
      calc ∫⁻ E in s, ENNReal.ofReal (gneg E) ∂μ
          = μneg s := (withDensity_apply _ hs).symm
        _ = μpos s := congrArg (fun ν => ν s) hmeas_eq.symm
        _ = 0 := hμpos_s
    have hae_s : ∀ᵐ E ∂μ, E ∈ s → ENNReal.ofReal (gneg E) = 0 :=
      (ae_restrict_iff' hs).mp ((lintegral_eq_zero_iff hgneg_meas.ennreal_ofReal).mp hμneg_s)
    filter_upwards [hae_s] with E hE
    by_contra hlt
    push_neg at hlt
    have hzero : ENNReal.ofReal (gneg E) = 0 := hE hlt
    have hle : gneg E ≤ 0 := ENNReal.ofReal_eq_zero.mp hzero
    have : -g' E ≤ gneg E := le_max_left _ _
    linarith
  filter_upwards [hg_ae, hle0, hge0] with E hE h1 h2
  rw [hE]
  exact le_antisymm h1 h2

/-- Polynomials are dense in `L²(μ)` when `μ` has an exponential moment: a square integrable
function that is orthogonal to all powers vanishes. -/
theorem ae_eq_zero_of_moments {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a)
    (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) {f : ℝ → ℂ} (hf : MemLp f 2 μ)
    (horth : ∀ n : ℕ, ∫ E : ℝ, ((E ^ n : ℝ) : ℂ) * f E ∂μ = 0) : f =ᵐ[μ] 0 := by
  have hdom : Integrable (fun E : ℝ => Real.exp ((a / 2) * |E|) * ‖f E‖) μ :=
    integrable_exp_half_mul_norm hexp hf
  have hint_pow : ∀ n : ℕ, Integrable (fun E : ℝ => ((E ^ n : ℝ) : ℂ) * f E) μ := fun n =>
    integrable_pow_mul_of_exp_mul_norm (half_pos ha) hf.aestronglyMeasurable hdom n
  have hf_re : MemLp (fun E => (f E).re) 2 μ := by
    have hmeas : AEStronglyMeasurable (fun E => (f E).re) μ :=
      Complex.continuous_re.comp_aestronglyMeasurable hf.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine hf.norm.integrable_sq.mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hmeas.norm)
      (Filter.Eventually.of_forall fun E => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs,
      complex_norm_sq_eq (f E)]
    linarith [sq_nonneg (f E).im]
  have hf_im : MemLp (fun E => (f E).im) 2 μ := by
    have hmeas : AEStronglyMeasurable (fun E => (f E).im) μ :=
      Complex.continuous_im.comp_aestronglyMeasurable hf.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine hf.norm.integrable_sq.mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hmeas.norm)
      (Filter.Eventually.of_forall fun E => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs,
      complex_norm_sq_eq (f E)]
    linarith [sq_nonneg (f E).re]
  have horth_re : ∀ n : ℕ, ∫ E : ℝ, E ^ n * (f E).re ∂μ = 0 := by
    intro n
    have hcomm := Complex.reCLM.integral_comp_comm (hint_pow n)
    have heq : (fun E : ℝ => Complex.reCLM (((E ^ n : ℝ) : ℂ) * f E)) =
        fun E : ℝ => E ^ n * (f E).re := by
      ext E
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [heq, horth n] at hcomm
    simpa using hcomm
  have horth_im : ∀ n : ℕ, ∫ E : ℝ, E ^ n * (f E).im ∂μ = 0 := by
    intro n
    have hcomm := Complex.imCLM.integral_comp_comm (hint_pow n)
    have heq : (fun E : ℝ => Complex.imCLM (((E ^ n : ℝ) : ℂ) * f E)) =
        fun E : ℝ => E ^ n * (f E).im := by
      ext E
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
    rw [heq, horth n] at hcomm
    simpa using hcomm
  have hre0 : (fun E => (f E).re) =ᵐ[μ] 0 := ae_eq_zero_of_moments_real ha hexp hf_re horth_re
  have him0 : (fun E => (f E).im) =ᵐ[μ] 0 := ae_eq_zero_of_moments_real ha hexp hf_im horth_im
  filter_upwards [hre0, him0] with E hre him
  apply Complex.ext
  · exact hre
  · exact him

private lemma memLp_pow_complex {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) (n : ℕ) :
    MemLp (fun E : ℝ => ((E ^ n : ℝ) : ℂ)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun E : ℝ => ((E ^ n : ℝ) : ℂ)) μ :=
    (Complex.continuous_ofReal.comp (continuous_pow n)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine (hexp.const_mul (((2 * n).factorial : ℝ) / a ^ (2 * n))).mono'
    ((continuous_pow 2).comp_aestronglyMeasurable hmeas.norm)
    (Filter.Eventually.of_forall fun E => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs,
    abs_pow, ← pow_mul, mul_comm n 2]
  have h1 := pow_div_factorial_le_exp (2 * n) (mul_nonneg (le_of_lt ha) (abs_nonneg E))
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha (2 * n))]
  rw [mul_comm (|E| ^ (2 * n)), mul_comm (((2 * n).factorial : ℝ))]
  exact h1

private lemma memLp_pow_real {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) (n : ℕ) :
    MemLp (fun E : ℝ => E ^ n) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun E : ℝ => E ^ n) μ :=
    (continuous_pow n).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine (hexp.const_mul (((2 * n).factorial : ℝ) / a ^ (2 * n))).mono'
    ((continuous_pow 2).comp_aestronglyMeasurable hmeas.norm)
    (Filter.Eventually.of_forall fun E => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_pow, ← pow_mul, mul_comm n 2]
  have h1 := pow_div_factorial_le_exp (2 * n) (mul_nonneg (le_of_lt ha) (abs_nonneg E))
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha (2 * n))]
  rw [mul_comm (|E| ^ (2 * n)), mul_comm (((2 * n).factorial : ℝ))]
  exact h1

private lemma memLp_poly_complex {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) (p : Polynomial ℂ) :
    MemLp (fun E : ℝ => p.eval (E : ℂ)) 2 μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun E : ℝ => (p + q).eval (E : ℂ)) =
        (fun E : ℝ => p.eval (E : ℂ)) + (fun E : ℝ => q.eval (E : ℂ)) := by
      ext E
      simp [Polynomial.eval_add]
    rw [h]
    exact hp.add hq
  | monomial n c =>
    have h := (memLp_pow_complex ha hexp n).const_mul c
    simpa [Polynomial.eval_monomial, Complex.ofReal_pow] using h

private lemma memLp_poly_real {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) (p : Polynomial ℝ) :
    MemLp (fun E : ℝ => p.eval E) 2 μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun E : ℝ => (p + q).eval E) =
        (fun E : ℝ => p.eval E) + (fun E : ℝ => q.eval E) := by
      ext E
      simp [Polynomial.eval_add]
    rw [h]
    exact hp.add hq
  | monomial n c =>
    simpa [Polynomial.eval_monomial] using (memLp_pow_real ha hexp n).const_mul c

/-- Approximation in `L²(μ)` by polynomials with complex coefficients. -/
theorem exists_polynomial_approx {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a)
    (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) {f : ℝ → ℂ} (hf : MemLp f 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ∫ E : ℝ, ‖f E - p.eval (E : ℂ)‖ ^ 2 ∂μ < ε := by
  have hpow : ∀ n : ℕ, MemLp (fun E : ℝ => ((E ^ n : ℝ) : ℂ)) 2 μ :=
    memLp_pow_complex ha hexp
  have hpoly : ∀ p : Polynomial ℂ, MemLp (fun E : ℝ => p.eval (E : ℂ)) 2 μ :=
    memLp_poly_complex ha hexp
  let S : Submodule ℂ (Lp ℂ 2 μ) :=
    Submodule.span ℂ (Set.range fun n : ℕ => (hpow n).toLp (fun E : ℝ => ((E ^ n : ℝ) : ℂ)))
  have hS_poly : ∀ v ∈ S, ∃ p : Polynomial ℂ, v = (hpoly p).toLp (fun E : ℝ => p.eval (E : ℂ)) := by
    intro v hv
    refine Submodule.span_induction
      (p := fun v _ => ∃ p : Polynomial ℂ, v = (hpoly p).toLp (fun E : ℝ => p.eval (E : ℂ)))
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨n, rfl⟩
      refine ⟨Polynomial.X ^ n, ?_⟩
      apply Lp.ext
      filter_upwards [(hpow n).coeFn_toLp, (hpoly (Polynomial.X ^ n)).coeFn_toLp] with E h1 h2
      rw [h1, h2]
      simp
    · refine ⟨0, ?_⟩
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℂ 2 μ, (hpoly 0).coeFn_toLp] with E h1 h2
      rw [h1, h2]
      simp
    · rintro x y _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      refine ⟨p + q, ?_⟩
      apply Lp.ext
      filter_upwards [Lp.coeFn_add ((hpoly p).toLp (fun E : ℝ => p.eval (E : ℂ)))
          ((hpoly q).toLp (fun E : ℝ => q.eval (E : ℂ))),
        (hpoly p).coeFn_toLp, (hpoly q).coeFn_toLp,
        (hpoly (p + q)).coeFn_toLp] with E hadd h1 h2 h3
      rw [hadd, Pi.add_apply, h1, h2, h3]
      simp
    · rintro c x _ ⟨p, rfl⟩
      refine ⟨Polynomial.C c * p, ?_⟩
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul c ((hpoly p).toLp (fun E : ℝ => p.eval (E : ℂ))),
        (hpoly p).coeFn_toLp,
        (hpoly (Polynomial.C c * p)).coeFn_toLp] with E hsmul h1 h2
      rw [hsmul, Pi.smul_apply, h1, h2]
      simp
  have horth_bot : Submodule.orthogonal S = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    have hg_orth : ∀ n : ℕ, ∫ E : ℝ, ((E ^ n : ℝ) : ℂ) * g E ∂μ = 0 := by
      intro n
      have hmem : (hpow n).toLp (fun E : ℝ => ((E ^ n : ℝ) : ℂ)) ∈ S :=
        Submodule.subset_span ⟨n, rfl⟩
      have h0 : ⟪(hpow n).toLp (fun E : ℝ => ((E ^ n : ℝ) : ℂ)), g⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal S g).mp hg _ hmem
      rw [L2.inner_def] at h0
      have hcongr : (fun E : ℝ => ⟪((hpow n).toLp (fun E : ℝ => ((E ^ n : ℝ) : ℂ))) E, g E⟫_ℂ) =ᵐ[μ]
          (fun E : ℝ => ((E ^ n : ℝ) : ℂ) * g E) := by
        filter_upwards [(hpow n).coeFn_toLp] with E hE
        rw [hE, RCLike.inner_apply, Complex.conj_ofReal]
        ring
      rw [integral_congr_ae hcongr] at h0
      exact h0
    have hgz : (g : ℝ → ℂ) =ᵐ[μ] 0 := ae_eq_zero_of_moments ha hexp (Lp.memLp g) hg_orth
    apply Lp.ext
    exact hgz.trans (Lp.coeFn_zero ℂ 2 μ).symm
  have hdense : S.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr horth_bot
  have hmem_clos : hf.toLp f ∈ closure (S : Set (Lp ℂ 2 μ)) := by
    have : hf.toLp f ∈ S.topologicalClosure := by rw [hdense]; trivial
    exact this
  obtain ⟨v, hvS, hdist⟩ := Metric.mem_closure_iff.mp hmem_clos (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨p, rfl⟩ := hS_poly v hvS
  refine ⟨p, ?_⟩
  let d : Lp ℂ 2 μ := hf.toLp f - (hpoly p).toLp (fun E : ℝ => p.eval (E : ℂ))
  have hd_norm : ‖d‖ < Real.sqrt ε := by
    simpa [d, dist_eq_norm] using hdist
  have hd_sq_lt : ‖d‖ ^ 2 < ε := by
    calc ‖d‖ ^ 2 < (Real.sqrt ε) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg d, Real.sqrt_pos.mpr hε]) hd_norm
      _ = ε := Real.sq_sqrt (le_of_lt hε)
  have hd_norm_sq : ‖d‖ ^ 2 = ∫ E : ℝ, ‖d E‖ ^ 2 ∂μ := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    have hinner : (fun E : ℝ => ⟪d E, d E⟫_ℂ) = fun E : ℝ => ((‖d E‖ ^ 2 : ℝ) : ℂ) := by
      ext E
      apply Complex.ext
      · exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (d E)).symm
      · rw [RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_im]
        ring
    rw [hinner]
    have hcomm := Complex.ofRealCLM.integral_comp_comm ((Lp.memLp d).norm.integrable_sq)
    simpa [Complex.ofRealCLM_apply] using congrArg Complex.re hcomm
  have hd_ae : (fun E : ℝ => ‖f E - p.eval (E : ℂ)‖ ^ 2) =ᵐ[μ] fun E : ℝ => ‖d E‖ ^ 2 := by
    have hsub : (d : ℝ → ℂ) =ᵐ[μ]
        (hf.toLp f : ℝ → ℂ) - ((hpoly p).toLp (fun E : ℝ => p.eval (E : ℂ)) : ℝ → ℂ) :=
      Lp.coeFn_sub (hf.toLp f) ((hpoly p).toLp (fun E : ℝ => p.eval (E : ℂ)))
    filter_upwards [hsub, hf.coeFn_toLp, (hpoly p).coeFn_toLp] with E hsubE h1 h2
    rw [hsubE, Pi.sub_apply, h1, h2]
  rw [integral_congr_ae hd_ae, ← hd_norm_sq]
  exact hd_sq_lt

/-- Approximation in `L²(μ)` of real functions by polynomials with real coefficients. -/
theorem exists_real_polynomial_approx {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a)
    (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) {f : ℝ → ℝ} (hf : MemLp f 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∫ E : ℝ, (f E - p.eval E) ^ 2 ∂μ < ε := by
  let fc : ℝ → ℂ := fun E => (f E : ℂ)
  have hfc : MemLp fc 2 μ := by
    have hmeas : AEStronglyMeasurable fc μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr (by
      simpa [fc, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hf.integrable_sq)
  obtain ⟨q, hq⟩ := exists_polynomial_approx ha hexp hfc hε
  let p : Polynomial ℝ := ∑ k ∈ q.support, Polynomial.monomial k (q.coeff k).re
  refine ⟨p, ?_⟩
  have hp_eval : ∀ E : ℝ, p.eval E = (q.eval (E : ℂ)).re := by
    intro E
    dsimp [p]
    rw [Polynomial.eval_finset_sum, Polynomial.eval_eq_sum, Polynomial.sum_def,
      ← Complex.reCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_monomial, Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hint_real : Integrable (fun E : ℝ => (f E - p.eval E) ^ 2) μ :=
    (hf.sub (memLp_poly_real ha hexp p)).integrable_sq
  have hint_complex : Integrable (fun E : ℝ => ‖fc E - q.eval (E : ℂ)‖ ^ 2) μ :=
    (hfc.sub (memLp_poly_complex ha hexp q)).norm.integrable_sq
  have hle : ∫ E : ℝ, (f E - p.eval E) ^ 2 ∂μ ≤ ∫ E : ℝ, ‖fc E - q.eval (E : ℂ)‖ ^ 2 ∂μ := by
    refine integral_mono hint_real hint_complex fun E => ?_
    have hre : f E - p.eval E = (fc E - q.eval (E : ℂ)).re := by
      simp [fc, hp_eval E]
    rw [hre, complex_norm_sq_eq (fc E - q.eval (E : ℂ))]
    linarith [sq_nonneg (fc E - q.eval (E : ℂ)).im]
  exact lt_of_le_of_lt hle hq

private lemma sq_integral_le_measure_mul_integral_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {h : ℝ → ℝ} (hh : Integrable h μ) (hh2 : Integrable (fun E => (h E) ^ 2) μ) :
    (∫ E, h E ∂μ) ^ 2 ≤ (μ Set.univ).toReal * ∫ E, (h E) ^ 2 ∂μ := by
  let I : ℝ := ∫ E, h E ∂μ
  let J : ℝ := ∫ E, (h E) ^ 2 ∂μ
  let M : ℝ := (μ Set.univ).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hMpos
  · have hM0' : (μ Set.univ).toReal = 0 := hM0.symm
    rw [ENNReal.toReal_eq_zero_iff] at hM0'
    have hμ0 : μ Set.univ = 0 := hM0'.resolve_right (measure_ne_top μ Set.univ)
    have hμeq : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    simp [hμeq]
  · have hquad : ∀ t : ℝ, 0 ≤ J - 2 * t * I + t ^ 2 * M := by
      intro t
      have h0 : 0 ≤ ∫ E, (h E - t) ^ 2 ∂μ := integral_nonneg fun E => sq_nonneg _
      have hexpand : (fun E => (h E - t) ^ 2) =
          fun E => (h E) ^ 2 - (2 * t) * h E + t ^ 2 := by
        ext E; ring
      have hmul_int : Integrable (fun E => (2 * t) * h E) μ := hh.const_mul (2 * t)
      have hsub_int : Integrable (fun E => (h E) ^ 2 - (2 * t) * h E) μ :=
        (hh2.sub hmul_int).congr (Filter.Eventually.of_forall fun E => Pi.sub_apply _ _ E)
      rw [hexpand, integral_add hsub_int (integrable_const (t ^ 2)),
        integral_sub hh2 hmul_int, integral_const_mul, integral_const] at h0
      simp only [Measure.real_def, smul_eq_mul] at h0
      dsimp [I, J, M]
      linarith
    have hmin := hquad (I / M)
    have hcalc : J - 2 * (I / M) * I + (I / M) ^ 2 * M = J - I ^ 2 / M := by
      have hMne : M ≠ 0 := ne_of_gt hMpos
      field_simp
      ring
    rw [hcalc] at hmin
    have hle : I ^ 2 / M ≤ J := by linarith
    have := (div_le_iff₀ hMpos).mp hle
    dsimp [I, J, M] at this
    linarith

private lemma sq_le_one_add_eta {x y η : ℝ} (hη : 0 < η) :
    y ^ 2 ≤ (1 + η) * x ^ 2 + (1 + η⁻¹) * (y - x) ^ 2 := by
  have h0 : 0 ≤ (η * x - (y - x)) ^ 2 := sq_nonneg _
  have hηne : η ≠ 0 := ne_of_gt hη
  have h1 : η * ((1 + η) * x ^ 2 + (1 + η⁻¹) * (y - x) ^ 2 - y ^ 2) = (η * x - (y - x)) ^ 2 := by
    field_simp
    ring
  nlinarith

/-- **Inverse-moment bound.** If `(∫ p dμ)² ≤ K ∫ E p² dμ` for all real polynomials `p`, then `μ`
has no atom at `0` and `∫ E⁻¹ dμ ≤ K`. -/
theorem inverse_moment_le {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Set.Iio 0) = 0) {a : ℝ}
    (ha : 0 < a) (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ p : Polynomial ℝ, (∫ E, p.eval E ∂μ) ^ 2 ≤ K * ∫ E, E * (p.eval E) ^ 2 ∂μ) :
    μ {0} = 0 ∧ ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ ≤ ENNReal.ofReal K := by
  have hnonneg_ae : ∀ᵐ E ∂μ, 0 ≤ E := by
    rw [ae_iff]
    have hset : {E : ℝ | ¬ 0 ≤ E} = Set.Iio 0 := by
      ext E
      simp [not_le]
    rw [hset]
    exact hsupp
  let w : ℝ → ℝ := fun E => 1 + |E|
  have hw_cont : Continuous w := continuous_const.add continuous_abs
  have hw_nonneg : ∀ E, 0 ≤ w E := fun E => by dsimp [w]; linarith [abs_nonneg E]
  have hw_ge_one : ∀ E, 1 ≤ w E := fun E => by dsimp [w]; linarith [abs_nonneg E]
  have hw_exp_le : ∀ E : ℝ, w E * Real.exp ((a / 2) * |E|) ≤ (1 + 2 / a) * Real.exp (a * |E|) := by
    intro E
    have hlin : (a / 2) * |E| ≤ Real.exp ((a / 2) * |E|) := by
      have := Real.add_one_le_exp ((a / 2) * |E|)
      linarith
    have habs_le : |E| ≤ (2 / a) * Real.exp ((a / 2) * |E|) := by
      have hane : a ≠ 0 := ne_of_gt ha
      calc |E| = (2 / a) * ((a / 2) * |E|) := by field_simp <;> ring
        _ ≤ (2 / a) * Real.exp ((a / 2) * |E|) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
    have h1_le : (1 : ℝ) ≤ Real.exp ((a / 2) * |E|) :=
      Real.one_le_exp (mul_nonneg (le_of_lt (half_pos ha)) (abs_nonneg E))
    have hw_le : w E ≤ (1 + 2 / a) * Real.exp ((a / 2) * |E|) := by
      dsimp [w]; linarith
    calc w E * Real.exp ((a / 2) * |E|)
        ≤ ((1 + 2 / a) * Real.exp ((a / 2) * |E|)) * Real.exp ((a / 2) * |E|) :=
          mul_le_mul_of_nonneg_right hw_le (le_of_lt (Real.exp_pos _))
      _ = (1 + 2 / a) * (Real.exp ((a / 2) * |E|) * Real.exp ((a / 2) * |E|)) := by ring
      _ = (1 + 2 / a) * Real.exp (a * |E|) := by
          have hadd : (a / 2) * |E| + (a / 2) * |E| = a * |E| := by ring
          rw [← Real.exp_add, hadd]
  have hw_exp_int : Integrable (fun E => w E * Real.exp ((a / 2) * |E|)) μ := by
    refine (hexp.const_mul (1 + 2 / a)).mono'
      (hw_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun E => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nonneg E) (le_of_lt (Real.exp_pos _)))]
    exact hw_exp_le E
  have hw_int : Integrable w μ := by
    refine hw_exp_int.mono' hw_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun E => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg E)]
    calc w E = w E * 1 := (mul_one _).symm
      _ ≤ w E * Real.exp ((a / 2) * |E|) :=
          mul_le_mul_of_nonneg_left
            (Real.one_le_exp (mul_nonneg (le_of_lt (half_pos ha)) (abs_nonneg E))) (hw_nonneg E)
  let μ' : Measure ℝ := μ.withDensity (fun E => ENNReal.ofReal (w E))
  haveI : IsFiniteMeasure μ' := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hw_nonneg)).mp hw_int.hasFiniteIntegral⟩
  have hexp' : Integrable (fun E : ℝ => Real.exp ((a / 2) * |E|)) μ' := by
    have hcont : Continuous (fun E : ℝ => Real.exp ((a / 2) * |E|)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_abs)
    refine ⟨hcont.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun E => le_of_lt (Real.exp_pos _))).mpr ?_⟩
    have hlint : ∫⁻ E, ENNReal.ofReal (Real.exp ((a / 2) * |E|)) ∂μ' =
        ∫⁻ E, ENNReal.ofReal (w E * Real.exp ((a / 2) * |E|)) ∂μ := by
      dsimp only [μ']
      rw [lintegral_withDensity_eq_lintegral_mul μ hw_cont.measurable.ennreal_ofReal
        hcont.measurable.ennreal_ofReal]
      congr 1; ext E
      simp only [Pi.mul_apply, ENNReal.ofReal_mul (hw_nonneg E)]
    rw [hlint]
    exact (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun E => mul_nonneg (hw_nonneg E) (le_of_lt (Real.exp_pos _)))).mp
      hw_exp_int.hasFiniteIntegral
  -- Extend the inequality to all bounded measurable real functions
  have hbounded : ∀ (q : ℝ → ℝ), Measurable q → (∃ M : ℝ, 0 ≤ M ∧ ∀ E, |q E| ≤ M) →
      (∫ E, q E ∂μ) ^ 2 ≤ K * ∫ E, E * (q E) ^ 2 ∂μ := by
    intro q hq_meas ⟨M, hM, hq_bound⟩
    have hq_memLp' : MemLp q 2 μ' := by
      refine (memLp_two_iff_integrable_sq_norm hq_meas.aestronglyMeasurable).mpr ?_
      refine (integrable_const (M ^ 2)).mono'
        ((continuous_pow 2).comp_aestronglyMeasurable hq_meas.aestronglyMeasurable.norm)
        (Filter.Eventually.of_forall fun E => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hq_bound E) 2
    have hq_int : Integrable q μ := by
      refine (integrable_const M).mono' hq_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun E => ?_)
      simpa [Real.norm_eq_abs] using hq_bound E
    have hEq2_int : Integrable (fun E => E * (q E) ^ 2) μ := by
      refine (hw_int.const_mul (M ^ 2)).mono'
        (measurable_id.mul (hq_meas.pow_const 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun E => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc |E| * |q E| ^ 2 ≤ w E * M ^ 2 :=
            mul_le_mul (by dsimp [w]; linarith)
              (pow_le_pow_left₀ (abs_nonneg _) (hq_bound E) 2) (sq_nonneg _) (hw_nonneg E)
        _ = M ^ 2 * w E := mul_comm _ _
    let A : ℝ := ∫ E, q E ∂μ
    let B : ℝ := ∫ E, E * (q E) ^ 2 ∂μ
    let U : ℝ := (μ Set.univ).toReal
    have hB_nonneg : 0 ≤ B := by
      dsimp [B]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hnonneg_ae] with E hE
      exact mul_nonneg hE (sq_nonneg _)
    have hU_nonneg : 0 ≤ U := ENNReal.toReal_nonneg
    have h_eta : ∀ η : ℝ, 0 < η → A ^ 2 ≤ (1 + η) ^ 2 * (K * B) := by
      intro η hη
      apply le_of_forall_pos_le_add
      intro ε hε
      let Cη : ℝ := (1 + η) * K * (1 + η⁻¹) + (1 + η⁻¹) * U
      have hCη_nonneg : 0 ≤ Cη := by dsimp [Cη]; positivity
      let δ : ℝ := ε / (Cη + 1)
      have hδ : 0 < δ := by dsimp [δ]; positivity
      obtain ⟨p, hp_lt⟩ := exists_real_polynomial_approx (half_pos ha) hexp' hq_memLp' hδ
      have hdiff_memLp' : MemLp (fun E => q E - p.eval E) 2 μ' :=
        hq_memLp'.sub (memLp_poly_real (half_pos ha) hexp' p)
      have hdiff_sq_int' : Integrable (fun E => (q E - p.eval E) ^ 2) μ' :=
        hdiff_memLp'.integrable_sq
      have hdiff_meas : Measurable (fun E => (q E - p.eval E) ^ 2) :=
        (hq_meas.sub p.continuous.measurable).pow_const 2
      have hw_diff_int : Integrable (fun E => w E * (q E - p.eval E) ^ 2) μ := by
        refine ⟨(hw_cont.measurable.mul hdiff_meas).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun E =>
            mul_nonneg (hw_nonneg E) (sq_nonneg _))).mpr ?_⟩
        have hlint : ∫⁻ E, ENNReal.ofReal (w E * (q E - p.eval E) ^ 2) ∂μ =
            ∫⁻ E, ENNReal.ofReal ((q E - p.eval E) ^ 2) ∂μ' := by
          dsimp only [μ']
          rw [lintegral_withDensity_eq_lintegral_mul μ hw_cont.measurable.ennreal_ofReal
            hdiff_meas.ennreal_ofReal]
          congr 1; ext E
          simp only [Pi.mul_apply, ENNReal.ofReal_mul (hw_nonneg E)]
        rw [hlint]
        exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp
          hdiff_sq_int'.hasFiniteIntegral
      have hw_diff_lt : ∫ E, w E * (q E - p.eval E) ^ 2 ∂μ < δ := by
        have heq : ∫ E, (q E - p.eval E) ^ 2 ∂μ' = ∫ E, w E * (q E - p.eval E) ^ 2 ∂μ := by
          dsimp only [μ']
          rw [integral_withDensity_eq_integral_toReal_smul hw_cont.measurable.ennreal_ofReal
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
          congr 1; ext E
          rw [ENNReal.toReal_ofReal (hw_nonneg E), smul_eq_mul]
        rw [← heq]
        exact hp_lt
      have hdiff_sq_int : Integrable (fun E => (q E - p.eval E) ^ 2) μ := by
        refine hw_diff_int.mono' hdiff_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun E => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        calc (q E - p.eval E) ^ 2 = 1 * (q E - p.eval E) ^ 2 := (one_mul _).symm
          _ ≤ w E * (q E - p.eval E) ^ 2 := mul_le_mul_of_nonneg_right (hw_ge_one E) (sq_nonneg _)
      have hp_int : Integrable (fun E => p.eval E) μ :=
        (memLp_poly_real ha hexp p).integrable one_le_two
      have hdiff_sq_le : ∫ E, (q E - p.eval E) ^ 2 ∂μ ≤ δ := by
        calc ∫ E, (q E - p.eval E) ^ 2 ∂μ
            ≤ ∫ E, w E * (q E - p.eval E) ^ 2 ∂μ :=
              integral_mono hdiff_sq_int hw_diff_int fun E => by
                calc (q E - p.eval E) ^ 2 = 1 * (q E - p.eval E) ^ 2 := (one_mul _).symm
                  _ ≤ w E * (q E - p.eval E) ^ 2 :=
                      mul_le_mul_of_nonneg_right (hw_ge_one E) (sq_nonneg _)
          _ ≤ δ := le_of_lt hw_diff_lt
      have hAP_sq : (A - ∫ E, p.eval E ∂μ) ^ 2 ≤ U * δ := by
        have hsub : A - ∫ E, p.eval E ∂μ = ∫ E, (q E - p.eval E) ∂μ :=
          (integral_sub hq_int hp_int).symm
        rw [hsub]
        calc (∫ E, (q E - p.eval E) ∂μ) ^ 2
            ≤ U * ∫ E, (q E - p.eval E) ^ 2 ∂μ :=
              sq_integral_le_measure_mul_integral_sq (hq_int.sub hp_int) hdiff_sq_int
          _ ≤ U * δ := mul_le_mul_of_nonneg_left hdiff_sq_le hU_nonneg
      have hE_diff_int : Integrable (fun E => E * (q E - p.eval E) ^ 2) μ := by
        refine hw_diff_int.mono'
          (measurable_id.mul hdiff_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun E => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
        exact mul_le_mul_of_nonneg_right (by dsimp [w]; linarith) (sq_nonneg _)
      have hE_diff_le : ∫ E, E * (q E - p.eval E) ^ 2 ∂μ ≤ δ := by
        calc ∫ E, E * (q E - p.eval E) ^ 2 ∂μ
            ≤ ∫ E, w E * (q E - p.eval E) ^ 2 ∂μ :=
              integral_mono hE_diff_int hw_diff_int fun E =>
                mul_le_mul_of_nonneg_right (by dsimp [w]; linarith [le_abs_self E]) (sq_nonneg _)
          _ ≤ δ := le_of_lt hw_diff_lt
      have hEp2_int : Integrable (fun E => E * (p.eval E) ^ 2) μ := by
        have hp_sq_int' : Integrable (fun E => (p.eval E) ^ 2) μ' :=
          (memLp_poly_real (half_pos ha) hexp' p).integrable_sq
        have hp_sq_meas : Measurable (fun E => (p.eval E) ^ 2) :=
          p.continuous.measurable.pow_const 2
        have hw_p2_int : Integrable (fun E => w E * (p.eval E) ^ 2) μ := by
          refine ⟨(hw_cont.measurable.mul hp_sq_meas).aestronglyMeasurable,
            (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun E =>
              mul_nonneg (hw_nonneg E) (sq_nonneg _))).mpr ?_⟩
          have hlint : ∫⁻ E, ENNReal.ofReal (w E * (p.eval E) ^ 2) ∂μ =
              ∫⁻ E, ENNReal.ofReal ((p.eval E) ^ 2) ∂μ' := by
            dsimp only [μ']
            rw [lintegral_withDensity_eq_lintegral_mul μ hw_cont.measurable.ennreal_ofReal
              hp_sq_meas.ennreal_ofReal]
            congr 1; ext E
            simp only [Pi.mul_apply, ENNReal.ofReal_mul (hw_nonneg E)]
          rw [hlint]
          exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp
            hp_sq_int'.hasFiniteIntegral
        refine hw_p2_int.mono' (measurable_id.mul hp_sq_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun E => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
        exact mul_le_mul_of_nonneg_right (by dsimp [w]; linarith) (sq_nonneg _)
      have hEp2_le : ∫ E, E * (p.eval E) ^ 2 ∂μ ≤ (1 + η) * B + (1 + η⁻¹) * δ := by
        have hae_le : (fun E => E * (p.eval E) ^ 2) ≤ᵐ[μ]
            fun E => (1 + η) * (E * (q E) ^ 2) + (1 + η⁻¹) * (E * (q E - p.eval E) ^ 2) := by
          filter_upwards [hnonneg_ae] with E hE
          have hsq := sq_le_one_add_eta (x := q E) (y := p.eval E) hη
          have hsub_sq : (p.eval E - q E) ^ 2 = (q E - p.eval E) ^ 2 := by ring
          rw [hsub_sq] at hsq
          calc E * (p.eval E) ^ 2
              ≤ E * ((1 + η) * (q E) ^ 2 + (1 + η⁻¹) * (q E - p.eval E) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq hE
            _ = (1 + η) * (E * (q E) ^ 2) + (1 + η⁻¹) * (E * (q E - p.eval E) ^ 2) := by ring
        calc ∫ E, E * (p.eval E) ^ 2 ∂μ
            ≤ ∫ E, ((1 + η) * (E * (q E) ^ 2) + (1 + η⁻¹) * (E * (q E - p.eval E) ^ 2)) ∂μ :=
              integral_mono_ae hEp2_int ((hEq2_int.const_mul _).add (hE_diff_int.const_mul _)) hae_le
          _ = (1 + η) * B + (1 + η⁻¹) * ∫ E, E * (q E - p.eval E) ^ 2 ∂μ := by
              rw [integral_add (hEq2_int.const_mul _) (hE_diff_int.const_mul _),
                integral_const_mul, integral_const_mul]
          _ ≤ (1 + η) * B + (1 + η⁻¹) * δ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hE_diff_le (show 0 ≤ 1 + η⁻¹ by positivity))
      have hP_sq : (∫ E, p.eval E ∂μ) ^ 2 ≤ K * ((1 + η) * B + (1 + η⁻¹) * δ) :=
        le_trans (h p) (mul_le_mul_of_nonneg_left hEp2_le hK)
      have hA_sq : A ^ 2 ≤ (1 + η) * (∫ E, p.eval E ∂μ) ^ 2 + (1 + η⁻¹) * (A - ∫ E, p.eval E ∂μ) ^ 2 :=
        sq_le_one_add_eta (x := ∫ E, p.eval E ∂μ) (y := A) hη
      have hCδ : Cη * δ ≤ ε := by
        dsimp [δ]
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        calc Cη * ε ≤ Cη * ε + ε := by linarith
          _ = ε * (Cη + 1) := by ring
      calc A ^ 2
          ≤ (1 + η) * (K * ((1 + η) * B + (1 + η⁻¹) * δ)) + (1 + η⁻¹) * (U * δ) :=
            le_trans hA_sq (add_le_add
              (mul_le_mul_of_nonneg_left hP_sq (by positivity))
              (mul_le_mul_of_nonneg_left hAP_sq (by positivity)))
        _ = (1 + η) ^ 2 * (K * B) + Cη * δ := by dsimp [Cη]; ring
        _ ≤ (1 + η) ^ 2 * (K * B) + ε := add_le_add le_rfl hCδ
    apply le_of_forall_pos_le_add
    intro ε hε
    have hKB : 0 ≤ K * B := mul_nonneg hK hB_nonneg
    let η : ℝ := min 1 (ε / (3 * (K * B + 1)))
    have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hη_le2 : η ≤ ε / (3 * (K * B + 1)) := min_le_right _ _
    have h3η : (2 * η + η ^ 2) * (K * B) ≤ ε := by
      have h1 : 2 * η + η ^ 2 ≤ 3 * η := by nlinarith
      have h2 : η * (3 * (K * B + 1)) ≤ ε :=
        (le_div_iff₀ (by linarith : (0 : ℝ) < 3 * (K * B + 1))).mp hη_le2
      have h3 : (3 * η) * (K * B) ≤ η * (3 * (K * B + 1)) := by
        have hdiff : η * (3 * (K * B + 1)) - (3 * η) * (K * B) = 3 * η := by ring
        linarith
      calc (2 * η + η ^ 2) * (K * B)
          ≤ (3 * η) * (K * B) := mul_le_mul_of_nonneg_right h1 hKB
        _ ≤ η * (3 * (K * B + 1)) := h3
        _ ≤ ε := h2
    calc A ^ 2 ≤ (1 + η) ^ 2 * (K * B) := h_eta η hη_pos
      _ = K * B + (2 * η + η ^ 2) * (K * B) := by ring
      _ ≤ K * B + ε := add_le_add le_rfl h3η
  -- Part 1: μ {0} = 0
  have hzero : μ {0} = 0 := by
    let q0 : ℝ → ℝ := Set.indicator {0} (fun _ => (1 : ℝ))
    have hq0_meas : Measurable q0 := measurable_const.indicator (MeasurableSet.singleton 0)
    have hq0_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ E, |q0 E| ≤ M := ⟨1, zero_le_one, fun E => by
      by_cases hE : E = 0 <;> simp [q0, hE]⟩
    have hineq := hbounded q0 hq0_meas hq0_bound
    have hEq0 : (fun E : ℝ => E * (q0 E) ^ 2) = fun _ => 0 := by
      ext E
      by_cases hE : E = 0 <;> simp [q0, hE]
    rw [hEq0, integral_zero, mul_zero] at hineq
    have hint_q0 : ∫ E, q0 E ∂μ = (μ {0}).toReal := by
      dsimp [q0]
      rw [integral_indicator (MeasurableSet.singleton 0), setIntegral_const]
      simp only [Measure.real_def, smul_eq_mul, mul_one]
    rw [hint_q0] at hineq
    have htoReal : (μ {0}).toReal = 0 := by nlinarith [sq_nonneg (μ {0}).toReal]
    rw [ENNReal.toReal_eq_zero_iff] at htoReal
    exact htoReal.resolve_right (measure_ne_top μ {0})
  -- Part 2: ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ ≤ ENNReal.ofReal K
  refine ⟨hzero, ?_⟩
  have hpos_ae : ∀ᵐ E ∂μ, 0 < E := by
    rw [ae_iff]
    have hset : {E : ℝ | ¬ (0 < E)} = Set.Iio 0 ∪ {0} := by
      ext E; simp [not_lt, le_iff_lt_or_eq]
    rw [hset]
    exact le_antisymm (le_trans (measure_union_le _ _) (by rw [hsupp, hzero]; simp)) zero_le
  let q : ℕ → ℝ → ℝ := fun n E => if 0 < E then min (n : ℝ) E⁻¹ else 0
  have hq_meas : ∀ n, Measurable (q n) := fun n =>
    Measurable.ite measurableSet_Ioi (measurable_const.min measurable_inv) measurable_const
  have hq_nonneg : ∀ n E, 0 ≤ q n E := fun n E => by
    dsimp [q]
    split_ifs with hE
    · exact le_min (Nat.cast_nonneg n) (inv_nonneg.mpr (le_of_lt hE))
    · exact le_refl 0
  have hq_int : ∀ n, Integrable (q n) μ := fun n => by
    refine (integrable_const (n : ℝ)).mono' (hq_meas n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun E => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hq_nonneg n E)]
    dsimp [q]
    split_ifs
    · exact min_le_left _ _
    · exact Nat.cast_nonneg n
  have hq_int_le : ∀ n, ∫ E, q n E ∂μ ≤ K := by
    intro n
    have hq_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ E, |q n E| ≤ M := ⟨(n : ℝ), Nat.cast_nonneg n, fun E => by
      rw [abs_of_nonneg (hq_nonneg n E)]
      dsimp [q]
      split_ifs
      · exact min_le_left _ _
      · exact Nat.cast_nonneg n⟩
    have hineq := hbounded (q n) (hq_meas n) hq_bound
    have hEq_le : ∀ E : ℝ, E * (q n E) ^ 2 ≤ q n E := by
      intro E
      dsimp [q]
      split_ifs with hE
      · have hle : min (n : ℝ) E⁻¹ ≤ E⁻¹ := min_le_right _ _
        have h0 : 0 ≤ min (n : ℝ) E⁻¹ := le_min (Nat.cast_nonneg n) (inv_nonneg.mpr (le_of_lt hE))
        have h1 : E * min (n : ℝ) E⁻¹ ≤ 1 := by
          calc E * min (n : ℝ) E⁻¹ ≤ E * E⁻¹ := mul_le_mul_of_nonneg_left hle (le_of_lt hE)
            _ = 1 := mul_inv_cancel₀ (ne_of_gt hE)
        calc E * (min (n : ℝ) E⁻¹) ^ 2 = (E * min (n : ℝ) E⁻¹) * min (n : ℝ) E⁻¹ := by ring
          _ ≤ 1 * min (n : ℝ) E⁻¹ := mul_le_mul_of_nonneg_right h1 h0
          _ = min (n : ℝ) E⁻¹ := one_mul _
      · simp
    have hEq_int : Integrable (fun E => E * (q n E) ^ 2) μ := by
      refine (hq_int n).mono' (measurable_id.mul ((hq_meas n).pow_const 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun E => ?_)
      have h0 : 0 ≤ E * (q n E) ^ 2 := by
        dsimp [q]
        split_ifs with hE
        · exact mul_nonneg (le_of_lt hE) (sq_nonneg _)
        · simp
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hEq_le E
    have hI_sq : (∫ E, q n E ∂μ) ^ 2 ≤ K * ∫ E, q n E ∂μ :=
      le_trans hineq (mul_le_mul_of_nonneg_left (integral_mono hEq_int (hq_int n) hEq_le) hK)
    by_contra hlt
    push_neg at hlt
    have hIpos : 0 < ∫ E, q n E ∂μ := lt_of_le_of_lt hK hlt
    nlinarith
  have hq_mono : Monotone (fun n E => ENNReal.ofReal (q n E)) := by
    intro n₁ n₂ hn E
    apply ENNReal.ofReal_le_ofReal
    dsimp [q]
    split_ifs
    · exact min_le_min_right _ (Nat.cast_le.mpr hn)
    · exact le_refl 0
  have hae_sup : (fun E => (ENNReal.ofReal E)⁻¹) =ᵐ[μ] fun E => ⨆ n : ℕ, ENNReal.ofReal (q n E) := by
    filter_upwards [hpos_ae] with E hE
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_ge E⁻¹
      have hqn : q n E = E⁻¹ := by
        dsimp [q]
        rw [if_pos hE, min_eq_right hn]
      rw [← ENNReal.ofReal_inv_of_pos hE, ← hqn]
      exact le_iSup (fun m : ℕ => ENNReal.ofReal (q m E)) n
    · refine iSup_le fun n => ?_
      rw [← ENNReal.ofReal_inv_of_pos hE]
      apply ENNReal.ofReal_le_ofReal
      dsimp [q]
      rw [if_pos hE]
      exact min_le_right _ _
  rw [lintegral_congr_ae hae_sup, lintegral_iSup (fun n => (hq_meas n).ennreal_ofReal) hq_mono]
  refine iSup_le fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hq_int n) (Filter.Eventually.of_forall (hq_nonneg n))]
  exact ENNReal.ofReal_le_ofReal (hq_int_le n)

end HoneycombXXZ
