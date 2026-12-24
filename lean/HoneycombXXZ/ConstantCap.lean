-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Caps

/-!
# The integral `I_BZ` is below `31/20`
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace HoneycombXXZ

theorem normSq_blochF (k : ℝ × ℝ) :
    ‖blochF k‖ ^ 2 = 3 + 2 * Real.cos k.1 + 2 * Real.cos k.2 + 2 * Real.cos (k.1 - k.2) := by
  have hre : (blochF k).re = 1 + Real.cos k.1 + Real.cos k.2 := by
    simp [blochF, phase, Complex.exp_re]
  have him : (blochF k).im = -Real.sin k.1 - Real.sin k.2 := by
    simp [blochF, phase, Complex.exp_im]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  calc
    (1 + Real.cos k.1 + Real.cos k.2) * (1 + Real.cos k.1 + Real.cos k.2) +
        (-Real.sin k.1 - Real.sin k.2) * (-Real.sin k.1 - Real.sin k.2)
      = 1 + (Real.sin k.1 ^ 2 + Real.cos k.1 ^ 2) + (Real.sin k.2 ^ 2 + Real.cos k.2 ^ 2) +
          2 * Real.cos k.1 + 2 * Real.cos k.2 +
          2 * (Real.cos k.1 * Real.cos k.2 + Real.sin k.1 * Real.sin k.2) := by ring
    _ = 3 + 2 * Real.cos k.1 + 2 * Real.cos k.2 + 2 * Real.cos (k.1 - k.2) := by
        rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, ← Real.cos_sub]
        ring

private lemma one_sub_bandY_sq (k : ℝ × ℝ) :
    1 - bandY true k ^ 2 =
      (4 / 9 : ℝ) * (Real.sin (k.1 / 2) ^ 2 + Real.sin (k.2 / 2) ^ 2 +
        Real.sin ((k.1 - k.2) / 2) ^ 2) := by
  have hcos : ∀ x : ℝ, Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := fun x => by
    have h1 := Real.cos_two_mul (x / 2)
    have h2 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    linarith
  have hY : bandY true k ^ 2 = ‖blochF k‖ ^ 2 / 9 := by
    simp only [bandY, bandSign, ite_true, one_mul]
    ring
  rw [hY, normSq_blochF, hcos k.1, hcos k.2, hcos (k.1 - k.2)]
  ring

private def capIntegrand (k : ℝ × ℝ) : ℝ :=
  (Real.sqrt (1 - bandY true k ^ 2))⁻¹

private lemma capIntegrand_nonneg (k : ℝ × ℝ) : 0 ≤ capIntegrand k :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

private lemma continuous_phase (R : Cell) : Continuous (fun k : ℝ × ℝ => phase k R) :=
  Complex.continuous_exp.comp
    (continuous_const.mul
      (Complex.continuous_ofReal.comp
        ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))))

private lemma measurable_capIntegrand : Measurable capIntegrand := by
  have hF : Continuous blochF :=
    (continuous_const.add (continuous_phase (1, 0))).add (continuous_phase (0, 1))
  have hY : Continuous (fun k => bandY true k) :=
    (continuous_const.mul hF.norm).div_const 3
  have hS : Continuous (fun k => Real.sqrt (1 - bandY true k ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hY.pow 2))
  exact hS.measurable.inv

private def capG (M a b c : ℝ) : ℝ :=
  min M ((Real.sqrt ((4 / 9 : ℝ) *
    (Real.sin (Real.pi * a) ^ 2 + Real.sin (Real.pi * b) ^ 2 +
      Real.sin (Real.pi * c) ^ 2)))⁻¹)

private lemma capG_nonneg {M : ℝ} (hM : 0 ≤ M) (a b c : ℝ) : 0 ≤ capG M a b c :=
  le_min hM (inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma capG_le (M a b c : ℝ) : capG M a b c ≤ M :=
  min_le_left _ _

private lemma capG_swap_ab (M a b c : ℝ) : capG M a b c = capG M b a c := by
  unfold capG
  congr 4
  ring

private lemma capG_swap_bc (M a b c : ℝ) : capG M a b c = capG M a c b := by
  unfold capG
  congr 4
  ring

private lemma capG_one_sub_c (M a b c : ℝ) : capG M a b (1 - c) = capG M a b c := by
  unfold capG
  have h : Real.sin (Real.pi * (1 - c)) = Real.sin (Real.pi * c) := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  rw [h]

private lemma capG_neg_c (M a b c : ℝ) : capG M a b (-c) = capG M a b c := by
  unfold capG
  have h : Real.sin (Real.pi * (-c)) ^ 2 = Real.sin (Real.pi * c) ^ 2 := by
    rw [mul_neg, Real.sin_neg, neg_sq]
  rw [h]

private lemma measurable_capG_comp {α : Type*} [MeasurableSpace α] (M : ℝ)
    {a b c : α → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun x => capG M (a x) (b x) (c x)) := by
  unfold capG
  have h1 : Measurable (fun x => Real.sin (Real.pi * a x) ^ 2) :=
    (Real.continuous_sin.measurable.comp (measurable_const.mul ha)).pow_const 2
  have h2 : Measurable (fun x => Real.sin (Real.pi * b x) ^ 2) :=
    (Real.continuous_sin.measurable.comp (measurable_const.mul hb)).pow_const 2
  have h3 : Measurable (fun x => Real.sin (Real.pi * c x) ^ 2) :=
    (Real.continuous_sin.measurable.comp (measurable_const.mul hc)).pow_const 2
  exact measurable_const.min
    (Real.continuous_sqrt.measurable.comp (measurable_const.mul ((h1.add h2).add h3))).inv

private lemma nonneg_of_hasDerivAt_nonneg (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact h0
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => hf x)
    have h1 : 0 ≤ f' c := hf' c hc.1.le
    rw [hslope] at h1
    have h2 : 0 ≤ f t - f 0 := by
      have := mul_nonneg h1 (sub_nonneg.mpr hlt.le)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at this
    linarith

private lemma cos_le_poly8_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  have d2 : ∀ y : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2) y y := fun y => by
    convert (hasDerivAt_pow 2 y).div_const 2 using 1
    norm_num <;> ring
  have d3 : ∀ y : ℝ, HasDerivAt (fun x : ℝ => x ^ 3 / 6) (y ^ 2 / 2) y := fun y => by
    convert (hasDerivAt_pow 3 y).div_const 6 using 1
    norm_num <;> ring
  have d4 : ∀ y : ℝ, HasDerivAt (fun x : ℝ => x ^ 4 / 24) (y ^ 3 / 6) y := fun y => by
    convert (hasDerivAt_pow 4 y).div_const 24 using 1
    norm_num <;> ring
  have d5 : ∀ y : ℝ, HasDerivAt (fun x : ℝ => x ^ 5 / 120) (y ^ 4 / 24) y := fun y => by
    convert (hasDerivAt_pow 5 y).div_const 120 using 1
    norm_num <;> ring
  have d6 : ∀ y : ℝ, HasDerivAt (fun x : ℝ => x ^ 6 / 720) (y ^ 5 / 120) y := fun y => by
    convert (hasDerivAt_pow 6 y).div_const 720 using 1
    norm_num <;> ring
  have d7 : ∀ y : ℝ, HasDerivAt (fun x : ℝ => x ^ 7 / 5040) (y ^ 6 / 720) y := fun y => by
    convert (hasDerivAt_pow 7 y).div_const 5040 using 1
    norm_num <;> ring
  have d8 : ∀ y : ℝ, HasDerivAt (fun x : ℝ => x ^ 8 / 40320) (y ^ 7 / 5040) y := fun y => by
    convert (hasDerivAt_pow 8 y).div_const 40320 using 1
    norm_num <;> ring
  have h1 : ∀ x, 0 ≤ x → 0 ≤ x - Real.sin x := fun x hx =>
    nonneg_of_hasDerivAt_nonneg (fun y => y - Real.sin y) (fun y => 1 - Real.cos y)
      (fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
      (by norm_num [Real.sin_zero]) (fun y _ => sub_nonneg.mpr (Real.cos_le_one y)) hx
  have h2 : ∀ x, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := fun x hx =>
    nonneg_of_hasDerivAt_nonneg
      (fun y => Real.cos y - (1 - y ^ 2 / 2)) (fun y => y - Real.sin y)
      (fun y => by
        convert (Real.hasDerivAt_cos y).sub ((hasDerivAt_const y (1 : ℝ)).sub (d2 y)) using 1
        ring)
      (by norm_num [Real.cos_zero]) h1 hx
  have h3 : ∀ x, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6) := fun x hx =>
    nonneg_of_hasDerivAt_nonneg
      (fun y => Real.sin y - (y - y ^ 3 / 6)) (fun y => Real.cos y - (1 - y ^ 2 / 2))
      (fun y => (Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).sub (d3 y)))
      (by norm_num [Real.sin_zero]) h2 hx
  have h4 : ∀ x, 0 ≤ x → 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := fun x hx =>
    nonneg_of_hasDerivAt_nonneg
      (fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) (fun y => Real.sin y - (y - y ^ 3 / 6))
      (fun y => by
        convert (((hasDerivAt_const y (1 : ℝ)).sub (d2 y)).add (d4 y)).sub
          (Real.hasDerivAt_cos y) using 1
        ring)
      (by norm_num [Real.cos_zero]) h3 hx
  have h5 : ∀ x, 0 ≤ x → 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := fun x hx =>
    nonneg_of_hasDerivAt_nonneg
      (fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y)
      (fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
      (fun y => (((hasDerivAt_id y).sub (d3 y)).add (d5 y)).sub (Real.hasDerivAt_sin y))
      (by norm_num [Real.sin_zero]) h4 hx
  have h6 : ∀ x, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    fun x hx =>
      nonneg_of_hasDerivAt_nonneg
        (fun y => Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
        (fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y)
        (fun y => by
          convert (Real.hasDerivAt_cos y).sub
            ((((hasDerivAt_const y (1 : ℝ)).sub (d2 y)).add (d4 y)).sub (d6 y)) using 1
          ring)
        (by norm_num [Real.cos_zero]) h5 hx
  have h7 : ∀ x, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) :=
    fun x hx =>
      nonneg_of_hasDerivAt_nonneg
        (fun y => Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
        (fun y => Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
        (fun y => (Real.hasDerivAt_sin y).sub
          ((((hasDerivAt_id y).sub (d3 y)).add (d5 y)).sub (d7 y)))
        (by norm_num [Real.sin_zero]) h6 hx
  have h8 : 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t :=
    nonneg_of_hasDerivAt_nonneg
      (fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) - Real.cos y)
      (fun y => Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
      (fun y => by
        convert (((((hasDerivAt_const y (1 : ℝ)).sub (d2 y)).add (d4 y)).sub (d6 y)).add
          (d8 y)).sub (Real.hasDerivAt_cos y) using 1
        ring)
      (by norm_num [Real.cos_zero]) h7 ht
  linarith

private lemma sin_sq_ge (x : ℝ) :
    x ^ 2 - x ^ 4 / 3 + 2 * x ^ 6 / 45 - x ^ 8 / 315 ≤ Real.sin x ^ 2 := by
  have hcos_ge : Real.cos (2 * x) ≤
      1 - (2 * x) ^ 2 / 2 + (2 * x) ^ 4 / 24 - (2 * x) ^ 6 / 720 + (2 * x) ^ 8 / 40320 := by
    rcases le_total 0 (2 * x) with h | h
    · exact cos_le_poly8_nonneg h
    · have := cos_le_poly8_nonneg (neg_nonneg.mpr h)
      rw [Real.cos_neg] at this
      linarith [show (-(2 * x)) ^ 2 = (2 * x) ^ 2 by ring,
                show (-(2 * x)) ^ 4 = (2 * x) ^ 4 by ring,
                show (-(2 * x)) ^ 6 = (2 * x) ^ 6 by ring,
                show (-(2 * x)) ^ 8 = (2 * x) ^ 8 by ring]
  have h2 := Real.cos_two_mul x
  have hsc := Real.sin_sq_add_cos_sq x
  linarith

private def polyP (u v : ℝ) : ℝ :=
  34 / 25 + u / 2 + 3 / 10 * u ^ 2 - 9 / 50 * v + 9 / 50 * u * v

private def polyL (u v : ℝ) : ℝ :=
  2193 / 1000 + 731 / 1000 * v
  - 451 / 250 * u - 1203 / 1000 * u * v - 201 / 1000 * u * v ^ 2
  + 593 / 1000 * u ^ 2 + 247 / 250 * u ^ 2 * v + 109 / 1000 * u ^ 2 * v ^ 2
  - 21 / 200 * u ^ 3 - 163 / 500 * u ^ 3 * v - 97 / 1000 * u ^ 3 * v ^ 2

private lemma four_le_polyP_sq_mul_polyL {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    4 ≤ polyP u v ^ 2 * polyL u v := by
  have h : 2500000 * (polyP u v ^ 2 * polyL u v - 4) =
      140432 * (1 - u) ^ 7 * (1 - v) ^ 4
    + 1257640 * (1 - u) ^ 7 * v * (1 - v) ^ 3
    + 2213217 * (1 - u) ^ 7 * v ^ 2 * (1 - v) ^ 2
    + 1274453 * (1 - u) ^ 7 * v ^ 3 * (1 - v)
    + 178444 * (1 - u) ^ 7 * v ^ 4
    + 97528 * u * (1 - u) ^ 6 * (1 - v) ^ 4
    + 6089702 * u * (1 - u) ^ 6 * v * (1 - v) ^ 3
    + 13271613 * u * (1 - u) ^ 6 * v ^ 2 * (1 - v) ^ 2
    + 9108868 * u * (1 - u) ^ 6 * v ^ 3 * (1 - v)
    + 1813148 * u * (1 - u) ^ 6 * v ^ 4
    + 88873 * u ^ 2 * (1 - u) ^ 5 * (1 - v) ^ 4
    + 20637919 * u ^ 2 * (1 - u) ^ 5 * v * (1 - v) ^ 3
    + 48295576 * u ^ 2 * (1 - u) ^ 5 * v ^ 2 * (1 - v) ^ 2
    + 36502407 * u ^ 2 * (1 - u) ^ 5 * v ^ 3 * (1 - v)
    + 8699582 * u ^ 2 * (1 - u) ^ 5 * v ^ 4
    + 2264335 * u ^ 3 * (1 - u) ^ 4 * (1 - v) ^ 4
    + 49381468 * u ^ 3 * (1 - u) ^ 4 * v * (1 - v) ^ 3
    + 110499947 * u ^ 3 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2
    + 84546284 * u ^ 3 * (1 - u) ^ 4 * v ^ 3 * (1 - v)
    + 21084414 * u ^ 3 * (1 - u) ^ 4 * v ^ 4
    + 5567820 * u ^ 4 * (1 - u) ^ 3 * (1 - v) ^ 4
    + 70703637 * u ^ 4 * (1 - u) ^ 3 * v * (1 - v) ^ 3
    + 149647702 * u ^ 4 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2
    + 112137836 * u ^ 4 * (1 - u) ^ 3 * v ^ 3 * (1 - v)
    + 27571600 * u ^ 4 * (1 - u) ^ 3 * v ^ 4
    + 5251357 * u ^ 5 * (1 - u) ^ 2 * (1 - v) ^ 4
    + 56045048 * u ^ 5 * (1 - u) ^ 2 * v * (1 - v) ^ 3
    + 114062526 * u ^ 5 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2
    + 82495456 * u ^ 5 * (1 - u) ^ 2 * v ^ 3 * (1 - v)
    + 19211312 * u ^ 5 * (1 - u) ^ 2 * v ^ 4
    + 2069048 * u ^ 6 * (1 - u) * (1 - v) ^ 4
    + 22218344 * u ^ 6 * (1 - u) * v * (1 - v) ^ 3
    + 43881168 * u ^ 6 * (1 - u) * v ^ 2 * (1 - v) ^ 2
    + 29750912 * u ^ 6 * (1 - u) * v ^ 3 * (1 - v)
    + 6019040 * u ^ 6 * (1 - u) * v ^ 4
    + 229328 * u ^ 7 * (1 - v) ^ 4
    + 3133472 * u ^ 7 * v * (1 - v) ^ 3
    + 5819952 * u ^ 7 * v ^ 2 * (1 - v) ^ 2
    + 3156800 * u ^ 7 * v ^ 3 * (1 - v)
    + 240992 * u ^ 7 * v ^ 4 := by
    unfold polyP polyL
    ring
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv1
  have hpos : 0 ≤ 2500000 * (polyP u v ^ 2 * polyL u v - 4) := by
    rw [h]
    positivity
  linarith

private lemma pi_pow_bounds :
    (9869 / 1000 : ℝ) ≤ Real.pi ^ 2 ∧
    Real.pi ^ 4 ≤ (97411 / 1000 : ℝ) ∧
    (961 : ℝ) ≤ Real.pi ^ 6 ∧
    Real.pi ^ 8 ≤ (9489 : ℝ) := by
  have hpi0 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hpi_lo : (31415 / 10000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi ≤ (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (31415 / 10000 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by gcongr
    linarith [show (9869 / 1000 : ℝ) ≤ (31415 / 10000 : ℝ) ^ 2 by norm_num]
  · have h1 : Real.pi ^ 4 ≤ (31416 / 10000 : ℝ) ^ 4 := by gcongr
    linarith [show (31416 / 10000 : ℝ) ^ 4 ≤ (97411 / 1000 : ℝ) by norm_num]
  · have h1 : (31415 / 10000 : ℝ) ^ 6 ≤ Real.pi ^ 6 := by gcongr
    linarith [show (961 : ℝ) ≤ (31415 / 10000 : ℝ) ^ 6 by norm_num]
  · have h1 : Real.pi ^ 8 ≤ (31416 / 10000 : ℝ) ^ 8 := by gcongr
    linarith [show (31416 / 10000 : ℝ) ^ 8 ≤ (9489 : ℝ) by norm_num]

private lemma r_sq_mul_polyL_le {r ξ : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    r ^ 2 * polyL (r ^ 2) (ξ ^ 2) ≤
      (4 / 9 : ℝ) * (Real.sin (Real.pi * (r * ξ / 3)) ^ 2 +
        Real.sin (Real.pi * (r * (3 - ξ) / 6)) ^ 2 +
        Real.sin (Real.pi * (r * (3 + ξ) / 6)) ^ 2) := by
  set u := r ^ 2
  set v := ξ ^ 2
  have hu0 : 0 ≤ u := sq_nonneg r
  have hv0 : 0 ≤ v := sq_nonneg ξ
  have hv1 : v ≤ 1 := by
    show ξ ^ 2 ≤ 1
    nlinarith only [hξ0, hξ1]
  have hs1 := sin_sq_ge (Real.pi * (r * ξ / 3))
  have hs2 := sin_sq_ge (Real.pi * (r * (3 - ξ) / 6))
  have hs3 := sin_sq_ge (Real.pi * (r * (3 + ξ) / 6))
  have hsum_id :
      ((Real.pi * (r * ξ / 3)) ^ 2 - (Real.pi * (r * ξ / 3)) ^ 4 / 3 +
          2 * (Real.pi * (r * ξ / 3)) ^ 6 / 45 - (Real.pi * (r * ξ / 3)) ^ 8 / 315) +
      ((Real.pi * (r * (3 - ξ) / 6)) ^ 2 - (Real.pi * (r * (3 - ξ) / 6)) ^ 4 / 3 +
          2 * (Real.pi * (r * (3 - ξ) / 6)) ^ 6 / 45 - (Real.pi * (r * (3 - ξ) / 6)) ^ 8 / 315) +
      ((Real.pi * (r * (3 + ξ) / 6)) ^ 2 - (Real.pi * (r * (3 + ξ) / 6)) ^ 4 / 3 +
          2 * (Real.pi * (r * (3 + ξ) / 6)) ^ 6 / 45 - (Real.pi * (r * (3 + ξ) / 6)) ^ 8 / 315) =
      u * (Real.pi ^ 2 * (1 / 2 + v / 6)
        - (1 / 3 : ℝ) * Real.pi ^ 4 * u * (1 / 8 + v / 12 + v ^ 2 / 72)
        + (2 / 45 : ℝ) * Real.pi ^ 6 * u ^ 2 *
            (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864 + 11 * v ^ 3 / 7776)
        - (1 / 315 : ℝ) * Real.pi ^ 8 * u ^ 3 *
            (1 / 128 + 7 * v / 288 + 35 * v ^ 2 / 5184 + 7 * v ^ 3 / 23328 + 43 * v ^ 4 / 279936)) := by
    simp only [u, v]
    ring
  have hS6 : (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864 : ℝ) ≤
      1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864 + 11 * v ^ 3 / 7776 := by
    have : 0 ≤ 11 * v ^ 3 / 7776 := by positivity
    linarith only [this]
  have hS8 : (1 / 128 + 7 * v / 288 + 35 * v ^ 2 / 5184 + 7 * v ^ 3 / 23328 + 43 * v ^ 4 / 279936 : ℝ) ≤
      1 / 128 + 7 * v / 288 + 2017 * v ^ 2 / 279936 := by
    have hv3 : v ^ 3 ≤ v ^ 2 := by nlinarith only [hv1, sq_nonneg v]
    have hv4 : v ^ 4 ≤ v ^ 2 := by nlinarith only [hv1, hv3, pow_nonneg hv0 3]
    linarith only [hv3, hv4]
  obtain ⟨hp2, hp4, hp6, hp8⟩ := pi_pow_bounds
  have ht2 : (9869 / 1000 : ℝ) * (1 / 2 + v / 6) ≤ Real.pi ^ 2 * (1 / 2 + v / 6) :=
    mul_le_mul_of_nonneg_right hp2 (by positivity)
  have ht4 : (1 / 3 : ℝ) * Real.pi ^ 4 * u * (1 / 8 + v / 12 + v ^ 2 / 72) ≤
      (1 / 3 : ℝ) * (97411 / 1000) * u * (1 / 8 + v / 12 + v ^ 2 / 72) := by
    have hnn : 0 ≤ u * (1 / 8 + v / 12 + v ^ 2 / 72) := by positivity
    nlinarith only [hp4, hnn]
  have ht6 : (2 / 45 : ℝ) * 961 * u ^ 2 * (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864) ≤
      (2 / 45 : ℝ) * Real.pi ^ 6 * u ^ 2 *
        (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864 + 11 * v ^ 3 / 7776) := by
    have h1 : (2 / 45 : ℝ) * 961 * u ^ 2 * (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864) ≤
        (2 / 45 : ℝ) * Real.pi ^ 6 * u ^ 2 * (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864) := by
      have hnn : 0 ≤ u ^ 2 * (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864) := by positivity
      nlinarith only [hp6, hnn]
    have h2 : (2 / 45 : ℝ) * Real.pi ^ 6 * u ^ 2 * (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864) ≤
        (2 / 45 : ℝ) * Real.pi ^ 6 * u ^ 2 *
          (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864 + 11 * v ^ 3 / 7776) :=
      mul_le_mul_of_nonneg_left hS6 (by positivity)
    exact h1.trans h2
  have ht8 : (1 / 315 : ℝ) * Real.pi ^ 8 * u ^ 3 *
        (1 / 128 + 7 * v / 288 + 35 * v ^ 2 / 5184 + 7 * v ^ 3 / 23328 + 43 * v ^ 4 / 279936) ≤
      (1 / 315 : ℝ) * 9489 * u ^ 3 * (1 / 128 + 7 * v / 288 + 2017 * v ^ 2 / 279936) := by
    have h1 : (1 / 315 : ℝ) * Real.pi ^ 8 * u ^ 3 *
          (1 / 128 + 7 * v / 288 + 35 * v ^ 2 / 5184 + 7 * v ^ 3 / 23328 + 43 * v ^ 4 / 279936) ≤
        (1 / 315 : ℝ) * Real.pi ^ 8 * u ^ 3 * (1 / 128 + 7 * v / 288 + 2017 * v ^ 2 / 279936) :=
      mul_le_mul_of_nonneg_left hS8 (by positivity)
    have h2 : (1 / 315 : ℝ) * Real.pi ^ 8 * u ^ 3 *
          (1 / 128 + 7 * v / 288 + 2017 * v ^ 2 / 279936) ≤
        (1 / 315 : ℝ) * 9489 * u ^ 3 * (1 / 128 + 7 * v / 288 + 2017 * v ^ 2 / 279936) := by
      have hnn : 0 ≤ u ^ 3 * (1 / 128 + 7 * v / 288 + 2017 * v ^ 2 / 279936) := by positivity
      nlinarith only [hp8, hnn]
    exact h1.trans h2
  have hLdiff : polyL u v ≤
      (4 / 9 : ℝ) * ((9869 / 1000 : ℝ) * (1 / 2 + v / 6)
        - (1 / 3 : ℝ) * (97411 / 1000) * u * (1 / 8 + v / 12 + v ^ 2 / 72)
        + (2 / 45 : ℝ) * 961 * u ^ 2 * (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864)
        - (1 / 315 : ℝ) * 9489 * u ^ 3 * (1 / 128 + 7 * v / 288 + 2017 * v ^ 2 / 279936)) := by
    have hdiff :
        (4 / 9 : ℝ) * ((9869 / 1000 : ℝ) * (1 / 2 + v / 6)
          - (1 / 3 : ℝ) * (97411 / 1000) * u * (1 / 8 + v / 12 + v ^ 2 / 72)
          + (2 / 45 : ℝ) * 961 * u ^ 2 * (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864)
          - (1 / 315 : ℝ) * 9489 * u ^ 3 * (1 / 128 + 7 * v / 288 + 2017 * v ^ 2 / 279936)) -
          polyL u v =
        (1 / 9000 : ℝ)
        + (1 / 27000 : ℝ) * v
        + (1 / 10800 : ℝ) * u
        + (4 / 10125 : ℝ) * u * v
        + (11 / 19440 : ℝ) * u * v ^ 2
        + (17 / 81000 : ℝ) * u ^ 2
        + (83 / 121500 : ℝ) * u ^ 2 * v
        + (1867 / 2187000 : ℝ) * u ^ 2 * v ^ 2
        + (61 / 151200 : ℝ) * u ^ 3
        + (143 / 243000 : ℝ) * u ^ 3 * v
        + (882809 / 1653372000 : ℝ) * u ^ 3 * v ^ 2 := by
      unfold polyL
      ring
    have hpos : 0 ≤ (4 / 9 : ℝ) * ((9869 / 1000 : ℝ) * (1 / 2 + v / 6)
          - (1 / 3 : ℝ) * (97411 / 1000) * u * (1 / 8 + v / 12 + v ^ 2 / 72)
          + (2 / 45 : ℝ) * 961 * u ^ 2 * (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864)
          - (1 / 315 : ℝ) * 9489 * u ^ 3 * (1 / 128 + 7 * v / 288 + 2017 * v ^ 2 / 279936)) -
          polyL u v := by
      rw [hdiff]
      positivity
    linarith only [hpos]
  have hstep : u * polyL u v ≤ (4 / 9 : ℝ) *
      (u * (Real.pi ^ 2 * (1 / 2 + v / 6)
        - (1 / 3 : ℝ) * Real.pi ^ 4 * u * (1 / 8 + v / 12 + v ^ 2 / 72)
        + (2 / 45 : ℝ) * Real.pi ^ 6 * u ^ 2 *
            (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864 + 11 * v ^ 3 / 7776)
        - (1 / 315 : ℝ) * Real.pi ^ 8 * u ^ 3 *
            (1 / 128 + 7 * v / 288 + 35 * v ^ 2 / 5184 + 7 * v ^ 3 / 23328 + 43 * v ^ 4 / 279936))) := by
    have hmul := mul_le_mul_of_nonneg_left hLdiff hu0
    have hmid :
        (9869 / 1000 : ℝ) * (1 / 2 + v / 6)
          - (1 / 3 : ℝ) * (97411 / 1000) * u * (1 / 8 + v / 12 + v ^ 2 / 72)
          + (2 / 45 : ℝ) * 961 * u ^ 2 * (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864)
          - (1 / 315 : ℝ) * 9489 * u ^ 3 * (1 / 128 + 7 * v / 288 + 2017 * v ^ 2 / 279936) ≤
        Real.pi ^ 2 * (1 / 2 + v / 6)
          - (1 / 3 : ℝ) * Real.pi ^ 4 * u * (1 / 8 + v / 12 + v ^ 2 / 72)
          + (2 / 45 : ℝ) * Real.pi ^ 6 * u ^ 2 *
              (1 / 32 + 5 * v / 96 + 5 * v ^ 2 / 864 + 11 * v ^ 3 / 7776)
          - (1 / 315 : ℝ) * Real.pi ^ 8 * u ^ 3 *
              (1 / 128 + 7 * v / 288 + 35 * v ^ 2 / 5184 + 7 * v ^ 3 / 23328 + 43 * v ^ 4 / 279936) := by
      linarith only [ht2, ht4, ht6, ht8]
    have hmul2 := mul_le_mul_of_nonneg_left hmid (show (0 : ℝ) ≤ (4 / 9 : ℝ) * u by positivity)
    linarith only [hmul, hmul2]
  linarith only [hs1, hs2, hs3, hsum_id, hstep]

private lemma two_mul_r_capG_le_polyP (M : ℝ) {r ξ : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    2 * r * capG M (r * ξ / 3) (r * (3 - ξ) / 6) (r * (3 + ξ) / 6) ≤ polyP (r ^ 2) (ξ ^ 2) := by
  set D := (4 / 9 : ℝ) * (Real.sin (Real.pi * (r * ξ / 3)) ^ 2 +
    Real.sin (Real.pi * (r * (3 - ξ) / 6)) ^ 2 +
    Real.sin (Real.pi * (r * (3 + ξ) / 6)) ^ 2)
  have hu0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hu1 : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
  have hv0 : 0 ≤ ξ ^ 2 := sq_nonneg ξ
  have hv1 : ξ ^ 2 ≤ 1 := by nlinarith only [hξ0, hξ1]
  have hPpos : 0 < polyP (r ^ 2) (ξ ^ 2) := by
    unfold polyP
    nlinarith only [hu0, hu1, hv0, hv1]
  have h4 := four_le_polyP_sq_mul_polyL hu0 hu1 hv0 hv1
  have hD := r_sq_mul_polyL_le hr0 hr1 hξ0 hξ1
  have h4r : 4 * r ^ 2 ≤ polyP (r ^ 2) (ξ ^ 2) ^ 2 * D := by
    have h1 : 4 * r ^ 2 ≤ polyP (r ^ 2) (ξ ^ 2) ^ 2 * (r ^ 2 * polyL (r ^ 2) (ξ ^ 2)) := by
      have := mul_le_mul_of_nonneg_right h4 hu0
      linarith only [this]
    have h2 : polyP (r ^ 2) (ξ ^ 2) ^ 2 * (r ^ 2 * polyL (r ^ 2) (ξ ^ 2)) ≤
        polyP (r ^ 2) (ξ ^ 2) ^ 2 * D :=
      mul_le_mul_of_nonneg_left hD (sq_nonneg _)
    exact h1.trans h2
  have hDpos : 0 < D := by
    by_contra hle
    push_neg at hle
    have : polyP (r ^ 2) (ξ ^ 2) ^ 2 * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
    nlinarith only [hr0, h4r, this]
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  have hlin : 2 * r ≤ polyP (r ^ 2) (ξ ^ 2) * Real.sqrt D := by
    have hsq : (2 * r) ^ 2 ≤ (polyP (r ^ 2) (ξ ^ 2) * Real.sqrt D) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hDpos.le]
      linarith only [h4r]
    by_contra hlt
    push_neg at hlt
    nlinarith only [hsq, hr0, mul_pos hPpos hsqrt_pos, hlt]
  have hinv : 2 * r * (Real.sqrt D)⁻¹ ≤ polyP (r ^ 2) (ξ ^ 2) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hsqrt_pos]
    exact hlin
  calc
    2 * r * capG M (r * ξ / 3) (r * (3 - ξ) / 6) (r * (3 + ξ) / 6)
      ≤ 2 * r * (Real.sqrt D)⁻¹ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    _ ≤ polyP (r ^ 2) (ξ ^ 2) := hinv

private lemma integral_polyP :
    (∫ r in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..1, polyP (r ^ 2) (ξ ^ 2)) = 116 / 75 := by
  have hinner : ∀ r : ℝ,
      (∫ ξ in (0 : ℝ)..1, polyP (r ^ 2) (ξ ^ 2)) =
        13 / 10 + 14 / 25 * r ^ 2 + 3 / 10 * r ^ 4 := by
    intro r
    have hrew : (fun ξ : ℝ => polyP (r ^ 2) (ξ ^ 2)) =
        fun ξ : ℝ => (34 / 25 + r ^ 2 / 2 + 3 / 10 * r ^ 4) +
          ((-9 / 50 + 9 / 50 * r ^ 2) * ξ ^ 2) := by
      ext ξ
      unfold polyP
      ring
    have hi1 : IntervalIntegrable (fun _ : ℝ => 34 / 25 + r ^ 2 / 2 + 3 / 10 * r ^ 4) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ξ : ℝ => (-9 / 50 + 9 / 50 * r ^ 2) * ξ ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun ξ : ℝ => (-9 / 50 + 9 / 50 * r ^ 2) * ξ ^ 2).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_add hi1 hi2]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul]
    norm_num <;> ring
  simp_rw [hinner]
  have ho1 : IntervalIntegrable (fun _ : ℝ => (13 / 10 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have ho2 : IntervalIntegrable (fun r : ℝ => (14 / 25 : ℝ) * r ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun r : ℝ => (14 / 25 : ℝ) * r ^ 2).intervalIntegrable _ _
  have ho12 : IntervalIntegrable (fun r : ℝ => (13 / 10 : ℝ) + 14 / 25 * r ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun r : ℝ => (13 / 10 : ℝ) + 14 / 25 * r ^ 2).intervalIntegrable _ _
  have ho3 : IntervalIntegrable (fun r : ℝ => (3 / 10 : ℝ) * r ^ 4) volume 0 1 :=
    (by fun_prop : Continuous fun r : ℝ => (3 / 10 : ℝ) * r ^ 4).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ho12 ho3, intervalIntegral.integral_add ho1 ho2]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  simp only [smul_eq_mul]
  norm_num

private lemma isFiniteMeasure_Ioc (a b : ℝ) : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_bzMeasure : IsFiniteMeasure bzMeasure := by
  refine ⟨?_⟩
  rw [bzMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, brillouin,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))

private lemma volume_restrict_prod (s t : Set ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (s ×ˢ t) = (volume.restrict s).prod (volume.restrict t) := by
  simp only [Measure.volume_eq_prod, Measure.prod_restrict]

private lemma integrable_of_bound_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {M : ℝ}
    (h0 : ∀ x, 0 ≤ f x) (hM : ∀ x, f x ≤ M) : Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact hM x)

private lemma intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (h0 : ∀ x, 0 ≤ f x) (hM : ∀ x, f x ≤ M) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  constructor
  · haveI := isFiniteMeasure_Ioc a b
    exact integrable_of_bound_const hf h0 hM
  · haveI := isFiniteMeasure_Ioc b a
    exact integrable_of_bound_const hf h0 hM

private lemma intervalIntegrable_integral_Ioc {h : ℝ × ℝ → ℝ} (hh : Measurable h)
    {M : ℝ} (h0 : ∀ p, 0 ≤ h p) (hM : ∀ p, h p ≤ M) (c d a b : ℝ) :
    IntervalIntegrable (fun x => ∫ y in Set.Ioc c d, h (x, y)) volume a b := by
  have hI : ∀ u v : ℝ, IntegrableOn (fun x => ∫ y in Set.Ioc c d, h (x, y)) (Set.Ioc u v) volume := by
    intro u v
    haveI := isFiniteMeasure_Ioc u v
    haveI := isFiniteMeasure_Ioc c d
    have hint : Integrable h ((volume.restrict (Set.Ioc u v)).prod (volume.restrict (Set.Ioc c d))) :=
      integrable_of_bound_const hh h0 hM
    exact hint.integral_prod_left
  exact ⟨hI a b, hI b a⟩

private lemma ae_ne_volume (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  rw [ae_iff]
  have h : {x : ℝ | ¬ x ≠ c} = {c} := by ext x; simp
  rw [h, Real.volume_singleton]

private lemma integral_Ioc_ite_lt_eq_le {a b c : ℝ} (f : ℝ → ℝ) :
    (∫ x in Set.Ioc a b, if x < c then f x else 0) =
      ∫ x in Set.Ioc a b, if x ≤ c then f x else 0 := by
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [ae_ne_volume c] with x hx _
  simp [le_iff_lt_or_eq, hx]

private lemma integral_Ioc_ite_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioc a c) volume) :
    (∫ x in Set.Ioc a c, if x ≤ b then f x else 0) = ∫ x in Set.Ioc a b, f x := by
  have hi1 : IntervalIntegrable (fun x => if x ≤ b then f x else 0) volume a b := by
    refine ⟨?_, by rw [Set.Ioc_eq_empty_of_le hab]; exact integrableOn_empty⟩
    exact (hf.mono_set (Set.Ioc_subset_Ioc_right hbc)).congr_fun
      (fun x hx => (if_pos hx.2).symm) measurableSet_Ioc
  have hi2 : IntervalIntegrable (fun x => if x ≤ b then f x else 0) volume b c := by
    refine ⟨?_, by rw [Set.Ioc_eq_empty_of_le hbc]; exact integrableOn_empty⟩
    exact (integrableOn_zero (μ := volume) (s := Set.Ioc b c)).congr_fun
      (fun x hx => (if_neg (not_le.mpr hx.1)).symm) measurableSet_Ioc
  rw [← intervalIntegral.integral_of_le (hab.trans hbc),
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hbc]
  have h1 : (∫ x in Set.Ioc a b, if x ≤ b then f x else 0) = ∫ x in Set.Ioc a b, f x :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx => if_pos hx.2
  have h2 : (∫ x in Set.Ioc b c, if x ≤ b then f x else 0) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun x hx => if_neg (not_le.mpr hx.1)]
    simp
  rw [h1, h2, add_zero]

private lemma integral_Ioc_ite_gt {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioc a c) volume) :
    (∫ x in Set.Ioc a c, if b < x then f x else 0) = ∫ x in Set.Ioc b c, f x := by
  have hi1 : IntervalIntegrable (fun x => if b < x then f x else 0) volume a b := by
    refine ⟨?_, by rw [Set.Ioc_eq_empty_of_le hab]; exact integrableOn_empty⟩
    exact (integrableOn_zero (μ := volume) (s := Set.Ioc a b)).congr_fun
      (fun x hx => (if_neg (not_lt.mpr hx.2)).symm) measurableSet_Ioc
  have hi2 : IntervalIntegrable (fun x => if b < x then f x else 0) volume b c := by
    refine ⟨?_, by rw [Set.Ioc_eq_empty_of_le hbc]; exact integrableOn_empty⟩
    exact (hf.mono_set (Set.Ioc_subset_Ioc_left hab)).congr_fun
      (fun x hx => (if_pos hx.1).symm) measurableSet_Ioc
  rw [← intervalIntegral.integral_of_le (hab.trans hbc),
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hbc]
  have h1 : (∫ x in Set.Ioc a b, if b < x then f x else 0) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun x hx => if_neg (not_lt.mpr hx.2)]
    simp
  have h2 : (∫ x in Set.Ioc b c, if b < x then f x else 0) = ∫ x in Set.Ioc b c, f x :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx => if_pos hx.1
  rw [h1, h2, zero_add]

private lemma intervalIntegral_comp_mul_left_real {a b c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) :
    (∫ x in a..b, f (c * x)) = c⁻¹ * ∫ x in c * a..c * b, f x := by
  rw [intervalIntegral.integral_comp_mul_left]
  · rfl
  · exact hc

private lemma intervalIntegral_neg_pi_pi_eq_zero_two_pi {g : ℝ → ℝ}
    (hi : ∀ a b, IntervalIntegrable g volume a b)
    (hper : ∀ x, g (x + 2 * Real.pi) = g x) :
    (∫ x in (-Real.pi)..Real.pi, g x) = ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) 0) (hi 0 Real.pi)]
  have hshift : (∫ x in (-Real.pi)..0, g x) = ∫ x in Real.pi..(2 * Real.pi), g x := by
    have h1 : (∫ x in (-Real.pi)..0, g x) = ∫ x in (-Real.pi)..0, g (x + 2 * Real.pi) :=
      intervalIntegral.integral_congr fun x _ => (hper x).symm
    rw [h1, intervalIntegral.integral_comp_add_right,
      show -Real.pi + 2 * Real.pi = Real.pi by ring, show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring]
  rw [hshift, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi) (hi Real.pi (2 * Real.pi))]

open Classical in
private lemma le_sum_six_ite {x : ℝ} (hx : 0 ≤ x)
    {p1 p2 p3 p4 p5 p6 : Prop}
    (h : p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) :
    x ≤ (if p1 then x else 0) + (if p2 then x else 0) + (if p3 then x else 0) +
        (if p4 then x else 0) + (if p5 then x else 0) + (if p6 then x else 0) := by
  have hi : ∀ (q : Prop), 0 ≤ if q then x else 0 := fun q => by
    split_ifs <;> linarith
  rcases h with h1 | h2 | h3 | h4 | h5 | h6
  · rw [if_pos h1]; linarith [hi p2, hi p3, hi p4, hi p5, hi p6]
  · rw [if_pos h2]; linarith [hi p1, hi p3, hi p4, hi p5, hi p6]
  · rw [if_pos h3]; linarith [hi p1, hi p2, hi p4, hi p5, hi p6]
  · rw [if_pos h4]; linarith [hi p1, hi p2, hi p3, hi p5, hi p6]
  · rw [if_pos h5]; linarith [hi p1, hi p2, hi p3, hi p4, hi p6]
  · rw [if_pos h6]; linarith [hi p1, hi p2, hi p3, hi p4, hi p5]

private lemma setIntegral_le_sum_six {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) {f f1 f2 f3 f4 f5 f6 : α → ℝ}
    (hf : IntegrableOn f s μ) (h1 : IntegrableOn f1 s μ) (h2 : IntegrableOn f2 s μ)
    (h3 : IntegrableOn f3 s μ) (h4 : IntegrableOn f4 s μ) (h5 : IntegrableOn f5 s μ)
    (h6 : IntegrableOn f6 s μ)
    (hle : ∀ x ∈ s, f x ≤ f1 x + f2 x + f3 x + f4 x + f5 x + f6 x) :
    ∫ x in s, f x ∂μ ≤
      (∫ x in s, f1 x ∂μ) + (∫ x in s, f2 x ∂μ) + (∫ x in s, f3 x ∂μ) +
      (∫ x in s, f4 x ∂μ) + (∫ x in s, f5 x ∂μ) + (∫ x in s, f6 x ∂μ) := by
  have h12 : IntegrableOn (fun x => f1 x + f2 x) s μ := h1.add h2
  have h123 : IntegrableOn (fun x => f1 x + f2 x + f3 x) s μ := h12.add h3
  have h1234 : IntegrableOn (fun x => f1 x + f2 x + f3 x + f4 x) s μ := h123.add h4
  have h12345 : IntegrableOn (fun x => f1 x + f2 x + f3 x + f4 x + f5 x) s μ := h1234.add h5
  have h123456 : IntegrableOn (fun x => f1 x + f2 x + f3 x + f4 x + f5 x + f6 x) s μ :=
    h12345.add h6
  calc
    ∫ x in s, f x ∂μ ≤ ∫ x in s, f1 x + f2 x + f3 x + f4 x + f5 x + f6 x ∂μ :=
      setIntegral_mono_on hf h123456 hs hle
    _ = (∫ x in s, f1 x + f2 x + f3 x + f4 x + f5 x ∂μ) + ∫ x in s, f6 x ∂μ :=
      integral_add h12345 h6
    _ = (∫ x in s, f1 x + f2 x + f3 x + f4 x ∂μ) + (∫ x in s, f5 x ∂μ) + ∫ x in s, f6 x ∂μ := by
        rw [integral_add h1234 h5]
    _ = (∫ x in s, f1 x + f2 x + f3 x ∂μ) + (∫ x in s, f4 x ∂μ) + (∫ x in s, f5 x ∂μ) +
        ∫ x in s, f6 x ∂μ := by
        rw [integral_add h123 h4]
    _ = (∫ x in s, f1 x + f2 x ∂μ) + (∫ x in s, f3 x ∂μ) + (∫ x in s, f4 x ∂μ) +
        (∫ x in s, f5 x ∂μ) + ∫ x in s, f6 x ∂μ := by
        rw [integral_add h12 h3]
    _ = (∫ x in s, f1 x ∂μ) + (∫ x in s, f2 x ∂μ) + (∫ x in s, f3 x ∂μ) +
        (∫ x in s, f4 x ∂μ) + (∫ x in s, f5 x ∂μ) + ∫ x in s, f6 x ∂μ := by
        rw [integral_add h1 h2]

open Classical in
private def triInt (M : ℝ) (P : ℝ → ℝ → ℝ → Prop) : ℝ :=
  ∫ a in Set.Ioc (0 : ℝ) 1, ∫ b in Set.Ioc (0 : ℝ) (1 - a),
    if P a b (1 - a - b) then capG M a b (1 - a - b) else 0

open Classical in
private lemma triInt_swap_bc (M : ℝ) (P : ℝ → ℝ → ℝ → Prop) :
    triInt M (fun a b c => P a c b) = triInt M P := by
  unfold triInt
  refine setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
  have h1a : 0 ≤ 1 - a := by linarith [ha.2]
  rw [← intervalIntegral.integral_of_le h1a, ← intervalIntegral.integral_of_le h1a]
  set F : ℝ → ℝ := fun t => if P a t (1 - a - t) then capG M a t (1 - a - t) else 0
  have h1 : (∫ b in (0 : ℝ)..(1 - a),
        if P a (1 - a - b) b then capG M a b (1 - a - b) else 0) =
      ∫ b in (0 : ℝ)..(1 - a), F ((1 - a) - b) := by
    refine intervalIntegral.integral_congr fun b _ => ?_
    simp only [F]
    rw [show 1 - a - (1 - a - b) = b by ring, capG_swap_bc]
  rw [h1, intervalIntegral.integral_comp_sub_left (f := F) (d := 1 - a), sub_self, sub_zero]

open Classical in
private lemma triInt_swap_ab {M : ℝ} (hM : 0 ≤ M) (P : ℝ → ℝ → ℝ → Prop)
    (hP : MeasurableSet {p : ℝ × ℝ | P p.1 p.2 (1 - p.1 - p.2)}) :
    triInt M (fun a b c => P b a c) = triInt M P := by
  haveI := isFiniteMeasure_Ioc (0 : ℝ) 1
  have hrew : ∀ (Q : ℝ → ℝ → ℝ → Prop),
      (∀ a, MeasurableSet {b : ℝ | Q a b (1 - a - b)}) →
      triInt M Q = ∫ a in Set.Ioc (0 : ℝ) 1, ∫ b in Set.Ioc (0 : ℝ) 1,
        if b < 1 - a then (if Q a b (1 - a - b) then capG M a b (1 - a - b) else 0) else 0 := by
    intro Q hQ
    unfold triInt
    refine setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
    have hm : Measurable (fun b : ℝ => if Q a b (1 - a - b) then capG M a b (1 - a - b) else 0) :=
      Measurable.ite (hQ a)
        (measurable_capG_comp M measurable_const measurable_id (measurable_const.sub measurable_id))
        measurable_const
    have hint : IntegrableOn
        (fun b : ℝ => if Q a b (1 - a - b) then capG M a b (1 - a - b) else 0)
        (Set.Ioc (0 : ℝ) 1) volume :=
      integrable_of_bound_const hm
        (fun b => by split_ifs; exact capG_nonneg hM _ _ _; exact le_rfl)
        (fun b => by split_ifs; exact capG_le _ _ _ _; exact hM)
    rw [integral_Ioc_ite_lt_eq_le, integral_Ioc_ite_le (by linarith [ha.2]) (by linarith [ha.1]) hint]
  have hP' : MeasurableSet {p : ℝ × ℝ | P p.2 p.1 (1 - p.1 - p.2)} := by
    have : {p : ℝ × ℝ | P p.2 p.1 (1 - p.1 - p.2)} =
        (fun p : ℝ × ℝ => (p.2, p.1)) ⁻¹' {p : ℝ × ℝ | P p.1 p.2 (1 - p.1 - p.2)} := by
      ext ⟨a, b⟩
      simp [sub_right_comm]
    rw [this]
    exact hP.preimage (continuous_snd.prodMk continuous_fst).measurable
  have hPa : ∀ a : ℝ, MeasurableSet {b : ℝ | P a b (1 - a - b)} := fun a =>
    hP.preimage (continuous_const.prodMk continuous_id).measurable
  have hPa' : ∀ a : ℝ, MeasurableSet {b : ℝ | P b a (1 - a - b)} := fun a =>
    hP'.preimage (continuous_const.prodMk continuous_id).measurable
  rw [hrew _ hPa', hrew _ hPa]
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      if p.2 < 1 - p.1 then
        (if P p.2 p.1 (1 - p.1 - p.2) then capG M p.1 p.2 (1 - p.1 - p.2) else 0)
      else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst))
      (Measurable.ite hP'
        (measurable_capG_comp M measurable_fst measurable_snd
          ((measurable_const.sub measurable_fst).sub measurable_snd))
        measurable_const)
      measurable_const
  have hint_prod : Integrable
      (Function.uncurry fun a b : ℝ =>
        if b < 1 - a then
          (if P b a (1 - a - b) then capG M a b (1 - a - b) else 0)
        else 0)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    integrable_of_bound_const hmeas
      (fun p => by dsimp [Function.uncurry]; split_ifs; exact capG_nonneg hM _ _ _; all_goals exact le_rfl)
      (fun p => by dsimp [Function.uncurry]; split_ifs; exact capG_le _ _ _ _; all_goals exact hM)
  rw [integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioc fun b _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun a _ => ?_
  have hlt : (b < 1 - a) ↔ (a < 1 - b) := by constructor <;> intro h <;> linarith
  simp only [hlt, show 1 - a - b = 1 - b - a by ring, capG_swap_ab M a b]

private lemma integral_cap_trunc_le {M : ℝ} (hM : 0 ≤ M) :
    ∫ k, min M (capIntegrand k) ∂bzMeasure ≤ 116 / 75 := by
  haveI := isFiniteMeasure_Ioc (-Real.pi) Real.pi
  haveI := isFiniteMeasure_Ioc (0 : ℝ) 1
  haveI := isFiniteMeasure_Ioc (0 : ℝ) (1 / 3 : ℝ)
  have hmeas_fM : Measurable (fun k : ℝ × ℝ => min M (capIntegrand k)) :=
    measurable_const.min measurable_capIntegrand
  have hfM0 : ∀ k, 0 ≤ min M (capIntegrand k) := fun k => le_min hM (capIntegrand_nonneg k)
  have hfMM : ∀ k, min M (capIntegrand k) ≤ M := fun k => min_le_left _ _
  -- Step 1: Unfold bzMeasure and apply Fubini on (-π, π] × (-π, π]
  have hstep1 : ∫ k, min M (capIntegrand k) ∂bzMeasure =
      (1 / (2 * Real.pi) ^ 2) *
        ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, min M (capIntegrand (x, y)) := by
    rw [bzMeasure, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
    congr 1
    rw [brillouin, volume_restrict_prod]
    have hint : Integrable (fun k => min M (capIntegrand k))
        ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
      integrable_of_bound_const hmeas_fM hfM0 hfMM
    rw [integral_prod _ hint]
    have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    simp_rw [← intervalIntegral.integral_of_le hpi]
  -- Step 2: Periodicity to [0, 2π]² and rescaling by 2π to [0, 1]²
  have hper_x : ∀ x y, min M (capIntegrand (x + 2 * Real.pi, y)) = min M (capIntegrand (x, y)) := by
    intro x y
    unfold capIntegrand
    have h1 : 1 - bandY true (x + 2 * Real.pi, y) ^ 2 = 1 - bandY true (x, y) ^ 2 := by
      simp only [bandY, bandSign, ite_true, one_mul, div_pow, normSq_blochF]
      rw [Real.cos_add_two_pi, show x + 2 * Real.pi - y = (x - y) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    rw [h1]
  have hper_y : ∀ x y, min M (capIntegrand (x, y + 2 * Real.pi)) = min M (capIntegrand (x, y)) := by
    intro x y
    unfold capIntegrand
    have h1 : 1 - bandY true (x, y + 2 * Real.pi) ^ 2 = 1 - bandY true (x, y) ^ 2 := by
      simp only [bandY, bandSign, ite_true, one_mul, div_pow, normSq_blochF]
      rw [Real.cos_add_two_pi, show x - (y + 2 * Real.pi) = (x - y) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi]
    rw [h1]
  have hstep2 : ∫ k, min M (capIntegrand k) ∂bzMeasure =
      ∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1, capG M x y (x - y) := by
    rw [hstep1]
    have houter_per : ∀ x,
        (∫ y in (-Real.pi)..Real.pi, min M (capIntegrand (x + 2 * Real.pi, y))) =
        ∫ y in (-Real.pi)..Real.pi, min M (capIntegrand (x, y)) := fun x =>
      intervalIntegral.integral_congr fun y _ => hper_x x y
    have houter_ii : ∀ a b, IntervalIntegrable
        (fun x => ∫ y in (-Real.pi)..Real.pi, min M (capIntegrand (x, y))) volume a b := by
      intro a b
      have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      simp_rw [intervalIntegral.integral_of_le hpi]
      exact intervalIntegrable_integral_Ioc hmeas_fM hfM0 hfMM (-Real.pi) Real.pi a b
    rw [intervalIntegral_neg_pi_pi_eq_zero_two_pi houter_ii houter_per]
    have hinner_per : ∀ x,
        (∫ y in (-Real.pi)..Real.pi, min M (capIntegrand (x, y))) =
        ∫ y in (0 : ℝ)..(2 * Real.pi), min M (capIntegrand (x, y)) := fun x =>
      intervalIntegral_neg_pi_pi_eq_zero_two_pi
        (fun a b => intervalIntegrable_of_bound
          (hmeas_fM.comp (continuous_const.prodMk continuous_id).measurable)
          (fun y => hfM0 (x, y)) (fun y => hfMM (x, y)) a b)
        (fun y => hper_y x y)
    simp_rw [hinner_per]
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hscale_y : ∀ x,
        (∫ y in (0 : ℝ)..(2 * Real.pi), min M (capIntegrand (x, y))) =
        (2 * Real.pi) * ∫ y in (0 : ℝ)..1, min M (capIntegrand (x, 2 * Real.pi * y)) := by
      intro x
      have h0 := intervalIntegral_comp_mul_left_real (a := 0) (b := 1) h2pi_ne
        (fun y => min M (capIntegrand (x, y)))
      rw [mul_zero, mul_one] at h0
      have h1 : (2 * Real.pi) * (∫ y in (0 : ℝ)..1, min M (capIntegrand (x, 2 * Real.pi * y))) =
          (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
            ∫ y in (0 : ℝ)..(2 * Real.pi), min M (capIntegrand (x, y))) :=
        congr_arg ((2 * Real.pi) * ·) h0
      rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] at h1
      exact h1.symm
    simp_rw [hscale_y]
    rw [intervalIntegral.integral_const_mul]
    have hscale_x :
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..1, min M (capIntegrand (x, 2 * Real.pi * y))) =
        (2 * Real.pi) * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          min M (capIntegrand (2 * Real.pi * x, 2 * Real.pi * y)) := by
      have h0 := intervalIntegral_comp_mul_left_real (a := 0) (b := 1) h2pi_ne
        (fun x => ∫ y in (0 : ℝ)..1, min M (capIntegrand (x, 2 * Real.pi * y)))
      rw [mul_zero, mul_one] at h0
      have h1 : (2 * Real.pi) *
            (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
              min M (capIntegrand (2 * Real.pi * x, 2 * Real.pi * y))) =
          (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
            ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..1,
              min M (capIntegrand (x, 2 * Real.pi * y))) :=
        congr_arg ((2 * Real.pi) * ·) h0
      rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] at h1
      exact h1.symm
    rw [hscale_x]
    have hcancel : (1 / (2 * Real.pi) ^ 2) * (2 * Real.pi * (2 * Real.pi *
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          min M (capIntegrand (2 * Real.pi * x, 2 * Real.pi * y)))) =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          min M (capIntegrand (2 * Real.pi * x, 2 * Real.pi * y)) := by
      field_simp
    rw [hcancel]
    have harg : ∀ x y, min M (capIntegrand (2 * Real.pi * x, 2 * Real.pi * y)) =
        capG M x y (x - y) := by
      intro x y
      unfold capIntegrand capG
      rw [one_sub_bandY_sq]
      simp only [show 2 * Real.pi * x / 2 = Real.pi * x by ring,
        show 2 * Real.pi * y / 2 = Real.pi * y by ring,
        show (2 * Real.pi * x - 2 * Real.pi * y) / 2 = Real.pi * (x - y) by ring]
    simp_rw [harg, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  -- Step 3 & 4: Fold [0,1]² into 2 times the simplex 0 < a, 0 < b, a + b < 1
  have hstep34 : ∫ k, min M (capIntegrand k) ∂bzMeasure =
      2 * ∫ a in Set.Ioc (0 : ℝ) 1, ∫ b in Set.Ioc (0 : ℝ) (1 - a), capG M a b (1 - a - b) := by
    rw [hstep2]
    have hsplit : ∀ x y : ℝ, capG M x y (x - y) =
        (if y < x then capG M x y (x - y) else 0) +
        (if x ≤ y then capG M x y (x - y) else 0) := by
      intro x y
      by_cases h : y < x
      · simp [h, not_le.mpr h]
      · simp [h, le_of_not_gt h]
    have hmeas_lt : Measurable (fun p : ℝ × ℝ =>
        if p.2 < p.1 then capG M p.1 p.2 (p.1 - p.2) else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        (measurable_capG_comp M measurable_fst measurable_snd (measurable_fst.sub measurable_snd))
        measurable_const
    have hmeas_le : Measurable (fun p : ℝ × ℝ =>
        if p.1 ≤ p.2 then capG M p.1 p.2 (p.1 - p.2) else 0) :=
      Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        (measurable_capG_comp M measurable_fst measurable_snd (measurable_fst.sub measurable_snd))
        measurable_const
    have hint_lt_prod : Integrable (fun p : ℝ × ℝ =>
        if p.2 < p.1 then capG M p.1 p.2 (p.1 - p.2) else 0)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
      integrable_of_bound_const hmeas_lt
        (fun p => by split_ifs; exact capG_nonneg hM _ _ _; exact le_rfl)
        (fun p => by split_ifs; exact capG_le _ _ _ _; exact hM)
    have hint_le_prod : Integrable (fun p : ℝ × ℝ =>
        if p.1 ≤ p.2 then capG M p.1 p.2 (p.1 - p.2) else 0)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
      integrable_of_bound_const hmeas_le
        (fun p => by split_ifs; exact capG_nonneg hM _ _ _; exact le_rfl)
        (fun p => by split_ifs; exact capG_le _ _ _ _; exact hM)
    have hsum : (∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1, capG M x y (x - y)) =
        (∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1,
          if y < x then capG M x y (x - y) else 0) +
        (∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1,
          if x ≤ y then capG M x y (x - y) else 0) := by
      have hinner_add : ∀ x : ℝ,
          (∫ y in Set.Ioc (0 : ℝ) 1, capG M x y (x - y)) =
          (∫ y in Set.Ioc (0 : ℝ) 1, if y < x then capG M x y (x - y) else 0) +
          (∫ y in Set.Ioc (0 : ℝ) 1, if x ≤ y then capG M x y (x - y) else 0) := by
        intro x
        have hcongr : (∫ y in Set.Ioc (0 : ℝ) 1, capG M x y (x - y)) =
            ∫ y in Set.Ioc (0 : ℝ) 1,
              ((if y < x then capG M x y (x - y) else 0) +
               (if x ≤ y then capG M x y (x - y) else 0)) :=
          setIntegral_congr_fun measurableSet_Ioc fun y _ => hsplit x y
        rw [hcongr]
        refine integral_add ?_ ?_
        · exact integrable_of_bound_const
            (hmeas_lt.comp (continuous_const.prodMk continuous_id).measurable)
            (fun y => by split_ifs; exact capG_nonneg hM _ _ _; exact le_rfl)
            (fun y => by split_ifs; exact capG_le _ _ _ _; exact hM)
        · exact integrable_of_bound_const
            (hmeas_le.comp (continuous_const.prodMk continuous_id).measurable)
            (fun y => by split_ifs; exact capG_nonneg hM _ _ _; exact le_rfl)
            (fun y => by split_ifs; exact capG_le _ _ _ _; exact hM)
      simp_rw [hinner_add]
      exact integral_add hint_lt_prod.integral_prod_left hint_le_prod.integral_prod_left
    have hsym : (∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1,
          if x ≤ y then capG M x y (x - y) else 0) =
        ∫ x in Set.Ioc (0 : ℝ) 1, ∫ y in Set.Ioc (0 : ℝ) 1,
          if y < x then capG M x y (x - y) else 0 := by
      rw [integral_integral_swap hint_le_prod]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
      rw [← integral_Ioc_ite_lt_eq_le]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      split_ifs
      · rw [capG_swap_ab, ← capG_neg_c, show -(x - y) = y - x by ring]
      · rfl
    rw [hsum, hsym, ← two_mul]
    congr 1
    rw [integral_integral_swap hint_lt_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
    have hint_x : IntegrableOn (fun x => capG M x a (x - a)) (Set.Ioc (0 : ℝ) 1) volume :=
      integrable_of_bound_const
        (measurable_capG_comp M measurable_id measurable_const (measurable_id.sub measurable_const))
        (fun _ => capG_nonneg hM _ _ _) (fun _ => capG_le _ _ _ _)
    rw [integral_Ioc_ite_gt ha.1.le ha.2 hint_x, ← intervalIntegral.integral_of_le ha.2,
      ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 - a by linarith [ha.2])]
    have hcongr : (∫ x in a..1, capG M x a (x - a)) =
        ∫ x in (0 + a)..((1 - a) + a), capG M a (x - a) (1 - x) := by
      rw [zero_add, sub_add_cancel]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [capG_swap_ab, capG_swap_bc, capG_one_sub_c, capG_swap_bc]
    rw [hcongr, ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun b _ => ?_
    rw [add_sub_cancel_right, show 1 - (b + a) = 1 - a - b by ring]
  -- Step 5: S₃ symmetry on the simplex yields ≤ 12 * triInt (b ≤ a ≤ c)
  open Classical in
  have hstep5 : ∫ k, min M (capIntegrand k) ∂bzMeasure ≤
      12 * triInt M (fun b a c => b ≤ a ∧ a ≤ c) := by
    rw [hstep34]
    have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1 - p.1 - p.2} :=
      (measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd ((measurable_const.sub measurable_fst).sub measurable_snd))
    have hm2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ 1 - p.1 - p.2} :=
      (measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst ((measurable_const.sub measurable_fst).sub measurable_snd))
    have hm3 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 1 - p.1 - p.2 ∧ 1 - p.1 - p.2 ≤ p.2} :=
      (measurableSet_le measurable_fst ((measurable_const.sub measurable_fst).sub measurable_snd)).inter
        (measurableSet_le ((measurable_const.sub measurable_fst).sub measurable_snd) measurable_snd)
    have hm4 : MeasurableSet {p : ℝ × ℝ | 1 - p.1 - p.2 ≤ p.1 ∧ p.1 ≤ p.2} :=
      (measurableSet_le ((measurable_const.sub measurable_fst).sub measurable_snd) measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd)
    have hm5 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ 1 - p.1 - p.2 ∧ 1 - p.1 - p.2 ≤ p.1} :=
      (measurableSet_le measurable_snd ((measurable_const.sub measurable_fst).sub measurable_snd)).inter
        (measurableSet_le ((measurable_const.sub measurable_fst).sub measurable_snd) measurable_fst)
    have hm6 : MeasurableSet {p : ℝ × ℝ | 1 - p.1 - p.2 ≤ p.2 ∧ p.2 ≤ p.1} :=
      (measurableSet_le ((measurable_const.sub measurable_fst).sub measurable_snd) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    set J := triInt M (fun a b c => a ≤ b ∧ b ≤ c)
    have h2 : triInt M (fun a b c => b ≤ a ∧ a ≤ c) = J :=
      triInt_swap_ab hM (fun a b c => a ≤ b ∧ b ≤ c) hm1
    have h3 : triInt M (fun a b c => a ≤ c ∧ c ≤ b) = J :=
      triInt_swap_bc M (fun a b c => a ≤ b ∧ b ≤ c)
    have h4 : triInt M (fun a b c => c ≤ a ∧ a ≤ b) = J :=
      (triInt_swap_bc M (fun a b c => b ≤ a ∧ a ≤ c)).trans h2
    have h5 : triInt M (fun a b c => b ≤ c ∧ c ≤ a) = J :=
      (triInt_swap_ab hM (fun a b c => a ≤ c ∧ c ≤ b) hm3).trans h3
    have h6 : triInt M (fun a b c => c ≤ b ∧ b ≤ a) = J :=
      (triInt_swap_bc M (fun a b c => b ≤ c ∧ c ≤ a)).trans h5
    have htri_int : ∀ (P : ℝ → ℝ → ℝ → Prop),
        MeasurableSet {p : ℝ × ℝ | P p.1 p.2 (1 - p.1 - p.2)} →
        IntegrableOn (fun a => ∫ b in Set.Ioc (0 : ℝ) (1 - a),
          if P a b (1 - a - b) then capG M a b (1 - a - b) else 0) (Set.Ioc (0 : ℝ) 1) volume := by
      intro P hP
      have hmeas : Measurable (fun p : ℝ × ℝ =>
          if p.2 ≤ 1 - p.1 then
            (if P p.1 p.2 (1 - p.1 - p.2) then capG M p.1 p.2 (1 - p.1 - p.2) else 0)
          else 0) :=
        Measurable.ite (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
          (Measurable.ite hP
            (measurable_capG_comp M measurable_fst measurable_snd
              ((measurable_const.sub measurable_fst).sub measurable_snd))
            measurable_const)
          measurable_const
      have h1 : IntegrableOn (fun a => ∫ b in Set.Ioc (0 : ℝ) 1,
            if b ≤ 1 - a then
              (if P a b (1 - a - b) then capG M a b (1 - a - b) else 0)
            else 0) (Set.Ioc (0 : ℝ) 1) volume :=
        (integrable_of_bound_const hmeas
          (fun p => by split_ifs; exact capG_nonneg hM _ _ _; all_goals exact le_rfl)
          (fun p => by split_ifs; exact capG_le _ _ _ _; all_goals exact hM) :
          Integrable _ ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
            (volume.restrict (Set.Ioc (0 : ℝ) 1)))).integral_prod_left
      refine h1.congr_fun (fun a ha => ?_) measurableSet_Ioc
      have hPa : MeasurableSet {b : ℝ | P a b (1 - a - b)} :=
        hP.preimage (continuous_const.prodMk continuous_id).measurable
      have hintb : IntegrableOn
          (fun b => if P a b (1 - a - b) then capG M a b (1 - a - b) else 0)
          (Set.Ioc (0 : ℝ) 1) volume :=
        integrable_of_bound_const
          (Measurable.ite hPa
            (measurable_capG_comp M measurable_const measurable_id
              (measurable_const.sub measurable_id))
            measurable_const)
          (fun b => by split_ifs; exact capG_nonneg hM _ _ _; exact le_rfl)
          (fun b => by split_ifs; exact capG_le _ _ _ _; exact hM)
      exact integral_Ioc_ite_le (by linarith [ha.2]) (by linarith [ha.1]) hintb
    have htri_all : IntegrableOn
        (fun a => ∫ b in Set.Ioc (0 : ℝ) (1 - a), capG M a b (1 - a - b))
        (Set.Ioc (0 : ℝ) 1) volume := by
      have := htri_int (fun _ _ _ => True) MeasurableSet.univ
      simpa using this
    let piece : (ℝ → ℝ → ℝ → Prop) → ℝ → ℝ → ℝ := fun P a b =>
      if P a b (1 - a - b) then capG M a b (1 - a - b) else 0
    have hinner_le : ∀ a ∈ Set.Ioc (0 : ℝ) 1,
        (∫ b in Set.Ioc (0 : ℝ) (1 - a), capG M a b (1 - a - b)) ≤
        (∫ b in Set.Ioc (0 : ℝ) (1 - a), piece (fun a b c => a ≤ b ∧ b ≤ c) a b) +
        (∫ b in Set.Ioc (0 : ℝ) (1 - a), piece (fun a b c => b ≤ a ∧ a ≤ c) a b) +
        (∫ b in Set.Ioc (0 : ℝ) (1 - a), piece (fun a b c => a ≤ c ∧ c ≤ b) a b) +
        (∫ b in Set.Ioc (0 : ℝ) (1 - a), piece (fun a b c => c ≤ a ∧ a ≤ b) a b) +
        (∫ b in Set.Ioc (0 : ℝ) (1 - a), piece (fun a b c => b ≤ c ∧ c ≤ a) a b) +
        (∫ b in Set.Ioc (0 : ℝ) (1 - a), piece (fun a b c => c ≤ b ∧ b ≤ a) a b) := by
      intro a _
      haveI := isFiniteMeasure_Ioc (0 : ℝ) (1 - a)
      have hi : ∀ (P : ℝ → ℝ → ℝ → Prop),
          MeasurableSet {p : ℝ × ℝ | P p.1 p.2 (1 - p.1 - p.2)} →
          IntegrableOn (fun b => piece P a b)
            (Set.Ioc (0 : ℝ) (1 - a)) volume := fun P hP =>
        integrable_of_bound_const
          (Measurable.ite (hP.preimage (continuous_const.prodMk continuous_id).measurable)
            (measurable_capG_comp M measurable_const measurable_id
              (measurable_const.sub measurable_id))
            measurable_const)
          (fun b => by dsimp only [piece]; split_ifs; exact capG_nonneg hM _ _ _; exact le_rfl)
          (fun b => by dsimp only [piece]; split_ifs; exact capG_le _ _ _ _; exact hM)
      have hi0 : IntegrableOn (fun b => capG M a b (1 - a - b)) (Set.Ioc (0 : ℝ) (1 - a)) volume :=
        integrable_of_bound_const
          (measurable_capG_comp M measurable_const measurable_id (measurable_const.sub measurable_id))
          (fun _ => capG_nonneg hM _ _ _) (fun _ => capG_le _ _ _ _)
      refine setIntegral_le_sum_six measurableSet_Ioc hi0
        (hi (fun a b c => a ≤ b ∧ b ≤ c) hm1)
        (hi (fun a b c => b ≤ a ∧ a ≤ c) hm2)
        (hi (fun a b c => a ≤ c ∧ c ≤ b) hm3)
        (hi (fun a b c => c ≤ a ∧ a ≤ b) hm4)
        (hi (fun a b c => b ≤ c ∧ c ≤ a) hm5)
        (hi (fun a b c => c ≤ b ∧ b ≤ a) hm6) fun b _ => ?_
      dsimp only [piece]
      refine le_sum_six_ite (capG_nonneg hM _ _ _) ?_
      set c := 1 - a - b
      rcases le_total a b with hab | hba
      · rcases le_total b c with hbc | hcb
        · exact Or.inl ⟨hab, hbc⟩
        · rcases le_total a c with hac | hca
          · exact Or.inr (Or.inr (Or.inl ⟨hac, hcb⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hca, hab⟩)))
      · rcases le_total a c with hac | hca
        · exact Or.inr (Or.inl ⟨hba, hac⟩)
        · rcases le_total b c with hbc | hcb
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbc, hca⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hcb, hba⟩))))
    have h6le : (∫ a in Set.Ioc (0 : ℝ) 1, ∫ b in Set.Ioc (0 : ℝ) (1 - a), capG M a b (1 - a - b)) ≤
        6 * J := by
      have hmono := setIntegral_le_sum_six measurableSet_Ioc htri_all
        (htri_int (fun a b c => a ≤ b ∧ b ≤ c) hm1)
        (htri_int (fun a b c => b ≤ a ∧ a ≤ c) hm2)
        (htri_int (fun a b c => a ≤ c ∧ c ≤ b) hm3)
        (htri_int (fun a b c => c ≤ a ∧ a ≤ b) hm4)
        (htri_int (fun a b c => b ≤ c ∧ c ≤ a) hm5)
        (htri_int (fun a b c => c ≤ b ∧ b ≤ a) hm6)
        hinner_le
      change _ ≤ J + triInt M (fun a b c => b ≤ a ∧ a ≤ c) +
        triInt M (fun a b c => a ≤ c ∧ c ≤ b) +
        triInt M (fun a b c => c ≤ a ∧ a ≤ b) +
        triInt M (fun a b c => b ≤ c ∧ c ≤ a) +
        triInt M (fun a b c => c ≤ b ∧ b ≤ a) at hmono
      rw [h2, h3, h4, h5, h6] at hmono
      linarith
    linarith
  -- Step 6: Parametrize the ordered triangle by (r, ξ) ∈ (0, 1]²
  open Classical in
  have hstep6 : 12 * triInt M (fun b a c => b ≤ a ∧ a ≤ c) =
      ∫ r in Set.Ioc (0 : ℝ) 1, ∫ ξ in Set.Ioc (0 : ℝ) 1,
        2 * r * capG M (r * ξ / 3) (r * (3 - ξ) / 6) (r * (3 + ξ) / 6) := by
    have hJ1 : triInt M (fun b a c => b ≤ a ∧ a ≤ c) =
        ∫ b in Set.Ioc (0 : ℝ) (1 / 3 : ℝ),
          ∫ a in Set.Ioc b ((1 - b) / 2), capG M b a (1 - b - a) := by
      have hite : triInt M (fun b a c => b ≤ a ∧ a ≤ c) =
          ∫ b in Set.Ioc (0 : ℝ) 1, ∫ a in Set.Ioc (0 : ℝ) (1 - b),
            if b ≤ a ∧ a ≤ 1 - b - a then capG M b a (1 - b - a) else 0 := by
        unfold triInt
        refine setIntegral_congr_fun measurableSet_Ioc fun b _ => ?_
        refine setIntegral_congr_fun measurableSet_Ioc fun a _ => ?_
        dsimp only
        by_cases h : b ≤ a ∧ a ≤ 1 - b - a <;> simp [h]
      rw [hite]
      have hmeas_ba : Measurable (fun p : ℝ × ℝ =>
          if p.2 ≤ 1 - p.1 then
            (if p.1 ≤ p.2 ∧ p.2 ≤ 1 - p.1 - p.2 then capG M p.1 p.2 (1 - p.1 - p.2) else 0)
          else 0) :=
        Measurable.ite (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
          (Measurable.ite
            ((measurableSet_le measurable_fst measurable_snd).inter
              (measurableSet_le measurable_snd
                ((measurable_const.sub measurable_fst).sub measurable_snd)))
            (measurable_capG_comp M measurable_fst measurable_snd
              ((measurable_const.sub measurable_fst).sub measurable_snd))
            measurable_const)
          measurable_const
      have houter_int : IntegrableOn
          (fun b => ∫ a in Set.Ioc (0 : ℝ) (1 - b),
            if b ≤ a ∧ a ≤ 1 - b - a then capG M b a (1 - b - a) else 0)
          (Set.Ioc (0 : ℝ) 1) volume := by
        have h1 : IntegrableOn (fun b => ∫ a in Set.Ioc (0 : ℝ) 1,
            if a ≤ 1 - b then
              (if b ≤ a ∧ a ≤ 1 - b - a then capG M b a (1 - b - a) else 0)
            else 0) (Set.Ioc (0 : ℝ) 1) volume :=
          (integrable_of_bound_const hmeas_ba
            (fun p => by split_ifs; exact capG_nonneg hM _ _ _; all_goals exact le_rfl)
            (fun p => by split_ifs; exact capG_le _ _ _ _; all_goals exact hM) :
            Integrable _ ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
              (volume.restrict (Set.Ioc (0 : ℝ) 1)))).integral_prod_left
        refine h1.congr_fun (fun b hb => ?_) measurableSet_Ioc
        have hinta : IntegrableOn
            (fun a => if b ≤ a ∧ a ≤ 1 - b - a then capG M b a (1 - b - a) else 0)
            (Set.Ioc (0 : ℝ) 1) volume :=
          integrable_of_bound_const
            (Measurable.ite
              ((measurableSet_le measurable_const measurable_id).inter
                (measurableSet_le measurable_id (measurable_const.sub measurable_id)))
              (measurable_capG_comp M measurable_const measurable_id
                (measurable_const.sub measurable_id))
              measurable_const)
            (fun a => by split_ifs; exact capG_nonneg hM _ _ _; exact le_rfl)
            (fun a => by split_ifs; exact capG_le _ _ _ _; exact hM)
        exact integral_Ioc_ite_le (by linarith [hb.2]) (by linarith [hb.1]) hinta
      have hcut : (∫ b in Set.Ioc (0 : ℝ) 1, ∫ a in Set.Ioc (0 : ℝ) (1 - b),
            if b ≤ a ∧ a ≤ 1 - b - a then capG M b a (1 - b - a) else 0) =
          ∫ b in Set.Ioc (0 : ℝ) (1 / 3 : ℝ), ∫ a in Set.Ioc (0 : ℝ) (1 - b),
            if b ≤ a ∧ a ≤ 1 - b - a then capG M b a (1 - b - a) else 0 := by
        rw [← integral_Ioc_ite_le (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)
          houter_int]
        refine setIntegral_congr_fun measurableSet_Ioc fun b _ => ?_
        by_cases hb : b ≤ 1 / 3
        · rw [if_pos hb]
        · rw [if_neg hb]
          have hzero : ∀ a : ℝ, ¬(b ≤ a ∧ a ≤ 1 - b - a) := fun a ⟨h1, h2⟩ => by linarith
          simp [hzero]
      rw [hcut]
      refine setIntegral_congr_fun measurableSet_Ioc fun b hb => ?_
      haveI := isFiniteMeasure_Ioc (0 : ℝ) (1 - b)
      have hinta : IntegrableOn (fun a => capG M b a (1 - b - a))
          (Set.Ioc (0 : ℝ) (1 - b)) volume :=
        integrable_of_bound_const
          (measurable_capG_comp M measurable_const measurable_id (measurable_const.sub measurable_id))
          (fun _ => capG_nonneg hM _ _ _) (fun _ => capG_le _ _ _ _)
      have hcond : ∀ᵐ a ∂volume, a ∈ Set.Ioc (0 : ℝ) (1 - b) →
          (if b ≤ a ∧ a ≤ 1 - b - a then capG M b a (1 - b - a) else 0) =
          (if a ≤ (1 - b) / 2 then (if b < a then capG M b a (1 - b - a) else 0) else 0) := by
        filter_upwards [ae_ne_volume b] with a hne _
        by_cases h1 : a ≤ (1 - b) / 2
        · have h1' : a ≤ 1 - b - a := by linarith
          by_cases h2 : b < a
          · simp [h1, h1', h2, h2.le]
          · have h2' : ¬ b ≤ a := fun h => h2 (lt_of_le_of_ne h hne.symm)
            simp [h1, h2, h2']
        · have h1' : ¬ a ≤ 1 - b - a := by linarith
          simp [h1, h1']
      rw [setIntegral_congr_ae measurableSet_Ioc hcond]
      have hint_gt : IntegrableOn (fun a => if b < a then capG M b a (1 - b - a) else 0)
          (Set.Ioc (0 : ℝ) (1 - b)) volume :=
        integrable_of_bound_const
          (Measurable.ite (measurableSet_lt measurable_const measurable_id)
            (measurable_capG_comp M measurable_const measurable_id
              (measurable_const.sub measurable_id))
            measurable_const)
          (fun a => by split_ifs; exact capG_nonneg hM _ _ _; exact le_rfl)
          (fun a => by split_ifs; exact capG_le _ _ _ _; exact hM)
      rw [integral_Ioc_ite_le (by linarith [hb.2]) (by linarith [hb.2]) hint_gt,
        integral_Ioc_ite_gt hb.1.le (by linarith [hb.2])
          (hinta.mono_set (Set.Ioc_subset_Ioc_right (by linarith [hb.2])))]
    have hJ2 : triInt M (fun b a c => b ≤ a ∧ a ≤ c) =
        (1 / 2 : ℝ) * ∫ b in Set.Ioc (0 : ℝ) (1 / 3 : ℝ),
          ∫ r in Set.Ioc (0 : ℝ) 1,
            if 3 * b < r then capG M b ((r - b) / 2) (1 - (r + b) / 2) else 0 := by
      rw [hJ1, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun b hb => ?_
      have hsub1 : (∫ a in b..((1 - b) / 2), capG M b a (1 - b - a)) =
          (1 / 2 : ℝ) * ∫ r in (3 * b)..1, capG M b ((r - b) / 2) (1 - (r + b) / 2) := by
        set F1 : ℝ → ℝ := fun t => capG M b (t / 2) (1 - (t + 2 * b) / 2)
        have h1 : (∫ a in b..((1 - b) / 2), capG M b a (1 - b - a)) =
            (2 : ℝ)⁻¹ * ∫ t in (2 * b)..(2 * ((1 - b) / 2)), F1 t := by
          have h0 := intervalIntegral_comp_mul_left_real (a := b) (b := (1 - b) / 2)
            (by norm_num : (2 : ℝ) ≠ 0) F1
          rw [← h0]
          refine intervalIntegral.integral_congr fun a _ => ?_
          simp only [F1]
          rw [show (2 * a) / 2 = a by ring, show 1 - (2 * a + 2 * b) / 2 = 1 - b - a by ring]
        set F2 : ℝ → ℝ := fun r => capG M b ((r - b) / 2) (1 - (r + b) / 2)
        have h2 : (∫ t in (2 * b)..(2 * ((1 - b) / 2)), F1 t) =
            ∫ r in (3 * b)..1, F2 r := by
          have hcongr : (∫ t in (2 * b)..(2 * ((1 - b) / 2)), F1 t) =
              ∫ t in (2 * b)..(2 * ((1 - b) / 2)), F2 (t + b) := by
            refine intervalIntegral.integral_congr fun t _ => ?_
            simp only [F1, F2]
            rw [show (t + b - b) / 2 = t / 2 by ring,
              show 1 - (t + b + b) / 2 = 1 - (t + 2 * b) / 2 by ring]
          rw [hcongr, intervalIntegral.integral_comp_add_right,
            show 2 * b + b = 3 * b by ring, show 2 * ((1 - b) / 2) + b = 1 by ring]
        rw [h1, h2]
        ring
      rw [← intervalIntegral.integral_of_le (by linarith [hb.2]), hsub1,
        intervalIntegral.integral_of_le (by linarith [hb.2])]
      congr 1
      have hintr : IntegrableOn (fun r => capG M b ((r - b) / 2) (1 - (r + b) / 2))
          (Set.Ioc (0 : ℝ) 1) volume :=
        integrable_of_bound_const
          (measurable_capG_comp M measurable_const
            ((measurable_id.sub measurable_const).div_const 2)
            (measurable_const.sub ((measurable_id.add measurable_const).div_const 2)))
          (fun _ => capG_nonneg hM _ _ _) (fun _ => capG_le _ _ _ _)
      exact (integral_Ioc_ite_gt (by linarith [hb.1]) (by linarith [hb.2]) hintr).symm
    have hmeas_br : Measurable (fun p : ℝ × ℝ =>
        if 3 * p.1 < p.2 then capG M p.1 ((p.2 - p.1) / 2) (1 - (p.2 + p.1) / 2) else 0) :=
      Measurable.ite (measurableSet_lt (measurable_const.mul measurable_fst) measurable_snd)
        (measurable_capG_comp M measurable_fst
          ((measurable_snd.sub measurable_fst).div_const 2)
          (measurable_const.sub ((measurable_snd.add measurable_fst).div_const 2)))
        measurable_const
    have hint_br : Integrable (fun p : ℝ × ℝ =>
        if 3 * p.1 < p.2 then capG M p.1 ((p.2 - p.1) / 2) (1 - (p.2 + p.1) / 2) else 0)
        ((volume.restrict (Set.Ioc (0 : ℝ) (1 / 3 : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
      integrable_of_bound_const hmeas_br
        (fun p => by split_ifs; exact capG_nonneg hM _ _ _; exact le_rfl)
        (fun p => by split_ifs; exact capG_le _ _ _ _; exact hM)
    rw [hJ2, integral_integral_swap hint_br, ← mul_assoc, show (12 : ℝ) * (1 / 2) = 6 by norm_num,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hintb : IntegrableOn (fun b => capG M b ((r - b) / 2) (1 - (r + b) / 2))
        (Set.Ioc (0 : ℝ) (1 / 3 : ℝ)) volume :=
      integrable_of_bound_const
        (measurable_capG_comp M measurable_id
          ((measurable_const.sub measurable_id).div_const 2)
          (measurable_const.sub ((measurable_const.add measurable_id).div_const 2)))
        (fun _ => capG_nonneg hM _ _ _) (fun _ => capG_le _ _ _ _)
    have hlt_iff : ∀ b : ℝ, (3 * b < r) ↔ (b < r / 3) := fun b => by constructor <;> intro h <;> linarith
    simp_rw [hlt_iff]
    rw [integral_Ioc_ite_lt_eq_le,
      integral_Ioc_ite_le (by linarith [hr.1]) (by linarith [hr.2]) hintb,
      ← intervalIntegral.integral_of_le (by linarith [hr.1])]
    have hr3_ne : (r / 3 : ℝ) ≠ 0 := by linarith [hr.1]
    set F3 : ℝ → ℝ := fun b => capG M b ((r - b) / 2) (1 - (r + b) / 2)
    have hscale := intervalIntegral_comp_mul_left_real (a := 0) (b := 1) hr3_ne F3
    rw [mul_zero, mul_one] at hscale
    have hscale' : (∫ b in (0 : ℝ)..(r / 3), capG M b ((r - b) / 2) (1 - (r + b) / 2)) =
        (r / 3) * ∫ ξ in (0 : ℝ)..1,
          capG M (r * ξ / 3) (r * (3 - ξ) / 6) (r * (3 + ξ) / 6) := by
      have h1 : (r / 3) * (∫ ξ in (0 : ℝ)..1, F3 ((r / 3) * ξ)) =
          (r / 3) * ((r / 3)⁻¹ * ∫ b in (0 : ℝ)..(r / 3), F3 b) :=
        congr_arg ((r / 3) * ·) hscale
      rw [← mul_assoc, mul_inv_cancel₀ hr3_ne, one_mul] at h1
      change (∫ b in (0 : ℝ)..(r / 3), F3 b) = _
      rw [← h1]
      congr 1
      refine intervalIntegral.integral_congr fun ξ _ => ?_
      simp only [F3]
      rw [show r / 3 * ξ = r * ξ / 3 by ring,
        show (r - r * ξ / 3) / 2 = r * (3 - ξ) / 6 by ring,
        show 1 - (r + r * ξ / 3) / 2 = 1 - r * (3 + ξ) / 6 by ring,
        capG_one_sub_c]
    rw [hscale', ← mul_assoc, show (6 : ℝ) * (r / 3) = 2 * r by ring,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← integral_const_mul]
  -- Step 7: Pointwise bound by polyP and exact polynomial integration
  refine hstep5.trans ?_
  rw [hstep6]
  have hmeas_lhs : Measurable (fun p : ℝ × ℝ =>
      2 * p.1 * capG M (p.1 * p.2 / 3) (p.1 * (3 - p.2) / 6) (p.1 * (3 + p.2) / 6)) :=
    (measurable_const.mul measurable_fst).mul
      (measurable_capG_comp M
        ((measurable_fst.mul measurable_snd).div_const 3)
        ((measurable_fst.mul (measurable_const.sub measurable_snd)).div_const 6)
        ((measurable_fst.mul (measurable_const.add measurable_snd)).div_const 6))
  have hint_lhs_prod : Integrable (fun p : ℝ × ℝ =>
      2 * p.1 * capG M (p.1 * p.2 / 3) (p.1 * (3 - p.2) / 6) (p.1 * (3 + p.2) / 6))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine (integrable_const (2 * M)).mono' hmeas_lhs.aestronglyMeasurable ?_
    rw [← volume_restrict_prod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have h0g : 0 ≤ capG M (p.1 * p.2 / 3) (p.1 * (3 - p.2) / 6) (p.1 * (3 + p.2) / 6) :=
      capG_nonneg hM _ _ _
    have h0 : 0 ≤ 2 * p.1 * capG M (p.1 * p.2 / 3) (p.1 * (3 - p.2) / 6) (p.1 * (3 + p.2) / 6) :=
      mul_nonneg (by linarith [hp.1.1]) h0g
    rw [Real.norm_of_nonneg h0]
    have h1 : capG M (p.1 * p.2 / 3) (p.1 * (3 - p.2) / 6) (p.1 * (3 + p.2) / 6) ≤ M := capG_le _ _ _ _
    nlinarith only [hp.1.1, hp.1.2, h1, hM, h0g]
  have hint_rhs_prod : Integrable (fun p : ℝ × ℝ => polyP (p.1 ^ 2) (p.2 ^ 2))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have hc : Continuous (fun p : ℝ × ℝ => polyP (p.1 ^ 2) (p.2 ^ 2)) := by
      unfold polyP
      fun_prop
    refine (integrable_const (4 : ℝ)).mono' hc.measurable.aestronglyMeasurable ?_
    rw [← volume_restrict_prod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hu0 : 0 ≤ p.1 ^ 2 := sq_nonneg p.1
    have hu1 : p.1 ^ 2 ≤ 1 := by nlinarith only [hp.1.1, hp.1.2]
    have hv0 : 0 ≤ p.2 ^ 2 := sq_nonneg p.2
    have hv1 : p.2 ^ 2 ≤ 1 := by nlinarith only [hp.2.1, hp.2.2]
    have hP0 : 0 ≤ polyP (p.1 ^ 2) (p.2 ^ 2) := by
      unfold polyP
      nlinarith only [hu0, hu1, hv0, hv1]
    rw [Real.norm_of_nonneg hP0]
    unfold polyP
    nlinarith only [hu0, hu1, hv0, hv1]
  have hmono :
      (∫ r in Set.Ioc (0 : ℝ) 1, ∫ ξ in Set.Ioc (0 : ℝ) 1,
        2 * r * capG M (r * ξ / 3) (r * (3 - ξ) / 6) (r * (3 + ξ) / 6)) ≤
      ∫ r in Set.Ioc (0 : ℝ) 1, ∫ ξ in Set.Ioc (0 : ℝ) 1, polyP (r ^ 2) (ξ ^ 2) := by
    refine setIntegral_mono_on hint_lhs_prod.integral_prod_left hint_rhs_prod.integral_prod_left
      measurableSet_Ioc fun r hr => ?_
    have hint_l : IntegrableOn
        (fun ξ => 2 * r * capG M (r * ξ / 3) (r * (3 - ξ) / 6) (r * (3 + ξ) / 6))
        (Set.Ioc (0 : ℝ) 1) volume :=
      integrable_of_bound_const
        (hmeas_lhs.comp (continuous_const.prodMk continuous_id).measurable)
        (fun _ => mul_nonneg (by linarith [hr.1]) (capG_nonneg hM _ _ _))
        (fun _ => mul_le_mul_of_nonneg_left (capG_le _ _ _ _) (by linarith [hr.1]))
    have hint_r : IntegrableOn (fun ξ => polyP (r ^ 2) (ξ ^ 2)) (Set.Ioc (0 : ℝ) 1) volume := by
      have hc : Continuous (fun ξ : ℝ => polyP (r ^ 2) (ξ ^ 2)) := by
        unfold polyP
        fun_prop
      exact (hc.intervalIntegrable (0 : ℝ) 1).1
    refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun ξ hξ => ?_
    exact two_mul_r_capG_le_polyP M hr.1 hr.2 hξ.1.le hξ.2
  refine hmono.trans ?_
  simp_rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact le_of_eq integral_polyP

private lemma lintegral_capIntegrand_le :
    ∫⁻ k, ENNReal.ofReal (capIntegrand k) ∂bzMeasure ≤ ENNReal.ofReal (116 / 75) := by
  have hsup : (fun k => ENNReal.ofReal (capIntegrand k)) =
      fun k => ⨆ n : ℕ, ENNReal.ofReal (min (n : ℝ) (capIntegrand k)) := by
    ext k
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_ge (capIntegrand k)
      calc
        ENNReal.ofReal (capIntegrand k)
          = ENNReal.ofReal (min (n : ℝ) (capIntegrand k)) := by rw [min_eq_right hn]
        _ ≤ ⨆ m : ℕ, ENNReal.ofReal (min (m : ℝ) (capIntegrand k)) :=
            le_iSup (fun m : ℕ => ENNReal.ofReal (min (m : ℝ) (capIntegrand k))) n
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_right _ _)
  rw [hsup, lintegral_iSup]
  · refine iSup_le fun n => ?_
    haveI := isFiniteMeasure_bzMeasure
    have hint : Integrable (fun k => min (n : ℝ) (capIntegrand k)) bzMeasure :=
      integrable_of_bound_const (measurable_const.min measurable_capIntegrand)
        (fun k => le_min (Nat.cast_nonneg n) (capIntegrand_nonneg k))
        (fun k => min_le_left _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun k => le_min (Nat.cast_nonneg n) (capIntegrand_nonneg k))]
    exact ENNReal.ofReal_le_ofReal (integral_cap_trunc_le (Nat.cast_nonneg n))
  · intro n
    exact ENNReal.measurable_ofReal.comp (measurable_const.min measurable_capIntegrand)
  · intro m n hmn k
    exact ENNReal.ofReal_le_ofReal
      (le_min (le_trans (min_le_left _ _) (Nat.cast_le.mpr hmn)) (min_le_right _ _))

theorem integrable_constantCap :
    Integrable (fun k => (Real.sqrt (1 - bandY true k ^ 2))⁻¹) bzMeasure := by
  change Integrable capIntegrand bzMeasure
  refine ⟨measurable_capIntegrand.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall capIntegrand_nonneg)]
  exact lt_of_le_of_lt lintegral_capIntegrand_le ENNReal.ofReal_lt_top

theorem constantCapIntegral_lt : constantCapIntegral < 31 / 20 := by
  unfold constantCapIntegral
  change (∫ k, capIntegrand k ∂bzMeasure) < 31 / 20
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall capIntegrand_nonneg)
    measurable_capIntegrand.aestronglyMeasurable]
  have hle : (∫⁻ k, ENNReal.ofReal (capIntegrand k) ∂bzMeasure).toReal ≤ 116 / 75 := by
    calc
      (∫⁻ k, ENNReal.ofReal (capIntegrand k) ∂bzMeasure).toReal
        ≤ (ENNReal.ofReal (116 / 75)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top lintegral_capIntegrand_le
      _ = 116 / 75 := ENNReal.toReal_ofReal (by norm_num)
  linarith

end HoneycombXXZ
