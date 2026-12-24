-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StatementsA

/-!
# Theorem 4.1(1): the third-order Stieltjes cap
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace HoneycombXXZ

theorem statement41Part1 : Statement41Part1 := by
  intro ξ₁ ξ₂ hξ₁ hξ₂ σ p α₁ α₃ α₅
  have hσ : 0 < σ := add_pos hξ₁ hξ₂
  have hp : 0 < p := mul_pos hξ₁ hξ₂
  have hlam : 0 < j3Lambda ξ₁ ξ₂ := by
    unfold j3Lambda
    positivity
  have hpoly : ∀ x : ℝ,
      j3Poly ξ₁ ξ₂ x = j3Lambda ξ₁ ξ₂ - x + α₁ * x ^ 2 + α₃ * x ^ 4 + α₅ * x ^ 6 := by
    intro x
    dsimp only [j3Poly, j3Lambda, α₁, α₃, α₅, σ, p]
    field_simp
    ring
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ j3Poly ξ₁ ξ₂ x ∧
      j3Lambda ξ₁ ξ₂ * (1 - x * ((σ - x) / p)) ^ 2 ≤ j3Poly ξ₁ ξ₂ x := by
    intro x hx
    refine ⟨?_, ?_⟩
    · unfold j3Poly
      positivity
    · rw [← sub_nonneg]
      have hdiff : j3Poly ξ₁ ξ₂ x - j3Lambda ξ₁ ξ₂ * (1 - x * ((σ - x) / p)) ^ 2 =
          (x - ξ₁) ^ 2 * (x - ξ₂) ^ 2 * (x ^ 2 + 2 * (ξ₁ + ξ₂) * x) /
            (2 * (ξ₁ * ξ₂) * (ξ₁ + ξ₂) ^ 3) := by
        dsimp only [j3Poly, j3Lambda, σ, p]
        field_simp
        ring
      rw [hdiff]
      positivity
  refine ⟨hlam, hpoly, hnonneg, ?_⟩
  intro μ A hfin hneg hinv hA h5
  haveI : IsFiniteMeasure μ := hfin
  have hzero : μ {0} = 0 := by
    by_contra h0
    have hle : ∫⁻ E, ({0} : Set ℝ).indicator (fun _ => (⊤ : ENNReal)) E ∂μ ≤
        ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ := by
      refine lintegral_mono fun E => ?_
      by_cases hE : E = 0
      · subst hE; simp
      · simp [hE]
    rw [lintegral_indicator_const (measurableSet_singleton (0 : ℝ)), ENNReal.top_mul h0] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp (hle.trans hinv))
  have hae_pos : ∀ᵐ E ∂μ, 0 < E := by
    rw [ae_iff]
    have hsub : {E : ℝ | ¬ 0 < E} ⊆ Set.Iio 0 ∪ {0} := by
      intro E hE
      simp only [Set.mem_setOf_eq, not_lt, le_iff_lt_or_eq] at hE
      exact hE
    exact measure_mono_null hsub (measure_union_null hneg hzero)
  have hae_inv_nonneg : 0 ≤ᵐ[μ] fun E : ℝ => E⁻¹ :=
    hae_pos.mono fun E hE => inv_nonneg.mpr hE.le
  have hlinv_eq : ∫⁻ E, ENNReal.ofReal E⁻¹ ∂μ = ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ :=
    lintegral_congr_ae (hae_pos.mono fun E hE => ENNReal.ofReal_inv_of_pos hE)
  have hinv_lt_top : ∫⁻ E, ENNReal.ofReal E⁻¹ ∂μ < ⊤ := by
    rw [hlinv_eq]
    exact lt_of_le_of_lt hinv ENNReal.ofReal_lt_top
  have hint_inv : Integrable (fun E : ℝ => E⁻¹) μ :=
    ⟨measurable_id.inv.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hae_inv_nonneg).mpr hinv_lt_top⟩
  have hint_inv_le : ∫ E, E⁻¹ ∂μ ≤ A := by
    rw [integral_eq_lintegral_of_nonneg_ae hae_inv_nonneg measurable_id.inv.aestronglyMeasurable,
      hlinv_eq]
    calc ENNReal.toReal (∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ)
        ≤ ENNReal.toReal (ENNReal.ofReal A) := ENNReal.toReal_mono ENNReal.ofReal_ne_top hinv
      _ = A := ENNReal.toReal_ofReal hA
  have hbound : ∀ a : ℝ, 0 ≤ a → a ≤ 1 + a ^ 5 ∧ a ^ 3 ≤ 1 + a ^ 5 := by
    intro a ha
    rcases le_total a 1 with h | h
    · have h1a : 0 ≤ 1 - a := sub_nonneg.mpr h
      have h2 : a ^ 2 ≤ a := by nlinarith
      have h3 : a ^ 3 ≤ a ^ 2 := by
        have : a ^ 2 - a ^ 3 = a ^ 2 * (1 - a) := by ring
        have : 0 ≤ a ^ 2 * (1 - a) := by positivity
        linarith
      have h5' : 0 ≤ a ^ 5 := by positivity
      exact ⟨by linarith, by linarith⟩
    · have ha1 : 0 ≤ a - 1 := sub_nonneg.mpr h
      have h2 : a ≤ a ^ 2 := by nlinarith
      have h3 : a ^ 2 ≤ a ^ 3 := by
        have : a ^ 3 - a ^ 2 = a ^ 2 * (a - 1) := by ring
        have : 0 ≤ a ^ 2 * (a - 1) := by positivity
        linarith
      have h5' : a ^ 3 ≤ a ^ 5 := by
        have : a ^ 5 - a ^ 3 = a ^ 3 * (a - 1) * (a + 1) := by ring
        have : 0 ≤ a ^ 3 * (a - 1) * (a + 1) := by positivity
        linarith
      exact ⟨by linarith, by linarith⟩
  have hdom : Integrable (fun E : ℝ => (1 : ℝ) + ‖E ^ 5‖) μ :=
    (integrable_const (1 : ℝ)).add h5.norm
  have hint_1 : Integrable (fun E : ℝ => E) μ := by
    refine hdom.mono' measurable_id.aestronglyMeasurable (Filter.Eventually.of_forall fun E => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    exact (hbound |E| (abs_nonneg E)).1
  have hint_3 : Integrable (fun E : ℝ => E ^ 3) μ := by
    refine hdom.mono' (continuous_pow 3).measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun E => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
    exact (hbound |E| (abs_nonneg E)).2
  have hpt : (fun _ : ℝ => (1 : ℝ)) ≤ᵐ[μ]
      fun E : ℝ => j3Lambda ξ₁ ξ₂ * E⁻¹ + α₁ * E + α₃ * E ^ 3 + α₅ * E ^ 5 := by
    filter_upwards [hae_pos] with E hE
    have hP := (hnonneg E hE.le).1
    rw [hpoly E] at hP
    have hdiv : 0 ≤ (j3Lambda ξ₁ ξ₂ - E + α₁ * E ^ 2 + α₃ * E ^ 4 + α₅ * E ^ 6) / E :=
      div_nonneg hP hE.le
    have heq : (j3Lambda ξ₁ ξ₂ - E + α₁ * E ^ 2 + α₃ * E ^ 4 + α₅ * E ^ 6) / E =
        j3Lambda ξ₁ ξ₂ * E⁻¹ + α₁ * E + α₃ * E ^ 3 + α₅ * E ^ 5 - 1 := by
      field_simp
      ring
    linarith
  have h_inv_c : Integrable (fun E : ℝ => j3Lambda ξ₁ ξ₂ * E⁻¹) μ := hint_inv.const_mul _
  have h_1_c : Integrable (fun E : ℝ => α₁ * E) μ := hint_1.const_mul _
  have h_3_c : Integrable (fun E : ℝ => α₃ * E ^ 3) μ := hint_3.const_mul _
  have h_5_c : Integrable (fun E : ℝ => α₅ * E ^ 5) μ := h5.const_mul _
  have h_01 : Integrable (fun E : ℝ => j3Lambda ξ₁ ξ₂ * E⁻¹ + α₁ * E) μ := h_inv_c.add h_1_c
  have h_013 : Integrable (fun E : ℝ => j3Lambda ξ₁ ξ₂ * E⁻¹ + α₁ * E + α₃ * E ^ 3) μ :=
    h_01.add h_3_c
  have hrhs_int : Integrable
      (fun E : ℝ => j3Lambda ξ₁ ξ₂ * E⁻¹ + α₁ * E + α₃ * E ^ 3 + α₅ * E ^ 5) μ :=
    h_013.add h_5_c
  have hint_le := integral_mono_ae (integrable_const (1 : ℝ)) hrhs_int hpt
  rw [integral_const, smul_eq_mul, mul_one] at hint_le
  have hrhs_eq : ∫ E, (j3Lambda ξ₁ ξ₂ * E⁻¹ + α₁ * E + α₃ * E ^ 3 + α₅ * E ^ 5) ∂μ =
      j3Lambda ξ₁ ξ₂ * ∫ E, E⁻¹ ∂μ + α₁ * ∫ E, E ∂μ + α₃ * ∫ E, E ^ 3 ∂μ +
        α₅ * ∫ E, E ^ 5 ∂μ := by
    rw [integral_add h_013 h_5_c, integral_add h_01 h_3_c, integral_add h_inv_c h_1_c,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hrhs_eq] at hint_le
  have hmul : j3Lambda ξ₁ ξ₂ * ∫ E, E⁻¹ ∂μ ≤ j3Lambda ξ₁ ξ₂ * A :=
    mul_le_mul_of_nonneg_left hint_inv_le hlam.le
  linarith

private lemma pos_right_of_mul_pos {a b : ℝ} (hab : 0 < a * b) (ha : 0 ≤ a) : 0 < b := by
  by_contra h
  have hneg : 0 ≤ -b := neg_nonneg.mpr (not_lt.mp h)
  have hprod : 0 ≤ a * (-b) := mul_nonneg ha hneg
  have hid : a * (-b) = -(a * b) := by ring
  linarith only [hab, hprod, hid]

private lemma pos_left_of_mul_pos_of_add_pos {a b : ℝ} (hmul : 0 < a * b) (hadd : 0 < a + b) :
    0 < a := by
  by_contra h
  have hneg : 0 ≤ -a := neg_nonneg.mpr (not_lt.mp h)
  have hprod : 0 ≤ (-a) * (a + b) := mul_nonneg hneg hadd.le
  have hsq : 0 ≤ a ^ 2 := sq_nonneg a
  have hid : (-a) * (a + b) = -(a ^ 2 + a * b) := by ring
  linarith only [hprod, hsq, hmul, hid]

private lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (hsq : a ^ 2 < b ^ 2) (hb : 0 ≤ b) : a < b := by
  by_contra h
  have hba : 0 ≤ a - b := sub_nonneg.mpr (not_lt.mp h)
  have hab : 0 ≤ a + b := by linarith only [hba, hb]
  have hprod : 0 ≤ (a - b) * (a + b) := mul_nonneg hba hab
  have hid : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
  linarith only [hsq, hprod, hid]

private lemma sq_lt_sq_of_pos_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) : a ^ 2 < b ^ 2 := by
  have h1 : 0 < b - a := sub_pos.mpr hab
  have h2 : 0 < b + a := by linarith only [ha, hab]
  have hprod : 0 < (b - a) * (b + a) := mul_pos h1 h2
  have hid : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
  linarith only [hprod, hid]

private lemma j3Cap_two_atoms {ξ₁ ξ₂ : ℝ} (w₁ w₂ : ℝ) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) :
    j3Lambda ξ₁ ξ₂ * (w₁ + w₂)
      + ((ξ₁ + ξ₂) ^ 4 - (ξ₁ * ξ₂) * (ξ₁ + ξ₂) ^ 2 + 3 * (ξ₁ * ξ₂) ^ 2)
          / (2 * (ξ₁ * ξ₂) * (ξ₁ + ξ₂) ^ 3) * (w₁ * ξ₁ ^ 2 + w₂ * ξ₂ ^ 2)
      + (3 * (ξ₁ * ξ₂) - 2 * (ξ₁ + ξ₂) ^ 2)
          / (2 * (ξ₁ * ξ₂) * (ξ₁ + ξ₂) ^ 3) * (w₁ * ξ₁ ^ 4 + w₂ * ξ₂ ^ 4)
      + 1 / (2 * (ξ₁ * ξ₂) * (ξ₁ + ξ₂) ^ 3) * (w₁ * ξ₁ ^ 6 + w₂ * ξ₂ ^ 6)
      = w₁ * ξ₁ + w₂ * ξ₂ := by
  set c₀ := j3Lambda ξ₁ ξ₂
  set c₁ := ((ξ₁ + ξ₂) ^ 4 - (ξ₁ * ξ₂) * (ξ₁ + ξ₂) ^ 2 + 3 * (ξ₁ * ξ₂) ^ 2)
      / (2 * (ξ₁ * ξ₂) * (ξ₁ + ξ₂) ^ 3)
  set c₃ := (3 * (ξ₁ * ξ₂) - 2 * (ξ₁ + ξ₂) ^ 2) / (2 * (ξ₁ * ξ₂) * (ξ₁ + ξ₂) ^ 3)
  set c₅ := 1 / (2 * (ξ₁ * ξ₂) * (ξ₁ + ξ₂) ^ 3)
  have hpoly := (statement41Part1 ξ₁ ξ₂ hξ₁ hξ₂).2.1
  have h1 : c₀ - ξ₁ + c₁ * ξ₁ ^ 2 + c₃ * ξ₁ ^ 4 + c₅ * ξ₁ ^ 6 = 0 := by
    have h := (hpoly ξ₁).symm
    have h0 : j3Poly ξ₁ ξ₂ ξ₁ = 0 := by simp [j3Poly]
    rw [h0] at h
    exact h
  have h2 : c₀ - ξ₂ + c₁ * ξ₂ ^ 2 + c₃ * ξ₂ ^ 4 + c₅ * ξ₂ ^ 6 = 0 := by
    have h := (hpoly ξ₂).symm
    have h0 : j3Poly ξ₁ ξ₂ ξ₂ = 0 := by simp [j3Poly]
    rw [h0] at h
    exact h
  calc c₀ * (w₁ + w₂) + c₁ * (w₁ * ξ₁ ^ 2 + w₂ * ξ₂ ^ 2)
        + c₃ * (w₁ * ξ₁ ^ 4 + w₂ * ξ₂ ^ 4) + c₅ * (w₁ * ξ₁ ^ 6 + w₂ * ξ₂ ^ 6)
      = w₁ * (c₀ - ξ₁ + c₁ * ξ₁ ^ 2 + c₃ * ξ₁ ^ 4 + c₅ * ξ₁ ^ 6)
        + w₂ * (c₀ - ξ₂ + c₁ * ξ₂ ^ 2 + c₃ * ξ₂ ^ 4 + c₅ * ξ₂ ^ 6)
        + (w₁ * ξ₁ + w₂ * ξ₂) := by ring
    _ = w₁ * 0 + w₂ * 0 + (w₁ * ξ₁ + w₂ * ξ₂) := by rw [h1, h2]
    _ = w₁ * ξ₁ + w₂ * ξ₂ := by ring

private lemma saturation_roots {A m₁ m₃ m₅ D₁ D₂ p σ : ℝ}
    (hA : 0 < A) (hm₁ : 0 ≤ m₁)
    (hD₁_eq : D₁ = A * m₃ - m₁ ^ 2) (hD₂_eq : D₂ = m₁ * m₅ - m₃ ^ 2)
    (hD₁_pos : 0 < D₁) (hD₂_pos : 0 < D₂)
    (hp_eq : p = Real.sqrt (D₂ / D₁))
    (hσ_eq : σ = Real.sqrt ((A * m₅ - m₁ * m₃) / D₁ + 2 * p)) :
    ∃ ξ₁ ξ₂ : ℝ, 0 < ξ₁ ∧ ξ₁ < ξ₂ ∧ ξ₁ + ξ₂ = σ ∧ ξ₁ * ξ₂ = p ∧
      m₃ = (ξ₁ ^ 2 + ξ₂ ^ 2) * m₁ - (ξ₁ ^ 2 * ξ₂ ^ 2) * A ∧
      m₅ = (ξ₁ ^ 2 + ξ₂ ^ 2) * m₃ - (ξ₁ ^ 2 * ξ₂ ^ 2) * m₁ := by
  have hAm₃ : 0 < A * m₃ := by linarith only [hD₁_pos, hD₁_eq, sq_nonneg m₁]
  have hm₃_pos : 0 < m₃ := pos_right_of_mul_pos hAm₃ hA.le
  have hmid_id : m₁ * (A * m₅ - m₁ * m₃) = A * D₂ + m₃ * D₁ := by
    rw [hD₁_eq, hD₂_eq]; ring
  have hAm₅_mul : 0 < m₁ * (A * m₅ - m₁ * m₃) := by
    rw [hmid_id]
    exact add_pos (mul_pos hA hD₂_pos) (mul_pos hm₃_pos hD₁_pos)
  have hAm₅ : 0 < A * m₅ - m₁ * m₃ := pos_right_of_mul_pos hAm₅_mul hm₁
  have hp_pos : 0 < p := by
    rw [hp_eq]; exact Real.sqrt_pos.mpr (div_pos hD₂_pos hD₁_pos)
  have hp_sq : p ^ 2 = D₂ / D₁ := by
    rw [hp_eq]; exact Real.sq_sqrt (div_nonneg hD₂_pos.le hD₁_pos.le)
  have hσ_arg : 0 < (A * m₅ - m₁ * m₃) / D₁ + 2 * p :=
    add_pos (div_pos hAm₅ hD₁_pos) (mul_pos (by norm_num : (0 : ℝ) < 2) hp_pos)
  have hσ_pos : 0 < σ := by
    rw [hσ_eq]; exact Real.sqrt_pos.mpr hσ_arg
  have hσ_sq : σ ^ 2 = (A * m₅ - m₁ * m₃) / D₁ + 2 * p := by
    rw [hσ_eq]; exact Real.sq_sqrt hσ_arg.le
  have hdisc_poly :
      m₁ ^ 2 * ((A * m₅ - m₁ * m₃) ^ 2 - 4 * D₁ * D₂) =
        (A * D₂ - m₃ * D₁) ^ 2 + 4 * D₁ ^ 2 * D₂ := by
    rw [hD₁_eq, hD₂_eq]; ring
  have hdisc_mul : 0 < m₁ ^ 2 * ((A * m₅ - m₁ * m₃) ^ 2 - 4 * D₁ * D₂) := by
    rw [hdisc_poly]
    have h1 : 0 ≤ (A * D₂ - m₃ * D₁) ^ 2 := sq_nonneg _
    have h2 : 0 < 4 * D₁ ^ 2 * D₂ :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos hD₁_pos 2)) hD₂_pos
    linarith only [h1, h2]
  have hdisc_sq : 4 * D₁ * D₂ < (A * m₅ - m₁ * m₃) ^ 2 :=
    sub_pos.mp (pos_right_of_mul_pos hdisc_mul (sq_nonneg m₁))
  have h2p_lt : 2 * p * D₁ < A * m₅ - m₁ * m₃ := by
    have hsq : (2 * p * D₁) ^ 2 = 4 * D₁ * D₂ := by
      calc (2 * p * D₁) ^ 2 = 4 * D₁ ^ 2 * p ^ 2 := by ring
        _ = 4 * D₁ ^ 2 * (D₂ / D₁) := by rw [hp_sq]
        _ = 4 * D₁ * D₂ := by
          rw [← mul_div_assoc, div_eq_iff hD₁_pos.ne']
          ring
    exact lt_of_sq_lt_sq_nonneg (by rw [hsq]; exact hdisc_sq) hAm₅.le
  have hdisc : 0 < σ ^ 2 - 4 * p := by
    have hdiv : 2 * p < (A * m₅ - m₁ * m₃) / D₁ := (lt_div_iff₀ hD₁_pos).mpr h2p_lt
    linarith only [hσ_sq, hdiv]
  set Δ := Real.sqrt (σ ^ 2 - 4 * p)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc
  have hΔ_sq : Δ ^ 2 = σ ^ 2 - 4 * p := Real.sq_sqrt hdisc.le
  set ξ₁ := (σ - Δ) / 2
  set ξ₂ := (σ + Δ) / 2
  have hsum : ξ₁ + ξ₂ = σ := by dsimp only [ξ₁, ξ₂]; ring
  have hprod : ξ₁ * ξ₂ = p := by
    have h1 : ξ₁ * ξ₂ = (σ ^ 2 - Δ ^ 2) / 4 := by dsimp only [ξ₁, ξ₂]; ring
    linarith only [h1, hΔ_sq]
  have hξ₁_lt_ξ₂ : ξ₁ < ξ₂ := by dsimp only [ξ₁, ξ₂]; linarith only [hΔ_pos]
  have hξ₁_pos : 0 < ξ₁ := by
    have hΔ_sq_lt : Δ ^ 2 < σ ^ 2 := by linarith only [hΔ_sq, hp_pos]
    have hΔ_lt_σ : Δ < σ := lt_of_sq_lt_sq_nonneg hΔ_sq_lt hσ_pos.le
    dsimp only [ξ₁]
    linarith only [hΔ_lt_σ]
  have ht_sum : ξ₁ ^ 2 + ξ₂ ^ 2 = (A * m₅ - m₁ * m₃) / D₁ := by
    have h1 : ξ₁ ^ 2 + ξ₂ ^ 2 = (ξ₁ + ξ₂) ^ 2 - 2 * (ξ₁ * ξ₂) := by ring
    rw [h1, hsum, hprod, hσ_sq]
    ring
  have ht_prod : ξ₁ ^ 2 * ξ₂ ^ 2 = D₂ / D₁ := by
    calc ξ₁ ^ 2 * ξ₂ ^ 2 = (ξ₁ * ξ₂) ^ 2 := by ring
      _ = p ^ 2 := by rw [hprod]
      _ = D₂ / D₁ := hp_sq
  have hrec3 : m₃ = (ξ₁ ^ 2 + ξ₂ ^ 2) * m₁ - (ξ₁ ^ 2 * ξ₂ ^ 2) * A := by
    rw [ht_sum, ht_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div,
      eq_div_iff hD₁_pos.ne', hD₁_eq, hD₂_eq]
    ring
  have hrec5 : m₅ = (ξ₁ ^ 2 + ξ₂ ^ 2) * m₃ - (ξ₁ ^ 2 * ξ₂ ^ 2) * m₁ := by
    rw [ht_sum, ht_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div,
      eq_div_iff hD₁_pos.ne', hD₁_eq, hD₂_eq]
    ring
  exact ⟨ξ₁, ξ₂, hξ₁_pos, hξ₁_lt_ξ₂, hsum, hprod, hrec3, hrec5⟩

private lemma saturation_weights {A m₁ m₃ m₅ σ p ξ₁ ξ₂ : ℝ}
    (hA : 0 < A) (hD₁ : 0 < A * m₃ - m₁ ^ 2)
    (hξ₁_pos : 0 < ξ₁) (hξ₁_lt_ξ₂ : ξ₁ < ξ₂)
    (hsum : ξ₁ + ξ₂ = σ) (hprod : ξ₁ * ξ₂ = p)
    (hrec3 : m₃ = (ξ₁ ^ 2 + ξ₂ ^ 2) * m₁ - (ξ₁ ^ 2 * ξ₂ ^ 2) * A)
    (hrec5 : m₅ = (ξ₁ ^ 2 + ξ₂ ^ 2) * m₃ - (ξ₁ ^ 2 * ξ₂ ^ 2) * m₁) :
    ∃ w₁ w₂ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧
      w₁ + w₂ = A ∧ w₁ * ξ₁ ^ 2 + w₂ * ξ₂ ^ 2 = m₁ ∧ w₁ * ξ₁ ^ 4 + w₂ * ξ₂ ^ 4 = m₃ ∧
      w₁ * ξ₁ ^ 6 + w₂ * ξ₂ ^ 6 = m₅ ∧
      w₁ * ξ₁ + w₂ * ξ₂ = (m₁ + A * p) / σ ∧
      j3Lambda ξ₁ ξ₂ * A + (σ ^ 4 - p * σ ^ 2 + 3 * p ^ 2) / (2 * p * σ ^ 3) * m₁
        + (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3) * m₃ + 1 / (2 * p * σ ^ 3) * m₅
        = (m₁ + A * p) / σ := by
  have hξ₂_pos : 0 < ξ₂ := lt_trans hξ₁_pos hξ₁_lt_ξ₂
  have hσ_pos : 0 < σ := by rw [← hsum]; exact add_pos hξ₁_pos hξ₂_pos
  set t₁ := ξ₁ ^ 2
  set t₂ := ξ₂ ^ 2
  have ht₁_lt_t₂ : t₁ < t₂ := sq_lt_sq_of_pos_of_lt hξ₁_pos hξ₁_lt_ξ₂
  have ht_diff : 0 < t₂ - t₁ := sub_pos.mpr ht₁_lt_t₂
  set w₁ := (A * t₂ - m₁) / (t₂ - t₁)
  set w₂ := (m₁ - A * t₁) / (t₂ - t₁)
  have hnum_prod : 0 < (m₁ - A * t₁) * (A * t₂ - m₁) := by
    have h1 : (m₁ - A * t₁) * (A * t₂ - m₁) =
        A * ((t₁ + t₂) * m₁ - (t₁ * t₂) * A) - m₁ ^ 2 := by ring
    rw [h1, ← hrec3]
    exact hD₁
  have hnum_sum : 0 < (m₁ - A * t₁) + (A * t₂ - m₁) := by
    have h1 : (m₁ - A * t₁) + (A * t₂ - m₁) = A * (t₂ - t₁) := by ring
    rw [h1]
    exact mul_pos hA ht_diff
  have hnum2 : 0 < m₁ - A * t₁ := pos_left_of_mul_pos_of_add_pos hnum_prod hnum_sum
  have hnum1 : 0 < A * t₂ - m₁ := pos_right_of_mul_pos hnum_prod hnum2.le
  have hw₁_pos : 0 < w₁ := div_pos hnum1 ht_diff
  have hw₂_pos : 0 < w₂ := div_pos hnum2 ht_diff
  have hw_sum : w₁ + w₂ = A := by
    dsimp only [w₁, w₂]
    rw [← add_div, div_eq_iff ht_diff.ne']
    ring
  have hm₁_eq : w₁ * ξ₁ ^ 2 + w₂ * ξ₂ ^ 2 = m₁ := by
    change w₁ * t₁ + w₂ * t₂ = m₁
    dsimp only [w₁, w₂]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff ht_diff.ne']
    ring
  have hm₃_eq : w₁ * ξ₁ ^ 4 + w₂ * ξ₂ ^ 4 = m₃ := by
    calc w₁ * ξ₁ ^ 4 + w₂ * ξ₂ ^ 4
        = (t₁ + t₂) * (w₁ * ξ₁ ^ 2 + w₂ * ξ₂ ^ 2) - (t₁ * t₂) * (w₁ + w₂) := by
          dsimp only [t₁, t₂]; ring
      _ = (t₁ + t₂) * m₁ - (t₁ * t₂) * A := by rw [hm₁_eq, hw_sum]
      _ = m₃ := hrec3.symm
  have hm₅_eq : w₁ * ξ₁ ^ 6 + w₂ * ξ₂ ^ 6 = m₅ := by
    calc w₁ * ξ₁ ^ 6 + w₂ * ξ₂ ^ 6
        = (t₁ + t₂) * (w₁ * ξ₁ ^ 4 + w₂ * ξ₂ ^ 4) - (t₁ * t₂) * (w₁ * ξ₁ ^ 2 + w₂ * ξ₂ ^ 2) := by
          dsimp only [t₁, t₂]; ring
      _ = (t₁ + t₂) * m₃ - (t₁ * t₂) * m₁ := by rw [hm₃_eq, hm₁_eq]
      _ = m₅ := hrec5.symm
  have hm_half : w₁ * ξ₁ + w₂ * ξ₂ = (m₁ + A * p) / σ := by
    rw [eq_div_iff hσ_pos.ne', ← hsum, ← hprod]
    calc (w₁ * ξ₁ + w₂ * ξ₂) * (ξ₁ + ξ₂)
        = (w₁ * ξ₁ ^ 2 + w₂ * ξ₂ ^ 2) + (w₁ + w₂) * (ξ₁ * ξ₂) := by ring
      _ = m₁ + A * (ξ₁ * ξ₂) := by rw [hm₁_eq, hw_sum]
  have hcap : j3Lambda ξ₁ ξ₂ * A + (σ ^ 4 - p * σ ^ 2 + 3 * p ^ 2) / (2 * p * σ ^ 3) * m₁
      + (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3) * m₃ + 1 / (2 * p * σ ^ 3) * m₅
      = (m₁ + A * p) / σ := by
    rw [← hm_half, ← hsum, ← hprod, ← hw_sum, ← hm₁_eq, ← hm₃_eq, ← hm₅_eq]
    exact j3Cap_two_atoms w₁ w₂ hξ₁_pos hξ₂_pos
  exact ⟨w₁, w₂, hw₁_pos, hw₂_pos, hw_sum, hm₁_eq, hm₃_eq, hm₅_eq, hm_half, hcap⟩

theorem statement41Saturation : Statement41Saturation := by
  intro A m₁ m₃ m₅ hA hm₁ _hm₃ _hm₅ hD₁ hD₂ D₁ D₂ p σ
  obtain ⟨ξ₁, ξ₂, hξ₁_pos, hξ₁_lt_ξ₂, hsum, hprod, hrec3, hrec5⟩ :=
    saturation_roots (D₁ := D₁) (D₂ := D₂) (p := p) (σ := σ) hA hm₁ rfl rfl hD₁ hD₂ rfl rfl
  obtain ⟨w₁, w₂, hw₁_pos, hw₂_pos, hw_sum, hm₁_eq, hm₃_eq, hm₅_eq, hm_half, hcap⟩ :=
    saturation_weights hA hD₁ hξ₁_pos hξ₁_lt_ξ₂ hsum hprod hrec3 hrec5
  exact ⟨ξ₁, ξ₂, w₁, w₂, hξ₁_pos, hξ₁_lt_ξ₂, hsum, hprod, hw₁_pos, hw₂_pos,
    hw_sum, hm₁_eq, hm₃_eq, hm₅_eq, hm_half, hcap⟩

end HoneycombXXZ
