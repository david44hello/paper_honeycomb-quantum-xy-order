-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Proofs for Theorem 4.1 (`J = 3` Stieltjes Factorization & Sum Rule) and Proposition 4.2 (Even-`J` No-Go)
-/

namespace HoneycombXY

open scoped BigOperators

section StieltjesJ3

theorem thm_4_1_stieltjes_j3_and_sumrule_proof :
    (∀ ξ₁ ξ₂ : ℝ, 0 < ξ₁ → 0 < ξ₂ →
      0 < stieltjesJ3Lambda ξ₁ ξ₂ ∧
      (∀ x : ℝ, stieltjesJ3Poly ξ₁ ξ₂ x
        = stieltjesJ3Lambda ξ₁ ξ₂ - x
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * x ^ 2
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * x ^ 4
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * x ^ 6) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ stieltjesJ3Poly ξ₁ ξ₂ x) ∧
      (∀ x : ℝ, 0 ≤ x →
        stieltjesJ3Lambda ξ₁ ξ₂ * (1 - x * stieltjesJ3Q ξ₁ ξ₂ x) ^ 2
          ≤ stieltjesJ3Poly ξ₁ ξ₂ x) ∧
      (∀ E : ℝ, 0 ≤ E →
        stieltjesJ3Lambda ξ₁ ξ₂ * (E * stieltjesJ3Q ξ₁ ξ₂ E ^ 2 - 2 * stieltjesJ3Q ξ₁ ξ₂ E)
          ≤ -1 + stieltjesJ3Alpha1 ξ₁ ξ₂ * E
            + stieltjesJ3Alpha3 ξ₁ ξ₂ * E ^ 3
            + stieltjesJ3Alpha5 ξ₁ ξ₂ * E ^ 5)) ∧
    (∀ (ξ₁ ξ₂ A : ℝ) (μ : MeasureTheory.Measure ℝ),
      0 < ξ₁ → 0 < ξ₂ →
      (∀ᵐ E ∂μ, 0 < E) →
      MeasureTheory.Integrable (fun E => E⁻¹) μ →
      MeasureTheory.Integrable (fun _ => (1 : ℝ)) μ →
      MeasureTheory.Integrable (fun E => E) μ →
      MeasureTheory.Integrable (fun E => E ^ 3) μ →
      MeasureTheory.Integrable (fun E => E ^ 5) μ →
      (∫ E, E⁻¹ ∂μ) ≤ A →
      (∫ _ : ℝ, (1 : ℝ) ∂μ)
        ≤ stieltjesJ3Lambda ξ₁ ξ₂ * A
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * (∫ E, E ∂μ)
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * (∫ E, E ^ 3 ∂μ)
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * (∫ E, E ^ 5 ∂μ)) ∧
    (∀ A m₁ m₃ m₅ : ℝ, 0 ≤ A → 0 ≤ m₁ → 0 ≤ m₃ → 0 ≤ m₅ →
      let D₁ := A * m₃ - m₁ ^ 2
      let D₂ := m₁ * m₅ - m₃ ^ 2
      0 < D₁ → 0 < D₂ →
      let p := Real.sqrt (D₂ / D₁)
      let σ := Real.sqrt ((A * m₅ - m₁ * m₃) / D₁ + 2 * p)
      4 * p < σ ^ 2 ∧
      ∃ ξ₁ ξ₂ : ℝ, 0 < ξ₁ ∧ ξ₁ < ξ₂ ∧ ξ₁ + ξ₂ = σ ∧ ξ₁ * ξ₂ = p ∧
        stieltjesJ3Lambda ξ₁ ξ₂ * A
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * m₁
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * m₃
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * m₅
        = (m₁ + A * p) / σ) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (mSq L_W : ℝ) (w S cap : Bool → Ω → ℝ),
      (∀ s, MeasureTheory.Integrable (fun k => w s k * S s k) μ) →
      (∀ s, MeasureTheory.Integrable (fun k => max 0 (w s k) * cap s k) μ) →
      (∀ s k, 0 ≤ S s k) →
      (∀ s k, S s k ≤ cap s k) →
      L_W = mSq + (1 / 2 : ℝ) * ((∫ k, w true k * S true k ∂μ)
        + (∫ k, w false k * S false k ∂μ)) →
      mSq ≥ L_W - (1 / 2 : ℝ) * ((∫ k, max 0 (w true k) * cap true k ∂μ)
        + (∫ k, max 0 (w false k) * cap false k ∂μ))) := by
  -- Part (1a)
  have h1a : ∀ ξ₁ ξ₂ : ℝ, 0 < ξ₁ → 0 < ξ₂ →
      0 < stieltjesJ3Lambda ξ₁ ξ₂ ∧
      (∀ x : ℝ, stieltjesJ3Poly ξ₁ ξ₂ x
        = stieltjesJ3Lambda ξ₁ ξ₂ - x
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * x ^ 2
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * x ^ 4
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * x ^ 6) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ stieltjesJ3Poly ξ₁ ξ₂ x) ∧
      (∀ x : ℝ, 0 ≤ x →
        stieltjesJ3Lambda ξ₁ ξ₂ * (1 - x * stieltjesJ3Q ξ₁ ξ₂ x) ^ 2
          ≤ stieltjesJ3Poly ξ₁ ξ₂ x) ∧
      (∀ E : ℝ, 0 ≤ E →
        stieltjesJ3Lambda ξ₁ ξ₂ * (E * stieltjesJ3Q ξ₁ ξ₂ E ^ 2 - 2 * stieltjesJ3Q ξ₁ ξ₂ E)
          ≤ -1 + stieltjesJ3Alpha1 ξ₁ ξ₂ * E
            + stieltjesJ3Alpha3 ξ₁ ξ₂ * E ^ 3
            + stieltjesJ3Alpha5 ξ₁ ξ₂ * E ^ 5) := by
    intro ξ₁ ξ₂ h1 h2
    have hσ : 0 < ξ₁ + ξ₂ := by linarith
    have hp : 0 < ξ₁ * ξ₂ := mul_pos h1 h2
    have hlam_pos : 0 < stieltjesJ3Lambda ξ₁ ξ₂ := by
      unfold stieltjesJ3Lambda; positivity
    have hexp : ∀ x : ℝ, stieltjesJ3Poly ξ₁ ξ₂ x
        = stieltjesJ3Lambda ξ₁ ξ₂ - x
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * x ^ 2
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * x ^ 4
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * x ^ 6 := by
      intro x
      unfold stieltjesJ3Poly stieltjesJ3Lambda stieltjesJ3Alpha1 stieltjesJ3Alpha3 stieltjesJ3Alpha5
      field_simp [ne_of_gt hσ, ne_of_gt hp]
      ring
    have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ stieltjesJ3Poly ξ₁ ξ₂ x := by
      intro x hx
      unfold stieltjesJ3Poly
      positivity
    have hkraus : ∀ x : ℝ, 0 ≤ x →
        stieltjesJ3Lambda ξ₁ ξ₂ * (1 - x * stieltjesJ3Q ξ₁ ξ₂ x) ^ 2
          ≤ stieltjesJ3Poly ξ₁ ξ₂ x := by
      intro x hx
      have hdiff : stieltjesJ3Poly ξ₁ ξ₂ x - stieltjesJ3Lambda ξ₁ ξ₂ * (1 - x * stieltjesJ3Q ξ₁ ξ₂ x) ^ 2
          = ((x - ξ₁) ^ 2 * (x - ξ₂) ^ 2 * (x ^ 2 + 2 * (ξ₁ + ξ₂) * x))
              / (2 * (ξ₁ * ξ₂) * (ξ₁ + ξ₂) ^ 3) := by
        unfold stieltjesJ3Poly stieltjesJ3Lambda stieltjesJ3Q
        field_simp [ne_of_gt hσ, ne_of_gt hp]
        ring
      have hdiff_nonneg : 0 ≤ stieltjesJ3Poly ξ₁ ξ₂ x - stieltjesJ3Lambda ξ₁ ξ₂ * (1 - x * stieltjesJ3Q ξ₁ ξ₂ x) ^ 2 := by
        rw [hdiff]; positivity
      linarith
    have hpolefree : ∀ E : ℝ, 0 ≤ E →
        stieltjesJ3Lambda ξ₁ ξ₂ * (E * stieltjesJ3Q ξ₁ ξ₂ E ^ 2 - 2 * stieltjesJ3Q ξ₁ ξ₂ E)
          ≤ -1 + stieltjesJ3Alpha1 ξ₁ ξ₂ * E
            + stieltjesJ3Alpha3 ξ₁ ξ₂ * E ^ 3
            + stieltjesJ3Alpha5 ξ₁ ξ₂ * E ^ 5 := by
      intro E hE
      rcases hE.eq_or_lt with rfl | hE_pos
      · unfold stieltjesJ3Lambda stieltjesJ3Q
        have hval : (ξ₁ * ξ₂ * ((ξ₁ + ξ₂) ^ 2 + ξ₁ * ξ₂) / (2 * (ξ₁ + ξ₂) ^ 3)) *
            (0 * ((ξ₁ + ξ₂ - 0) / (ξ₁ * ξ₂)) ^ 2 - 2 * ((ξ₁ + ξ₂ - 0) / (ξ₁ * ξ₂)))
            = -1 - (ξ₁ * ξ₂) / (ξ₁ + ξ₂) ^ 2 := by
          field_simp [ne_of_gt hσ, ne_of_gt hp]; ring
        rw [hval]
        have hterm : 0 ≤ (ξ₁ * ξ₂) / (ξ₁ + ξ₂) ^ 2 := by positivity
        linarith
      · have hk := hkraus E hE_pos.le
        rw [hexp E] at hk
        have hmul : E * ((-1 + stieltjesJ3Alpha1 ξ₁ ξ₂ * E
            + stieltjesJ3Alpha3 ξ₁ ξ₂ * E ^ 3 + stieltjesJ3Alpha5 ξ₁ ξ₂ * E ^ 5)
          - stieltjesJ3Lambda ξ₁ ξ₂ * (E * stieltjesJ3Q ξ₁ ξ₂ E ^ 2 - 2 * stieltjesJ3Q ξ₁ ξ₂ E)) ≥ 0 := by
          nlinarith
        have hge := nonneg_of_mul_nonneg_right hmul hE_pos
        linarith
    exact ⟨hlam_pos, hexp, hnonneg, hkraus, hpolefree⟩
  -- Part (1b): Moment cap Eq. (4.4)
  have h1b : ∀ (ξ₁ ξ₂ A : ℝ) (μ : MeasureTheory.Measure ℝ),
      0 < ξ₁ → 0 < ξ₂ →
      (∀ᵐ E ∂μ, 0 < E) →
      MeasureTheory.Integrable (fun E => E⁻¹) μ →
      MeasureTheory.Integrable (fun _ => (1 : ℝ)) μ →
      MeasureTheory.Integrable (fun E => E) μ →
      MeasureTheory.Integrable (fun E => E ^ 3) μ →
      MeasureTheory.Integrable (fun E => E ^ 5) μ →
      (∫ E, E⁻¹ ∂μ) ≤ A →
      (∫ _ : ℝ, (1 : ℝ) ∂μ)
        ≤ stieltjesJ3Lambda ξ₁ ξ₂ * A
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * (∫ E, E ∂μ)
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * (∫ E, E ^ 3 ∂μ)
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * (∫ E, E ^ 5 ∂μ) := by
    intro ξ₁ ξ₂ A μ h1 h2 hae hi_inv hi_1 hi_E hi_E3 hi_E5 hA
    obtain ⟨hlam_pos, hexp, hnonneg, _, _⟩ := h1a ξ₁ ξ₂ h1 h2
    have hpt : ∀ᵐ E ∂μ, (1 : ℝ)
        ≤ stieltjesJ3Lambda ξ₁ ξ₂ * E⁻¹
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * E
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * E ^ 3
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * E ^ 5 := by
      filter_upwards [hae] with E hE
      have hp0 := hnonneg E hE.le
      rw [hexp E] at hp0
      have hdiv := div_nonneg hp0 hE.le
      have hrew : (stieltjesJ3Lambda ξ₁ ξ₂ - E
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * E ^ 2
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * E ^ 4
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * E ^ 6) / E
          = stieltjesJ3Lambda ξ₁ ξ₂ * E⁻¹ - 1
            + stieltjesJ3Alpha1 ξ₁ ξ₂ * E
            + stieltjesJ3Alpha3 ξ₁ ξ₂ * E ^ 3
            + stieltjesJ3Alpha5 ξ₁ ξ₂ * E ^ 5 := by
        field_simp [ne_of_gt hE]
      linarith
    have hi_rhs : MeasureTheory.Integrable
        (fun E : ℝ => stieltjesJ3Lambda ξ₁ ξ₂ * E⁻¹
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * E
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * E ^ 3
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * E ^ 5) μ :=
      (((hi_inv.const_mul _).add (hi_E.const_mul _)).add (hi_E3.const_mul _)).add (hi_E5.const_mul _)
    have hint := MeasureTheory.integral_mono_ae hi_1 hi_rhs hpt
    have hsplit :
        (∫ E : ℝ, (stieltjesJ3Lambda ξ₁ ξ₂ * E⁻¹
            + stieltjesJ3Alpha1 ξ₁ ξ₂ * E
            + stieltjesJ3Alpha3 ξ₁ ξ₂ * E ^ 3
            + stieltjesJ3Alpha5 ξ₁ ξ₂ * E ^ 5) ∂μ)
        = stieltjesJ3Lambda ξ₁ ξ₂ * (∫ E, E⁻¹ ∂μ)
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * (∫ E, E ∂μ)
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * (∫ E, E ^ 3 ∂μ)
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * (∫ E, E ^ 5 ∂μ) := by
      have ha1 : MeasureTheory.Integrable (fun E : ℝ => stieltjesJ3Lambda ξ₁ ξ₂ * E⁻¹) μ := hi_inv.const_mul _
      have ha2 : MeasureTheory.Integrable (fun E : ℝ => stieltjesJ3Alpha1 ξ₁ ξ₂ * E) μ := hi_E.const_mul _
      have ha3 : MeasureTheory.Integrable (fun E : ℝ => stieltjesJ3Alpha3 ξ₁ ξ₂ * E ^ 3) μ := hi_E3.const_mul _
      have ha4 : MeasureTheory.Integrable (fun E : ℝ => stieltjesJ3Alpha5 ξ₁ ξ₂ * E ^ 5) μ := hi_E5.const_mul _
      have ha12 : MeasureTheory.Integrable
          (fun E : ℝ => stieltjesJ3Lambda ξ₁ ξ₂ * E⁻¹ + stieltjesJ3Alpha1 ξ₁ ξ₂ * E) μ := ha1.add ha2
      have ha123 : MeasureTheory.Integrable
          (fun E : ℝ => stieltjesJ3Lambda ξ₁ ξ₂ * E⁻¹ + stieltjesJ3Alpha1 ξ₁ ξ₂ * E
            + stieltjesJ3Alpha3 ξ₁ ξ₂ * E ^ 3) μ := ha12.add ha3
      rw [MeasureTheory.integral_add ha123 ha4,
        MeasureTheory.integral_add ha12 ha3,
        MeasureTheory.integral_add ha1 ha2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [hsplit] at hint
    have hmulA : stieltjesJ3Lambda ξ₁ ξ₂ * (∫ E, E⁻¹ ∂μ) ≤ stieltjesJ3Lambda ξ₁ ξ₂ * A :=
      mul_le_mul_of_nonneg_left hA hlam_pos.le
    linarith
  -- Part (1c): Optimal 2-node roots & saturation value
  have h1c : ∀ A m₁ m₃ m₅ : ℝ, 0 ≤ A → 0 ≤ m₁ → 0 ≤ m₃ → 0 ≤ m₅ →
      let D₁ := A * m₃ - m₁ ^ 2
      let D₂ := m₁ * m₅ - m₃ ^ 2
      0 < D₁ → 0 < D₂ →
      let p := Real.sqrt (D₂ / D₁)
      let σ := Real.sqrt ((A * m₅ - m₁ * m₃) / D₁ + 2 * p)
      4 * p < σ ^ 2 ∧
      ∃ ξ₁ ξ₂ : ℝ, 0 < ξ₁ ∧ ξ₁ < ξ₂ ∧ ξ₁ + ξ₂ = σ ∧ ξ₁ * ξ₂ = p ∧
        stieltjesJ3Lambda ξ₁ ξ₂ * A
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * m₁
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * m₃
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * m₅
        = (m₁ + A * p) / σ := by
    intro A m₁ m₃ m₅ hA0 hm10 hm30 hm50 D₁ D₂ hD1 hD2 p σ
    have hm1_pos : 0 < m₁ := by
      by_contra h
      have hm1_eq : m₁ = 0 := le_antisymm (not_lt.mp h) hm10
      dsimp only [D₂] at hD2
      rw [hm1_eq, zero_mul] at hD2
      nlinarith [sq_nonneg m₃]
    have hA_pos : 0 < A := by
      by_contra h
      have hA_eq : A = 0 := le_antisymm (not_lt.mp h) hA0
      dsimp only [D₁] at hD1
      rw [hA_eq, zero_mul] at hD1
      nlinarith [sq_pos_of_pos hm1_pos]
    have hm3_pos : 0 < m₃ := by
      by_contra h
      have hm3_eq : m₃ = 0 := le_antisymm (not_lt.mp h) hm30
      dsimp only [D₁] at hD1
      rw [hm3_eq, mul_zero] at hD1
      nlinarith [sq_pos_of_pos hm1_pos]
    have hp_pos : 0 < p := Real.sqrt_pos.mpr (div_pos hD2 hD1)
    have hp_sq : p ^ 2 = D₂ / D₁ := Real.sq_sqrt (div_nonneg hD2.le hD1.le)
    let s : ℝ := (A * m₅ - m₁ * m₃) / D₁
    have hs_pos : 0 < s := by
      have hid : m₁ * (A * m₅ - m₁ * m₃) = A * D₂ + m₃ * D₁ := by
        dsimp only [D₁, D₂]; ring
      have hnum : 0 < A * m₅ - m₁ * m₃ := by
        have hpos : 0 < m₁ * (A * m₅ - m₁ * m₃) := by rw [hid]; positivity
        exact pos_of_mul_pos_right hpos hm1_pos.le
      exact div_pos hnum hD1
    have hσ_arg_pos : 0 < s + 2 * p := by positivity
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_arg_pos
    have hσ_sq : σ ^ 2 = s + 2 * p := Real.sq_sqrt hσ_arg_pos.le
    have hdisc_pos : 4 * p < σ ^ 2 := by
      have hprod_pos : 0 < m₁ * D₁ := mul_pos hm1_pos hD1
      suffices hgt : 0 < m₁ * D₁ * (σ ^ 2 - 4 * p) by
        have := pos_of_mul_pos_right hgt hprod_pos.le
        linarith
      have hrew : m₁ * D₁ * (σ ^ 2 - 4 * p)
          = (Real.sqrt (A * D₂) - Real.sqrt (m₃ * D₁)) ^ 2
            + 2 * (Real.sqrt (A * m₃) - m₁) * Real.sqrt (D₁ * D₂) := by
        have hD1p : D₁ * p = Real.sqrt (D₁ * D₂) := by
          dsimp only [p]
          rw [Real.sqrt_div hD2.le]
          have h1 : Real.sqrt D₁ ^ 2 = D₁ := Real.sq_sqrt hD1.le
          have h2 : Real.sqrt (D₁ * D₂) = Real.sqrt D₁ * Real.sqrt D₂ :=
            Real.sqrt_mul hD1.le D₂
          rw [h2]
          have hne : Real.sqrt D₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD1)
          field_simp [hne]
          nlinarith
        have hAm3 : Real.sqrt (A * D₂) * Real.sqrt (m₃ * D₁)
            = Real.sqrt (A * m₃) * Real.sqrt (D₁ * D₂) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
          congr 1; ring
        have hs1 : Real.sqrt (A * D₂) ^ 2 = A * D₂ := Real.sq_sqrt (by positivity)
        have hs2 : Real.sqrt (m₃ * D₁) ^ 2 = m₃ * D₁ := Real.sq_sqrt (by positivity)
        have hmul : m₁ * D₁ * (σ ^ 2 - 4 * p)
            = m₁ * (A * m₅ - m₁ * m₃) - 2 * m₁ * (D₁ * p) := by
          rw [hσ_sq]
          dsimp only [s]
          field_simp [ne_of_gt hD1]
          ring
        rw [hmul, hD1p]
        have hid : m₁ * (A * m₅ - m₁ * m₃) = A * D₂ + m₃ * D₁ := by
          dsimp only [D₁, D₂]; ring
        rw [hid]
        nlinarith [hs1, hs2, hAm3]
      rw [hrew]
      have hsqrt_gt : m₁ < Real.sqrt (A * m₃) := by
        rw [Real.lt_sqrt hm10]
        dsimp only [D₁] at hD1
        linarith
      have hsq_nn : 0 ≤ (Real.sqrt (A * D₂) - Real.sqrt (m₃ * D₁)) ^ 2 := sq_nonneg _
      have hterm_pos : 0 < 2 * (Real.sqrt (A * m₃) - m₁) * Real.sqrt (D₁ * D₂) := by
        have h1 : 0 < Real.sqrt (A * m₃) - m₁ := by linarith
        have h2 : 0 < Real.sqrt (D₁ * D₂) := Real.sqrt_pos.mpr (mul_pos hD1 hD2)
        positivity
      linarith
    refine ⟨hdisc_pos, ?_⟩
    let disc := Real.sqrt (σ ^ 2 - 4 * p)
    have hdisc_gt0 : 0 < disc := Real.sqrt_pos.mpr (by linarith)
    have hdisc_sq : disc ^ 2 = σ ^ 2 - 4 * p := Real.sq_sqrt (by linarith)
    let ξ₁ := (σ - disc) / 2
    let ξ₂ := (σ + disc) / 2
    have hξ_sum : ξ₁ + ξ₂ = σ := by dsimp only [ξ₁, ξ₂]; ring
    have hξ_prod : ξ₁ * ξ₂ = p := by
      dsimp only [ξ₁, ξ₂]
      nlinarith [hdisc_sq]
    have hξ1_lt_ξ2 : ξ₁ < ξ₂ := by dsimp only [ξ₁, ξ₂]; linarith
    have hξ1_pos : 0 < ξ₁ := by
      have hlt : disc < σ := by
        have : disc ^ 2 < σ ^ 2 := by rw [hdisc_sq]; linarith
        nlinarith [hdisc_gt0, hσ_pos]
      dsimp only [ξ₁]; linarith
    refine ⟨ξ₁, ξ₂, hξ1_pos, hξ1_lt_ξ2, hξ_sum, hξ_prod, ?_⟩
    -- Exact algebraic saturation identity via m₃ = m₁ s - A p² and m₅ = m₁ s² - A p² s - m₁ p²
    have hD1_ne : A * m₃ - m₁ ^ 2 ≠ 0 := ne_of_gt hD1
    have hm3_eq : m₃ = m₁ * s - A * p ^ 2 := by
      have hD1_ne' : D₁ ≠ 0 := ne_of_gt hD1
      apply mul_right_cancel₀ hD1_ne'
      have hs_mul : s * D₁ = A * m₅ - m₁ * m₃ := by
        dsimp only [s]; exact div_mul_cancel₀ _ hD1_ne'
      have hp_mul : p ^ 2 * D₁ = D₂ := by
        rw [hp_sq]; exact div_mul_cancel₀ _ hD1_ne'
      calc m₃ * D₁ = m₁ * (A * m₅ - m₁ * m₃) - A * D₂ := by dsimp only [D₁, D₂]; ring
        _ = m₁ * (s * D₁) - A * (p ^ 2 * D₁) := by rw [hs_mul, hp_mul]
        _ = (m₁ * s - A * p ^ 2) * D₁ := by ring
    have hm5_eq : m₅ = m₁ * s ^ 2 - A * p ^ 2 * s - m₁ * p ^ 2 := by
      have hAm5 : A * m₅ = D₁ * s + m₁ * m₃ := by
        dsimp only [s, D₁]; field_simp [hD1_ne]; ring
      have hA_eq : A * m₅ = A * (m₁ * s ^ 2 - A * p ^ 2 * s - m₁ * p ^ 2) := by
        rw [hAm5]
        dsimp only [D₁]
        rw [hm3_eq]
        ring
      exact mul_left_cancel₀ (ne_of_gt hA_pos) hA_eq
    unfold stieltjesJ3Lambda stieltjesJ3Alpha1 stieltjesJ3Alpha3 stieltjesJ3Alpha5
    rw [hξ_sum, hξ_prod]
    field_simp [ne_of_gt hσ_pos, ne_of_gt hp_pos]
    rw [hm3_eq, hm5_eq]
    have hsat : ∀ (a b c d e : ℝ), c ^ 2 = e + 2 * d →
        d * (c ^ 2 + d) * a * d
          + (c ^ 4 - c ^ 2 * d + 3 * d ^ 2) * b
          + (3 * d - 2 * c ^ 2) * (b * e - a * d ^ 2)
          + (b * e ^ 2 - a * d ^ 2 * e - b * d ^ 2)
        = 2 * d * c ^ 2 * (b + a * d) := by
      intro a b c d e hsq
      have h4 : c ^ 4 = (e + 2 * d) ^ 2 := by
        calc c ^ 4 = (c ^ 2) ^ 2 := by ring
          _ = (e + 2 * d) ^ 2 := by rw [hsq]
      rw [h4, hsq]
      ring
    have hfinal := hsat A m₁ σ p s hσ_sq
    linarith
  refine ⟨h1a, h1b, h1c, ?_⟩
  -- Part (2): Two-band sum rule Eq. (4.5)
  intro Ω _ μ mSq L_W w S cap hi_wS hi_cap hS0 hScap hLW
  have hband : ∀ s : Bool,
      (∫ k, w s k * S s k ∂μ) ≤ ∫ k, max 0 (w s k) * cap s k ∂μ := by
    intro s
    refine MeasureTheory.integral_mono (hi_wS s) (hi_cap s) fun k => ?_
    have h1 : w s k * S s k ≤ max 0 (w s k) * S s k :=
      mul_le_mul_of_nonneg_right (le_max_right 0 (w s k)) (hS0 s k)
    have h2 : max 0 (w s k) * S s k ≤ max 0 (w s k) * cap s k :=
      mul_le_mul_of_nonneg_left (hScap s k) (le_max_left 0 (w s k))
    exact h1.trans h2
  linarith [hband true, hband false]

end StieltjesJ3

section StieltjesNoGo

private lemma leading_coeff_nonneg_even
    {k : ℕ} (hk : 0 < k) (lam : ℝ) (α : Fin (2 * k) → ℝ)
    (hP : ∀ x : ℝ, 0 ≤ x →
      0 ≤ lam - x + ∑ r : Fin (2 * k), α r * x ^ (2 * r.val + 2))
    (rLast : Fin (2 * k)) (hrLast : rLast.val + 1 = 2 * k) :
    0 ≤ α rLast := by
  by_contra hlt
  push Not at hlt
  have ha_pos : 0 < -α rLast := by linarith
  let M : ℝ := |lam| + 1 + ∑ r ∈ Finset.univ.erase rLast, |α r|
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    have : 0 ≤ ∑ r ∈ Finset.univ.erase rLast, |α r| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [abs_nonneg lam]
  let x : ℝ := max 2 (Real.sqrt (M / (-α rLast)) + 1)
  have hx_ge1 : 1 ≤ x := le_trans (by norm_num) (le_max_left _ _)
  have hx_pos : 0 < x := by linarith
  have hx_sq_gt : M / (-α rLast) < x ^ 2 := by
    have h1 : Real.sqrt (M / (-α rLast)) + 1 ≤ x := le_max_right _ _
    have h2 : 0 ≤ Real.sqrt (M / (-α rLast)) := Real.sqrt_nonneg _
    have h3 : Real.sqrt (M / (-α rLast)) ^ 2 = M / (-α rLast) :=
      Real.sq_sqrt (div_nonneg hM_nonneg ha_pos.le)
    nlinarith
  have hdeg_last : 2 * rLast.val + 2 = 4 * k := by omega
  have hlow_bound :
      lam - x + ∑ r ∈ Finset.univ.erase rLast, α r * x ^ (2 * r.val + 2)
        ≤ M * x ^ (4 * k - 2) := by
    have hpow_ge1 : ∀ n : ℕ, (1 : ℝ) ≤ x ^ n := fun n => one_le_pow₀ hx_ge1
    have hlam : lam ≤ |lam| * x ^ (4 * k - 2) := by
      calc lam ≤ |lam| := le_abs_self lam
        _ = |lam| * 1 := (mul_one _).symm
        _ ≤ |lam| * x ^ (4 * k - 2) := mul_le_mul_of_nonneg_left (hpow_ge1 _) (abs_nonneg _)
    have hnegx : -x ≤ 1 * x ^ (4 * k - 2) := by
      have : 0 ≤ 1 * x ^ (4 * k - 2) := by positivity
      linarith
    have hsum : ∑ r ∈ Finset.univ.erase rLast, α r * x ^ (2 * r.val + 2)
        ≤ (∑ r ∈ Finset.univ.erase rLast, |α r|) * x ^ (4 * k - 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr_ne : r ≠ rLast := Finset.ne_of_mem_erase hr
      have hr_lt : r.val < rLast.val := by
        have := r.isLt
        have : r.val ≠ rLast.val := fun h => hr_ne (Fin.ext h)
        omega
      have hexp_le : 2 * r.val + 2 ≤ 4 * k - 2 := by omega
      have hpow_le : x ^ (2 * r.val + 2) ≤ x ^ (4 * k - 2) :=
        pow_le_pow_right₀ hx_ge1 hexp_le
      calc α r * x ^ (2 * r.val + 2)
          ≤ |α r| * x ^ (2 * r.val + 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |α r| * x ^ (4 * k - 2) :=
            mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
    dsimp only [M]
    linarith
  have hP_x := hP x hx_pos.le
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rLast)] at hP_x
  rw [hdeg_last] at hP_x
  have h4k_split : x ^ (4 * k) = x ^ 2 * x ^ (4 * k - 2) := by
    rw [← pow_add]
    congr 1; omega
  have hcontra : α rLast * x ^ (4 * k) + M * x ^ (4 * k - 2) < 0 := by
    rw [h4k_split]
    have hfact : α rLast * (x ^ 2 * x ^ (4 * k - 2)) + M * x ^ (4 * k - 2)
        = (M - (-α rLast) * x ^ 2) * x ^ (4 * k - 2) := by ring
    rw [hfact]
    have hneg_fac : M - (-α rLast) * x ^ 2 < 0 := by
      have := (div_lt_iff₀ ha_pos).mp hx_sq_gt
      linarith
    exact mul_neg_of_neg_of_pos hneg_fac (by positivity)
  linarith

theorem prop_4_2_stieltjes_nogo_proof :
    (∀ (A B C lam α₁ α₃ : ℝ), 0 < A → 0 < B → B ^ 2 ≤ A * C →
      (∀ x : ℝ, 0 ≤ x → 0 ≤ lam - x + α₁ * x ^ 2 + α₃ * x ^ 4) →
      0 ≤ α₃ ∧ Real.sqrt (A * B) ≤ lam * A + α₁ * B + α₃ * C) ∧
    (∀ (k : ℕ) (Q : EvenJQuadratureData k) (lam : ℝ) (α : Fin (2 * k) → ℝ),
      (∀ x : ℝ, 0 ≤ x →
        0 ≤ lam - x + ∑ r : Fin (2 * k), α r * x ^ (2 * r.val + 2)) →
      (∀ rLast : Fin (2 * k), rLast.val + 1 = 2 * k → 0 ≤ α rLast) ∧
      (∑ j : Fin Q.m, Q.w j * Real.sqrt (Q.t j))
        ≤ lam * Q.A + ∑ r : Fin (2 * k), α r * Q.mom r) := by
  constructor
  · -- Part 1: J = 2 Stieltjes No-Go
    intro A B C lam α₁ α₃ hA hB hCS hP
    let α : Fin (2 * 1) → ℝ := fun r => if r.val = 0 then α₁ else α₃
    have hP' : ∀ x : ℝ, 0 ≤ x →
        0 ≤ lam - x + ∑ r : Fin (2 * 1), α r * x ^ (2 * r.val + 2) := by
      intro x hx
      have hsum : (∑ r : Fin (2 * 1), α r * x ^ (2 * r.val + 2))
          = α₁ * x ^ 2 + α₃ * x ^ 4 := by
        rw [Fin.sum_univ_two]
        simp [α]
      rw [hsum]
      linarith [hP x hx]
    have hα3 : 0 ≤ α₃ := by
      have h := leading_coeff_nonneg_even (k := 1) (by norm_num) lam α hP' ⟨1, by norm_num⟩ rfl
      simpa [α] using h
    refine ⟨hα3, ?_⟩
    let x0 := Real.sqrt (B / A)
    have hx0_nonneg : 0 ≤ x0 := Real.sqrt_nonneg _
    have hx0_sq : x0 ^ 2 = B / A := Real.sq_sqrt (div_nonneg hB.le hA.le)
    have hP0 := hP x0 hx0_nonneg
    have hAx0 : A * x0 = Real.sqrt (A * B) := by
      dsimp only [x0]
      rw [Real.sqrt_div hB.le, Real.sqrt_mul hA.le]
      have hne : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA)
      have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
      field_simp [hne]
      nlinarith
    have hid : lam * A + α₁ * B + α₃ * C - Real.sqrt (A * B)
        = A * (lam - x0 + α₁ * x0 ^ 2 + α₃ * x0 ^ 4) + α₃ * (C - B ^ 2 / A) := by
      have hx0_4 : x0 ^ 4 = (B / A) ^ 2 := by
        calc x0 ^ 4 = (x0 ^ 2) ^ 2 := by ring
          _ = (B / A) ^ 2 := by rw [hx0_sq]
      rw [← hAx0, hx0_sq, hx0_4]
      field_simp [ne_of_gt hA]
      ring
    have hterm1 : 0 ≤ A * (lam - x0 + α₁ * x0 ^ 2 + α₃ * x0 ^ 4) := mul_nonneg hA.le hP0
    have hterm2 : 0 ≤ α₃ * (C - B ^ 2 / A) := by
      apply mul_nonneg hα3
      have : B ^ 2 / A ≤ C := (div_le_iff₀ hA).mpr (by linarith)
      linarith
    linarith
  · -- Part 2: All-order even J = 2k parity no-go
    intro k Q lam α hP
    have hlast_nonneg : ∀ rLast : Fin (2 * k), rLast.val + 1 = 2 * k → 0 ≤ α rLast :=
      leading_coeff_nonneg_even Q.hk_pos lam α hP
    refine ⟨hlast_nonneg, ?_⟩
    let rLast : Fin (2 * k) := ⟨2 * k - 1, by have := Q.hk_pos; omega⟩
    have hrLast : rLast.val + 1 = 2 * k := by dsimp only [rLast]; have := Q.hk_pos; omega
    have hα_last : 0 ≤ α rLast := hlast_nonneg rLast hrLast
    have hsum_P : 0 ≤ ∑ j : Fin Q.m,
        Q.w j * (lam - Real.sqrt (Q.t j)
          + ∑ r : Fin (2 * k), α r * (Real.sqrt (Q.t j)) ^ (2 * r.val + 2)) := by
      refine Finset.sum_nonneg fun j _ => ?_
      exact mul_nonneg (Q.hw_pos j).le (hP (Real.sqrt (Q.t j)) (Real.sqrt_nonneg _))
    have hpow_eq : ∀ (j : Fin Q.m) (r : Fin (2 * k)),
        (Real.sqrt (Q.t j)) ^ (2 * r.val + 2) = Q.t j ^ (r.val + 1) := by
      intro j r
      have h1 : 2 * r.val + 2 = 2 * (r.val + 1) := by omega
      rw [h1, pow_mul, Real.sq_sqrt (Q.ht_nonneg j)]
    simp_rw [hpow_eq] at hsum_P
    -- Expand the double sum over j and r
    have hexp_sum :
        (∑ j : Fin Q.m, Q.w j * (lam - Real.sqrt (Q.t j)
            + ∑ r : Fin (2 * k), α r * Q.t j ^ (r.val + 1)))
        = lam * Q.A - (∑ j : Fin Q.m, Q.w j * Real.sqrt (Q.t j))
          + ∑ r : Fin (2 * k), α r * (∑ j : Fin Q.m, Q.w j * Q.t j ^ (r.val + 1)) := by
      have hstep1 : ∀ j : Fin Q.m,
          Q.w j * (lam - Real.sqrt (Q.t j) + ∑ r : Fin (2 * k), α r * Q.t j ^ (r.val + 1))
          = (Q.w j * lam - Q.w j * Real.sqrt (Q.t j))
            + ∑ r : Fin (2 * k), α r * (Q.w j * Q.t j ^ (r.val + 1)) := by
        intro j
        rw [mul_add, mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hstep1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.hmatch0,
        Finset.sum_comm]
      have hpull : ∀ r : Fin (2 * k),
          ∑ j : Fin Q.m, α r * (Q.w j * Q.t j ^ (r.val + 1))
          = α r * ∑ j : Fin Q.m, Q.w j * Q.t j ^ (r.val + 1) := fun r =>
        (Finset.mul_sum _ _ _).symm
      simp_rw [hpull]
      ring
    rw [hexp_sum] at hsum_P
    -- Compare ∑_r α_r (mom r - ∑_j w_j t_j^{r+1}) using hmatch on r ≠ rLast and hpos_top on rLast
    have hdiff_sum :
        (∑ r : Fin (2 * k), α r * Q.mom r)
          - (∑ r : Fin (2 * k), α r * (∑ j : Fin Q.m, Q.w j * Q.t j ^ (r.val + 1)))
        = α rLast * (Q.mom rLast - ∑ j : Fin Q.m, Q.w j * Q.t j ^ (2 * k)) := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single rLast]
      · rw [hrLast]; ring
      · intro r _ hr_ne
        have hr_lt : r.val + 1 < 2 * k := by
          have : r.val ≠ rLast.val := fun h => hr_ne (Fin.ext h)
          have hrl : r.val < 2 * k := r.isLt
          omega
        rw [Q.hmatch r hr_lt, sub_self]
      · intro h; exact absurd (Finset.mem_univ rLast) h
    have htop_nn : 0 ≤ α rLast * (Q.mom rLast - ∑ j : Fin Q.m, Q.w j * Q.t j ^ (2 * k)) :=
      mul_nonneg hα_last (Q.hpos_top rLast hrLast)
    linarith

end StieltjesNoGo

end HoneycombXY
