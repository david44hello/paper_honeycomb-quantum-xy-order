-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Measure theory for the sum rule

* Two complex densities with the same integrals against continuous functions have the same integrals
  over measurable sets.
* A finite measure on a product with an absolutely continuous first marginal is an integral of
  finite measures on the fibres.
* The tangent bound of the total mass of a measure on the half-line.
-/

@[expose] public section

open scoped BoundedContinuousFunction ENNReal NNReal
open MeasureTheory Filter Topology ProbabilityTheory

noncomputable section

namespace HoneycombXXZ

section SetIntegral

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [HasOuterApproxClosed Z]

/-- The integral over the preimage of a closed set is a limit of integrals against continuous
functions. -/
theorem tendsto_integral_apprSeq {X : Type*} [MeasurableSpace X] {m : Measure X} {f : X → ℂ}
    (hf : Integrable f m) {T : X → Z} (hT : Measurable T) {F : Set Z} (hF : IsClosed F) :
    Tendsto (fun n => ∫ x, ((hF.apprSeq n (T x) : ℝ) : ℂ) * f x ∂m) atTop
      (𝓝 (∫ x in T ⁻¹' F, f x ∂m)) := by
  rw [← integral_indicator (hT hF.measurableSet)]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) (fun n => ?_) hf.norm
    (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_) hf.1
    exact Complex.measurable_ofReal.comp
      (measurable_coe_nnreal_real.comp ((hF.apprSeq n).continuous.measurable.comp hT))
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (NNReal.coe_le_one.mpr (HasOuterApproxClosed.apprSeq_apply_le_one hF n (T x)))
  · have h1 := tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF) (T x)
    have h2 : Tendsto (fun n => ((hF.apprSeq n (T x) : ℝ) : ℂ) * f x) atTop
        (𝓝 (((F.indicator (fun _ => (1 : ℝ≥0)) (T x) : ℝ≥0) : ℝ) * f x)) :=
      (((Complex.continuous_ofReal.comp NNReal.continuous_coe).tendsto _).comp h1).mul_const _
    convert h2 using 2
    by_cases hx : T x ∈ F
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]

/-- Two complex densities with the same integrals against continuous functions have the same
integrals over measurable sets. -/
theorem setIntegral_eq_of_continuous {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {m₁ : Measure X₁} {m₂ : Measure X₂} {f₁ : X₁ → ℂ} {f₂ : X₂ → ℂ} (h₁ : Integrable f₁ m₁)
    (h₂ : Integrable f₂ m₂) {T₁ : X₁ → Z} {T₂ : X₂ → Z} (hT₁ : Measurable T₁) (hT₂ : Measurable T₂)
    (h : ∀ g : Z →ᵇ ℝ≥0, ∫ x, ((g (T₁ x) : ℝ) : ℂ) * f₁ x ∂m₁ = ∫ x, ((g (T₂ x) : ℝ) : ℂ) * f₂ x ∂m₂)
    {s : Set Z} (hs : MeasurableSet s) :
    ∫ x in T₁ ⁻¹' s, f₁ x ∂m₁ = ∫ x in T₂ ⁻¹' s, f₂ x ∂m₂ := by
  have huniv : ∫ x, f₁ x ∂m₁ = ∫ x, f₂ x ∂m₂ := by simpa using h 1
  induction s, hs using MeasurableSpace.induction_on_inter
    ((BorelSpace.measurable_eq (α := Z)).trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed with
  | empty => simp
  | basic F hF =>
    refine tendsto_nhds_unique (tendsto_integral_apprSeq h₁ hT₁ hF) ?_
    simp_rw [h]
    exact tendsto_integral_apprSeq h₂ hT₂ hF
  | compl t ht ih =>
    rw [Set.preimage_compl, Set.preimage_compl, setIntegral_compl (hT₁ ht) h₁,
      setIntegral_compl (hT₂ ht) h₂, ih, huniv]
  | iUnion f hd hf ih =>
    rw [Set.preimage_iUnion, Set.preimage_iUnion,
      integral_iUnion (fun i => hT₁ (hf i)) (fun i j hij => (hd hij).preimage T₁) h₁.integrableOn,
      integral_iUnion (fun i => hT₂ (hf i)) (fun i j hij => (hd hij).preimage T₂) h₂.integrableOn]
    exact tsum_congr ih

end SetIntegral

section Kernel

/-- A finite measure on a product whose first marginal is absolutely continuous is an integral of
finite measures on the fibres. -/
theorem exists_kernel_of_fst {X : Type*} [MeasurableSpace X] {ρ : Measure (X × ℝ)}
    [IsFiniteMeasure ρ] {β : Measure X} [IsFiniteMeasure β] (h : ρ.fst ≪ β) :
    ∃ L : Kernel X ℝ, IsSFiniteKernel L ∧ (∀ k, IsFiniteMeasure (L k)) ∧ ρ = β ⊗ₘ L := by
  let r : X → ℝ≥0 := fun k => (ρ.fst.rnDeriv β k).toNNReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toNNReal
  let L : Kernel X ℝ := ρ.condKernel.withDensity fun k _ => (r k : ℝ≥0∞)
  have hL : IsSFiniteKernel L := by
    change IsSFiniteKernel (ρ.condKernel.withDensity fun k _ => (r k : ℝ≥0∞))
    infer_instance
  have hrm : Measurable (Function.uncurry fun (k : X) (_ : ℝ) => (r k : ℝ≥0∞)) :=
    (hr.comp measurable_fst).coe_nnreal_ennreal
  have hdens : β.withDensity (fun k => (r k : ℝ≥0∞)) = ρ.fst := by
    refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ h)
    filter_upwards [Measure.rnDeriv_ne_top ρ.fst β] with k hk
    exact ENNReal.coe_toNNReal hk
  refine ⟨L, hL, fun k => ?_, ?_⟩
  · refine ⟨?_⟩
    rw [Kernel.withDensity_apply _ hrm, withDensity_const, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  · have h1 : β ⊗ₘ L = (β ⊗ₘ ρ.condKernel).withDensity fun p => (r p.1 : ℝ≥0∞) :=
      Measure.compProd_withDensity hrm
    have h2 : (β.withDensity fun k => (r k : ℝ≥0∞)) ⊗ₘ ρ.condKernel =
        (β ⊗ₘ ρ.condKernel).withDensity fun p => (r p.1 : ℝ≥0∞) :=
      Measure.withDensity_compProd hr.coe_nnreal_ennreal
    rw [h1, ← h2, hdens, ρ.disintegrate]

end Kernel

section Mass

/-- The tangent bound of the total mass by the first and the inverse moment. -/
theorem mass_le_tangent {μ : Measure ℝ} [IsFiniteMeasure μ] {A : ℝ} (hneg : μ (Set.Iio 0) = 0)
    (hinv : ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ ≤ ENNReal.ofReal A) (hA : 0 ≤ A)
    (h1 : Integrable (fun E : ℝ => E) μ) {γ : ℝ} (hγ : 0 < γ) :
    μ.real Set.univ ≤ (γ * ∫ E, E ∂μ + A / γ) / 2 := by
  have hae0 : ∀ᵐ E ∂μ, 0 ≤ E := by
    rw [ae_iff]
    simp only [not_le]
    exact hneg
  have hm : Measurable fun E : ℝ => (ENNReal.ofReal E)⁻¹ := by fun_prop
  -- the pointwise bound `1 ≤ (γ E + 1 / (γ E)) / 2`
  have hpt : ∀ᵐ E ∂μ, ENNReal.ofReal 2 ≤
      ENNReal.ofReal (γ * E) + ENNReal.ofReal γ⁻¹ * (ENNReal.ofReal E)⁻¹ := by
    filter_upwards [hae0] with E hE
    rcases eq_or_lt_of_le hE with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero, ENNReal.inv_zero,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hγ)).ne', add_top]
      exact le_top
    · rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_pos.mpr hγ).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : γ * E + γ⁻¹ * E⁻¹ - 2 = (γ * E - 1) ^ 2 / (γ * E) := by
        field_simp
        ring
      have h3 : 0 ≤ (γ * E - 1) ^ 2 / (γ * E) := by positivity
      linarith
  have hint0 : 0 ≤ ∫ E, E ∂μ := integral_nonneg_of_ae hae0
  have hle : ENNReal.ofReal 2 * μ Set.univ ≤ ENNReal.ofReal (γ * ∫ E, E ∂μ + A / γ) := by
    calc ENNReal.ofReal 2 * μ Set.univ = ∫⁻ _, ENNReal.ofReal 2 ∂μ := (lintegral_const _).symm
      _ ≤ ∫⁻ E, (ENNReal.ofReal (γ * E) + ENNReal.ofReal γ⁻¹ * (ENNReal.ofReal E)⁻¹) ∂μ :=
        lintegral_mono_ae hpt
      _ = ENNReal.ofReal (γ * ∫ E, E ∂μ) + ENNReal.ofReal γ⁻¹ * ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ := by
        rw [lintegral_add_right _ (hm.const_mul _), lintegral_const_mul _ hm, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (h1.const_mul γ)
            (hae0.mono fun E hE => mul_nonneg hγ.le hE)]
      _ ≤ ENNReal.ofReal (γ * ∫ E, E ∂μ) + ENNReal.ofReal γ⁻¹ * ENNReal.ofReal A := by gcongr
      _ = ENNReal.ofReal (γ * ∫ E, E ∂μ + A / γ) := by
        rw [← ENNReal.ofReal_mul (inv_pos.mpr hγ).le, ← ENNReal.ofReal_add (by positivity)
          (by positivity), div_eq_inv_mul]
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_two,
    ENNReal.toReal_ofReal (by positivity)] at h3
  change 2 * μ.real Set.univ ≤ _ at h3
  linarith

/-- The envelope of the tangents is the geometric mean. -/
theorem le_sqrt_of_tangents {x b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ γ : ℝ, 0 < γ → x ≤ (γ * b + c / γ) / 2) : x ≤ Real.sqrt (b * c) := by
  have key : ∀ ε : ℝ, 0 < ε → x ≤ Real.sqrt ((b + ε) * (c + ε)) := by
    intro ε hε
    have hb' : 0 < b + ε := by linarith
    have hc' : 0 < c + ε := by linarith
    set p := Real.sqrt (b + ε)
    set q := Real.sqrt (c + ε)
    have hp : 0 < p := Real.sqrt_pos.mpr hb'
    have hq : 0 < q := Real.sqrt_pos.mpr hc'
    have hp2 : p ^ 2 = b + ε := Real.sq_sqrt hb'.le
    have hq2 : q ^ 2 = c + ε := Real.sq_sqrt hc'.le
    have h1 := h (q / p) (by positivity)
    rw [Real.sqrt_mul hb'.le]
    refine h1.trans ?_
    have h2 : (q / p * b + c / (q / p)) / 2 ≤ (q / p * p ^ 2 + q ^ 2 / (q / p)) / 2 := by
      have h3 : q / p * b ≤ q / p * p ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hp2]; linarith
      have h4 : c / (q / p) ≤ q ^ 2 / (q / p) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [hq2]; linarith
      linarith
    refine h2.trans (le_of_eq ?_)
    change _ = p * q
    field_simp
    ring
  have hlim : Tendsto (fun ε : ℝ => Real.sqrt ((b + ε) * (c + ε))) (𝓝[>] 0)
      (𝓝 (Real.sqrt ((b + 0) * (c + 0)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [add_zero, add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

end Mass

end HoneycombXXZ
