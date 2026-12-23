-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# From finitely many moments to all moments
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

noncomputable section

namespace HoneycombXXZ

private lemma ae_nonneg_of_measure_Iio_eq_zero {μ : Measure ℝ}
    (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ E : ℝ ∂μ, 0 ≤ E := by
  rw [ae_iff]
  have hset : {E : ℝ | ¬ 0 ≤ E} = Set.Iio 0 := by
    ext E
    simp only [Set.mem_setOf_eq, Set.mem_Iio, not_le]
  rw [hset]
  exact hμ

private lemma abs_pow_ae_eq_pow {μ : Measure ℝ}
    (hμ : μ (Set.Iio 0) = 0) (n : ℕ) :
    (fun E : ℝ => |E| ^ n) =ᵐ[μ] (fun E : ℝ => E ^ n) := by
  filter_upwards [ae_nonneg_of_measure_Iio_eq_zero hμ] with E hE
  rw [abs_of_nonneg hE]

private lemma continuous_min_abs_pow (n : ℕ) (R : ℝ) :
    Continuous (fun E : ℝ => min (|E| ^ n) R) := by
  exact (continuous_abs.pow n).min continuous_const

private lemma abs_pow_sub_min_bounds (E R : ℝ) (n : ℕ) (hR : 0 < R) :
    0 ≤ |E| ^ n - min (|E| ^ n) R ∧
      |E| ^ n - min (|E| ^ n) R ≤ |E| ^ (2 * n) / R := by
  have hpow : |E| ^ (2 * n) = (|E| ^ n) ^ 2 := by
    rw [Nat.mul_comm 2 n, pow_mul]
  constructor
  · exact sub_nonneg.mpr (min_le_left _ _)
  · rw [hpow]
    by_cases hER : |E| ^ n ≤ R
    · rw [min_eq_left hER, sub_self]
      exact div_nonneg (sq_nonneg _) hR.le
    · have hRE : R ≤ |E| ^ n := le_of_lt (lt_of_not_ge hER)
      rw [min_eq_right hRE]
      apply (le_div_iff₀ hR).2
      nlinarith [sq_nonneg (|E| ^ n - R), sq_nonneg (|E| ^ n),
        sq_nonneg R]

/-- A bounded continuous truncation of an absolute power. -/
private def absPowTruncation (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun E : ℝ => min (|E| ^ n) R, continuous_min_abs_pow n R⟩ R (by
      intro x y
      rw [Real.dist_eq]
      change |min (|x| ^ n) R - min (|y| ^ n) R| ≤ R
      have hx : 0 ≤ min (|x| ^ n) R :=
        le_min (pow_nonneg (abs_nonneg x) n) hR
      have hy : 0 ≤ min (|y| ^ n) R :=
        le_min (pow_nonneg (abs_nonneg y) n) hR
      have hxR : min (|x| ^ n) R ≤ R := min_le_right _ _
      have hyR : min (|y| ^ n) R ≤ R := min_le_right _ _
      rw [abs_le]
      constructor <;> linarith)

private lemma integrable_min_abs_pow (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    Integrable (fun E : ℝ => min (|E| ^ n) R) μ := by
  exact BoundedContinuousFunction.integrable μ (absPowTruncation n R hR)

/-- The integral error of truncation is controlled by the doubled moment. -/
private lemma integral_abs_pow_sub_min_bounds {μ : Measure ℝ}
    [IsFiniteMeasure μ] (n : ℕ) {R : ℝ} (hR : 0 < R)
    (hn : Integrable (fun E : ℝ => |E| ^ n) μ)
    (h2n : Integrable (fun E : ℝ => |E| ^ (2 * n)) μ) :
    0 ≤ (∫ E, |E| ^ n ∂μ) - (∫ E, min (|E| ^ n) R ∂μ) ∧
      (∫ E, |E| ^ n ∂μ) - (∫ E, min (|E| ^ n) R ∂μ) ≤
        R⁻¹ * (∫ E, |E| ^ (2 * n) ∂μ) := by
  have htr := integrable_min_abs_pow μ n R hR.le
  constructor
  · rw [← integral_sub hn htr]
    exact integral_nonneg (fun E => (abs_pow_sub_min_bounds E R n hR).1)
  · rw [← integral_sub hn htr]
    calc
      (∫ E, |E| ^ n - min (|E| ^ n) R ∂μ)
          ≤ ∫ E, R⁻¹ * |E| ^ (2 * n) ∂μ := by
            apply integral_mono_ae (hn.sub htr) (h2n.const_mul R⁻¹)
            filter_upwards [] with E
            change |E| ^ n - min (|E| ^ n) R ≤ R⁻¹ * |E| ^ (2 * n)
            rw [← div_eq_inv_mul]
            exact (abs_pow_sub_min_bounds E R n hR).2
      _ = R⁻¹ * (∫ E, |E| ^ (2 * n) ∂μ) := by
        rw [integral_const_mul]

private lemma tendsto_integral_min_abs_pow
    {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ atTop (𝓝 ν)) (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    Tendsto
      (fun k : ℕ => ∫ E, min (|E| ^ n) R ∂(μ k : Measure ℝ))
      atTop (𝓝 (∫ E, min (|E| ^ n) R ∂(ν : Measure ℝ))) := by
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
    (absPowTruncation n R hR)

/-- An eventual moment bound passes to every bounded truncation of a weak limit. -/
private lemma integral_min_abs_pow_le_of_tendsto
    {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ atTop (𝓝 ν)) (n : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (C : ℝ)
    (hbound : ∀ᶠ k : ℕ in atTop,
      Integrable (fun E : ℝ => |E| ^ n) (μ k : Measure ℝ) ∧
        (∫ E, |E| ^ n ∂(μ k : Measure ℝ)) ≤ C) :
    (∫ E, min (|E| ^ n) R ∂(ν : Measure ℝ)) ≤ C := by
  apply le_of_tendsto (tendsto_integral_min_abs_pow hμ n R hR)
  filter_upwards [hbound] with k hk
  calc
    (∫ E, min (|E| ^ n) R ∂(μ k : Measure ℝ))
        ≤ ∫ E, |E| ^ n ∂(μ k : Measure ℝ) := by
          apply integral_mono_ae
            (integrable_min_abs_pow (μ k : Measure ℝ) n R hR) hk.1
          filter_upwards [] with E
          exact min_le_left (|E| ^ n) R
    _ ≤ C := hk.2

private lemma measure_Iio_eq_zero_of_tendsto
    {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hsupp : ∀ k : ℕ, (μ k : Measure ℝ) (Set.Iio 0) = 0)
    (hlim : Tendsto μ atTop (𝓝 ν)) :
    (ν : Measure ℝ) (Set.Iio 0) = 0 := by
  apply le_antisymm ?_ (by positivity)
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    (isOpen_Iio : IsOpen (Set.Iio (0 : ℝ)))
  simpa only [hsupp, liminf_const] using hle

private lemma exists_probabilityMeasure_subseq_of_isTightMeasureSet
    (μ : ℕ → ProbabilityMeasure ℝ)
    (htight : IsTightMeasureSet
      (Set.range (fun k : ℕ => (μ k : Measure ℝ)))) :
    ∃ ν : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  have hset :
      ((fun p : ProbabilityMeasure ℝ => (p : Measure ℝ)) '' Set.range μ) =
        Set.range (fun k : ℕ => (μ k : Measure ℝ)) := by
    ext η
    constructor
    · rintro ⟨p, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨μ k, Set.mem_range_self k, rfl⟩
  have htight' : IsTightMeasureSet
      ((fun p : ProbabilityMeasure ℝ => (p : Measure ℝ)) '' Set.range μ) := by
    rw [hset]
    exact htight
  have hcompact : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet htight'
  have hmem : ∀ k : ℕ, μ k ∈ closure (Set.range μ) := by
    intro k
    exact subset_closure (Set.mem_range_self k)
  obtain ⟨ν, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hmem
  exact ⟨ν, φ, hφ, hlim⟩

/-- A uniform first absolute moment bound gives tightness on the real line. -/
private lemma isTightMeasureSet_of_bounded_first_abs_moment
    (μ : ℕ → Measure ℝ)
    (hprob : ∀ k : ℕ, IsProbabilityMeasure (μ k))
    (C : ℝ)
    (hint : ∀ k : ℕ, Integrable (fun E : ℝ => |E|) (μ k))
    (hbound : ∀ k : ℕ, (∫ E, |E| ∂μ k) ≤ C) :
    IsTightMeasureSet (Set.range μ) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · refine ⟨∅, isCompact_empty, ?_⟩
    intro η hη
    rw [hεtop]
    exact le_top
  have hεreal : 0 < ε.toReal :=
    ENNReal.toReal_pos (ne_of_gt hε) hεtop
  let R : ℝ := (|C| + 1) / ε.toReal
  have hR : 0 < R := by
    dsimp [R]
    exact div_pos (by positivity) hεreal
  have hReq : R * ε.toReal = |C| + 1 := by
    dsimp [R]
    exact div_mul_cancel₀ _ (ne_of_gt hεreal)
  refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
  rintro η ⟨k, rfl⟩
  letI : IsProbabilityMeasure (μ k) := hprob k
  let A : Set ℝ := (Set.Icc (-R) R)ᶜ
  have hA : MeasurableSet A := isClosed_Icc.measurableSet.compl
  have htest : Integrable (A.indicator (fun _ : ℝ => R)) (μ k) :=
    (integrable_const R).indicator hA
  have hpoint : ∀ E : ℝ, A.indicator (fun _ : ℝ => R) E ≤ |E| := by
    intro E
    by_cases hE : E ∈ A
    · rw [Set.indicator_of_mem hE]
      by_contra hle
      have hlt : |E| < R := lt_of_not_ge hle
      have hmem : E ∈ Set.Icc (-R) R :=
        ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
      exact hE hmem
    · rw [Set.indicator_of_notMem hE]
      exact abs_nonneg E
  have hmark : (μ k A).toReal * R ≤ C := by
    calc
      (μ k A).toReal * R
          = ∫ E, A.indicator (fun _ : ℝ => R) E ∂μ k := by
            rw [integral_indicator hA]
            simp [integral_const, Measure.real, smul_eq_mul]
      _ ≤ ∫ E, |E| ∂μ k := integral_mono htest (hint k) hpoint
      _ ≤ C := hbound k
  have hmreal : (μ k A).toReal ≤ ε.toReal := by
    refine le_of_mul_le_mul_right ?_ hR
    calc
      (μ k A).toReal * R ≤ C := hmark
      _ ≤ ε.toReal * R := by
        rw [mul_comm ε.toReal R, hReq]
        linarith [le_abs_self C]
  change μ k A ≤ ε
  calc
    μ k A = ENNReal.ofReal (μ k A).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top (μ k) A)).symm
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hmreal
    _ = ε := ENNReal.ofReal_toReal hεtop

/-- Uniform bounds on all bounded truncations imply integrability and the same bound. -/
private lemma integrable_abs_pow_of_truncation_bound
    (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (C : ℝ)
    (hbound : ∀ R : ℝ, 0 ≤ R →
      (∫ E, min (|E| ^ n) R ∂μ) ≤ C) :
    Integrable (fun E : ℝ => |E| ^ n) μ ∧
      (∫ E, |E| ^ n ∂μ) ≤ C := by
  have hCnonneg : 0 ≤ C := by
    exact (integral_nonneg (fun E : ℝ =>
      le_min (pow_nonneg (abs_nonneg E) n) (le_refl (0 : ℝ)))).trans
        (hbound 0 le_rfl)
  have hEq (E : ℝ) :
      (⨆ j : ℕ, ENNReal.ofReal (min (|E| ^ n) (j : ℝ))) =
        ENNReal.ofReal (|E| ^ n) := by
    apply le_antisymm
    · exact iSup_le (fun j =>
        ENNReal.ofReal_le_ofReal (min_le_left (|E| ^ n) (j : ℝ)))
    · obtain ⟨j, hj⟩ := exists_nat_ge (|E| ^ n)
      calc
        ENNReal.ofReal (|E| ^ n)
            = ENNReal.ofReal (min (|E| ^ n) (j : ℝ)) := by
                rw [min_eq_left hj]
        _ ≤ ⨆ j : ℕ, ENNReal.ofReal (min (|E| ^ n) (j : ℝ)) :=
          le_iSup (fun j : ℕ =>
            ENNReal.ofReal (min (|E| ^ n) (j : ℝ))) j
  have hmeas : ∀ j : ℕ,
      Measurable (fun E : ℝ => ENNReal.ofReal (min (|E| ^ n) (j : ℝ))) := by
    intro j
    exact ENNReal.measurable_ofReal.comp
      (continuous_min_abs_pow n (j : ℝ)).measurable
  have hmono : Monotone
      (fun j : ℕ => fun E : ℝ => ENNReal.ofReal (min (|E| ^ n) (j : ℝ))) := by
    intro i j hij E
    apply ENNReal.ofReal_le_ofReal
    exact min_le_min le_rfl (by exact_mod_cast hij)
  have hsup :
      (∫⁻ E, ENNReal.ofReal (|E| ^ n) ∂μ) =
        ⨆ j : ℕ, ∫⁻ E, ENNReal.ofReal (min (|E| ^ n) (j : ℝ)) ∂μ := by
    calc
      (∫⁻ E, ENNReal.ofReal (|E| ^ n) ∂μ)
          = ∫⁻ E, ⨆ j : ℕ,
              ENNReal.ofReal (min (|E| ^ n) (j : ℝ)) ∂μ := by
                apply lintegral_congr_ae
                exact Filter.Eventually.of_forall (fun E => (hEq E).symm)
      _ = _ := lintegral_iSup hmeas hmono
  have hlin :
      (∫⁻ E, ENNReal.ofReal (|E| ^ n) ∂μ) ≤ ENNReal.ofReal C := by
    rw [hsup]
    refine iSup_le (fun j => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_min_abs_pow μ n (j : ℝ) (Nat.cast_nonneg j))
      (Filter.Eventually.of_forall (fun E : ℝ =>
        le_min (pow_nonneg (abs_nonneg E) n) (Nat.cast_nonneg j)))]
    exact ENNReal.ofReal_le_ofReal (hbound (j : ℝ) (Nat.cast_nonneg j))
  have hae : ∀ᵐ E : ℝ ∂μ, 0 ≤ |E| ^ n :=
    Filter.Eventually.of_forall (fun E => pow_nonneg (abs_nonneg E) n)
  have hi : Integrable (fun E : ℝ => |E| ^ n) μ := by
    refine ⟨(continuous_abs.pow n).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal hae).2
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  have hlin' :
      ENNReal.ofReal (∫ E, |E| ^ n ∂μ) ≤ ENNReal.ofReal C := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hae]
    exact hlin
  have hreal := ENNReal.toReal_mono
    (ENNReal.ofReal_ne_top : ENNReal.ofReal C ≠ ⊤) hlin'
  simpa only [
    ENNReal.toReal_ofReal (integral_nonneg
      (fun E : ℝ => pow_nonneg (abs_nonneg E) n)),
    ENNReal.toReal_ofReal hCnonneg] using hreal

/-- Weak convergence and an eventual doubled-moment bound give moment convergence. -/
private lemma tendsto_integral_abs_pow_of_tendsto
    {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ atTop (𝓝 ν)) (n : ℕ)
    (hn : Integrable (fun E : ℝ => |E| ^ n) (ν : Measure ℝ))
    (h2n : Integrable (fun E : ℝ => |E| ^ (2 * n)) (ν : Measure ℝ))
    (C : ℝ)
    (hbound : ∀ᶠ k : ℕ in atTop,
      Integrable (fun E : ℝ => |E| ^ n) (μ k : Measure ℝ) ∧
      Integrable (fun E : ℝ => |E| ^ (2 * n)) (μ k : Measure ℝ) ∧
        (∫ E, |E| ^ (2 * n) ∂(μ k : Measure ℝ)) ≤ C) :
    Tendsto (fun k : ℕ => ∫ E, |E| ^ n ∂(μ k : Measure ℝ))
      atTop (𝓝 (∫ E, |E| ^ n ∂(ν : Measure ℝ))) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let D : ℝ := ∫ E, |E| ^ (2 * n) ∂(ν : Measure ℝ)
  let R : ℝ := 2 * (|C| + |D| + 1) / ε
  have hR : 0 < R := by
    dsimp [R]
    exact div_pos (by positivity) hε
  have hReq : (ε / 2) * R = |C| + |D| + 1 := by
    dsimp [R]
    field_simp [ne_of_gt hε] <;> ring
  have hsmall : R⁻¹ * (C + D) < ε / 2 := by
    rw [← div_eq_inv_mul]
    apply (div_lt_iff₀ hR).2
    rw [hReq]
    linarith [le_abs_self C, le_abs_self D]
  have htrunc := Metric.tendsto_nhds.mp
    (tendsto_integral_min_abs_pow hμ n R hR.le)
    (ε / 2) (half_pos hε)
  filter_upwards [hbound, htrunc] with k hk hdist
  have herrk := integral_abs_pow_sub_min_bounds
    (μ := (μ k : Measure ℝ)) n hR hk.1 hk.2.1
  have herrν := integral_abs_pow_sub_min_bounds
    (μ := (ν : Measure ℝ)) n hR hn h2n
  have hupperk :
      (∫ E, |E| ^ n ∂(μ k : Measure ℝ)) -
          (∫ E, min (|E| ^ n) R ∂(μ k : Measure ℝ)) ≤
        R⁻¹ * C :=
    herrk.2.trans
      (mul_le_mul_of_nonneg_left hk.2.2 (inv_nonneg.mpr hR.le))
  have hupperν :
      (∫ E, |E| ^ n ∂(ν : Measure ℝ)) -
          (∫ E, min (|E| ^ n) R ∂(ν : Measure ℝ)) ≤
        R⁻¹ * D := herrν.2
  have hdiff :
      |(∫ E, |E| ^ n ∂(μ k : Measure ℝ)) -
          (∫ E, |E| ^ n ∂(ν : Measure ℝ))| ≤
        R⁻¹ * (C + D) +
          |(∫ E, min (|E| ^ n) R ∂(μ k : Measure ℝ)) -
            (∫ E, min (|E| ^ n) R ∂(ν : Measure ℝ))| := by
    rw [mul_add]
    apply abs_le.mpr
    constructor <;>
      linarith [herrk.1, herrν.1, hupperk, hupperν,
        le_abs_self
          ((∫ E, min (|E| ^ n) R ∂(μ k : Measure ℝ)) -
            (∫ E, min (|E| ^ n) R ∂(ν : Measure ℝ))),
        neg_abs_le
          ((∫ E, min (|E| ^ n) R ∂(μ k : Measure ℝ)) -
            (∫ E, min (|E| ^ n) R ∂(ν : Measure ℝ)))]
  rw [Real.dist_eq] at hdist ⊢
  exact lt_of_le_of_lt hdiff (by linarith)

/--
The analytic compactness step. The first absolute moment is bounded along the
whole sequence, while each higher absolute moment is bounded along a tail.
-/
private theorem exists_subseq_measure_of_bounded_abs_moments
    (μ : ℕ → Measure ℝ)
    (hprob : ∀ k : ℕ, IsProbabilityMeasure (μ k))
    (hsupp : ∀ k : ℕ, μ k (Set.Iio 0) = 0)
    (hbound : ∀ n : ℕ, ∃ C : ℝ, ∀ k : ℕ, n ≤ k + 1 →
      Integrable (fun E : ℝ => |E| ^ n) (μ k) ∧
        (∫ E, |E| ^ n ∂μ k) ≤ C) :
    ∃ «μ∞» : Measure ℝ, IsProbabilityMeasure «μ∞» ∧
      «μ∞» (Set.Iio 0) = 0 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ n : ℕ, Integrable (fun E : ℝ => |E| ^ n) «μ∞» ∧
          Tendsto (fun k : ℕ => ∫ E, |E| ^ n ∂μ (φ k))
            atTop (𝓝 (∫ E, |E| ^ n ∂«μ∞»)) := by
  classical
  let p : ℕ → ProbabilityMeasure ℝ := fun k => ⟨μ k, hprob k⟩
  obtain ⟨C1, hC1⟩ := hbound 1
  have htight : IsTightMeasureSet
      (Set.range (fun k : ℕ => (p k : Measure ℝ))) := by
    change IsTightMeasureSet (Set.range μ)
    apply isTightMeasureSet_of_bounded_first_abs_moment μ hprob C1
    · intro k
      simpa only [pow_one] using (hC1 k (by omega)).1
    · intro k
      simpa only [pow_one] using (hC1 k (by omega)).2
  obtain ⟨q, φ, hφ, hlim⟩ :=
    exists_probabilityMeasure_subseq_of_isTightMeasureSet p htight
  have hpweak : Tendsto (fun k : ℕ => p (φ k)) atTop (𝓝 q) := hlim
  have hφ_ge : ∀ k : ℕ, k ≤ φ k := by
    intro k
    induction k with
    | zero =>
        exact Nat.zero_le _
    | succ k ih =>
        exact Nat.succ_le_of_lt
          (lt_of_le_of_lt ih (hφ (Nat.lt_succ_self k)))
  have hqsupp : (q : Measure ℝ) (Set.Iio 0) = 0 :=
    measure_Iio_eq_zero_of_tendsto
      (μ := fun k : ℕ => p (φ k)) (ν := q)
      (fun k => hsupp (φ k)) hpweak
  have htail (n : ℕ) :
      ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
        Integrable (fun E : ℝ => |E| ^ n) (p (φ k) : Measure ℝ) ∧
          (∫ E, |E| ^ n ∂(p (φ k) : Measure ℝ)) ≤ C := by
    obtain ⟨C, hC⟩ := hbound n
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop n] with k hk
    exact hC (φ k) (by have := hφ_ge k; omega)
  have hqint (n : ℕ) :
      Integrable (fun E : ℝ => |E| ^ n) (q : Measure ℝ) := by
    obtain ⟨C, hC⟩ := htail n
    exact (integrable_abs_pow_of_truncation_bound (q : Measure ℝ) n C
      (fun R hR =>
        integral_min_abs_pow_le_of_tendsto hpweak n R hR C hC)).1
  refine ⟨(q : Measure ℝ), by infer_instance, hqsupp, φ, hφ, ?_⟩
  intro n
  refine ⟨hqint n, ?_⟩
  obtain ⟨Cn, hnTail⟩ := htail n
  obtain ⟨C2n, h2nTail⟩ := htail (2 * n)
  apply tendsto_integral_abs_pow_of_tendsto hpweak n
    (hqint n) (hqint (2 * n)) C2n
  filter_upwards [hnTail, h2nTail] with k hk hk2
  exact ⟨hk.1, hk2.1, hk2.2⟩

/-- If for every `N` there is a probability measure on `[0, ∞)` with the moments `m n` for `n ≤ N`,
then there is one with all moments `m n`. -/
theorem exists_measure_of_finite_moments (m : ℕ → ℝ)
    (h : ∀ N : ℕ, ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      ∀ n ≤ N, Integrable (fun E : ℝ => E ^ n) μ ∧ ∫ E, E ^ n ∂μ = m n) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      ∀ n : ℕ, Integrable (fun E : ℝ => E ^ n) μ ∧ ∫ E, E ^ n ∂μ = m n := by
  classical
  choose μ hprob hsupp hmom using h
  let ν : ℕ → Measure ℝ := fun k => μ (k + 1)
  have hνprob : ∀ k : ℕ, IsProbabilityMeasure (ν k) := by
    intro k
    exact hprob (k + 1)
  have hνsupp : ∀ k : ℕ, ν k (Set.Iio 0) = 0 := by
    intro k
    exact hsupp (k + 1)
  have hνmom (k n : ℕ) (hn : n ≤ k + 1) :
      Integrable (fun E : ℝ => |E| ^ n) (ν k) ∧
        (∫ E, |E| ^ n ∂ν k) = m n := by
    have hp := hmom (k + 1) n hn
    have hae := abs_pow_ae_eq_pow (hνsupp k) n
    exact ⟨hp.1.congr hae.symm, (integral_congr_ae hae).trans hp.2⟩
  have hbound : ∀ n : ℕ, ∃ C : ℝ, ∀ k : ℕ, n ≤ k + 1 →
      Integrable (fun E : ℝ => |E| ^ n) (ν k) ∧
        (∫ E, |E| ^ n ∂ν k) ≤ C := by
    intro n
    refine ⟨m n, ?_⟩
    intro k hk
    exact ⟨(hνmom k n hk).1, (hνmom k n hk).2.le⟩
  obtain ⟨«μ∞», «h∞prob», «h∞supp», φ, hφ, hlim⟩ :=
    exists_subseq_measure_of_bounded_abs_moments ν hνprob hνsupp hbound
  have hφ_ge : ∀ k : ℕ, k ≤ φ k := by
    intro k
    induction k with
    | zero =>
        exact Nat.zero_le _
    | succ k ih =>
        exact Nat.succ_le_of_lt
          (lt_of_le_of_lt ih (hφ (Nat.lt_succ_self k)))
  refine ⟨«μ∞», «h∞prob», «h∞supp», ?_⟩
  intro n
  have hae := abs_pow_ae_eq_pow «h∞supp» n
  have hev :
      (fun k : ℕ => ∫ E, |E| ^ n ∂ν (φ k)) =ᶠ[atTop]
        (fun _ : ℕ => m n) := by
    filter_upwards [eventually_ge_atTop n] with k hk
    have hkφ := hφ_ge k
    exact (hνmom (φ k) n (by omega)).2
  have hconst :
      Tendsto (fun k : ℕ => ∫ E, |E| ^ n ∂ν (φ k))
        atTop (𝓝 (m n)) :=
    (tendsto_congr' hev).2 tendsto_const_nhds
  refine ⟨(hlim n).1.congr hae, ?_⟩
  calc
    (∫ E, E ^ n ∂«μ∞») = ∫ E, |E| ^ n ∂«μ∞» :=
      (integral_congr_ae hae).symm
    _ = m n := tendsto_nhds_unique (hlim n).2 hconst

end HoneycombXXZ
