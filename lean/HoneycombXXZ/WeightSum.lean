-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StatementsA
public import HoneycombXXZ.LocalFacts

/-!
# The sum rule for a band-diagonal weight
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

private lemma weightSum_phase_zero (R : Cell) :
    phase (0, 0) R = 1 := by
  simp [phase]

private lemma weightSum_phase_norm (k : ℝ × ℝ) (R : Cell) :
    ‖phase k R‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private lemma weightSum_summable_symbol_terms
    (W : Weight) (k : ℝ × ℝ) (α β : Bool) :
    Summable (fun R : Cell => phase k R * (W.kernel R α β : ℂ)) := by
  apply Summable.of_norm
  simpa [norm_mul, weightSum_phase_norm, Real.norm_eq_abs] using W.summable α β

private lemma weightSum_band_nonneg
    {ω : State} {a : Comp} {m : ℝ}
    {S : ℝ × ℝ → Matrix Bool Bool ℂ}
    (hS : IsRegularStructureFactor ω a m S)
    (s : Bool) (k : ℝ × ℝ) :
    0 ≤ bandValue s k (S k) := by
  unfold bandValue
  have hM := hS.posSemidef k
  first
  | exact hM.dotProduct_mulVec_nonneg (bandVector s k)
  | exact
      (RCLike.nonneg_iff.mp
        (hM.dotProduct_mulVec_nonneg (bandVector s k))).1
  | have hp : (0 : ℂ) ≤
        star (bandVector s k) ⬝ᵥ S k *ᵥ bandVector s k := by
      simpa [Finsupp.sum_fintype, Matrix.mulVec, dotProduct,
        Finset.mul_sum, mul_assoc] using
        hM.2 (Finsupp.equivFunOnFinite.symm (bandVector s k))
    exact (RCLike.nonneg_iff.mp hp).1

private lemma weightSum_mul_le_clipped
    {w x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    w * x ≤ max 0 w * y := by
  calc
    w * x ≤ max 0 w * x :=
      mul_le_mul_of_nonneg_right (le_max_right 0 w) hx
    _ ≤ max 0 w * y :=
      mul_le_mul_of_nonneg_left hxy (le_max_left 0 w)

private lemma weightSum_correlation_insert
    {ω : State} {a : Comp} {m : ℝ}
    {S : ℝ × ℝ → Matrix Bool Bool ℂ}
    (hS : IsRegularStructureFactor ω a m S)
    (W : Weight) :
    W.correlation ω a =
      1 / 2 * ∑' R : Cell, ∑ α : Bool, ∑ β : Bool,
        W.kernel R α β *
          (m + (∫ k, phase k R * S k α β ∂bzMeasure).re) := by
  unfold Weight.correlation
  simp_rw [hS.correlation, Complex.add_re, Complex.ofReal_re]

private lemma weightSum_sum_bool {M : Type*} [AddCommMonoid M]
    (f : Bool → M) :
    (∑ b : Bool, f b) = f false + f true := by
  simp [Fintype.sum_bool, add_comm]

private lemma weightSum_summable_kernel (W : Weight) (α β : Bool) :
    Summable (fun R : Cell => W.kernel R α β) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs] using W.summable α β

private lemma weightSum_continuous_phase (R : Cell) :
    Continuous (fun k : ℝ × ℝ => phase k R) := by
  unfold phase
  fun_prop

private lemma weightSum_blochF_zero :
    blochF (0, 0) = 3 := by
  norm_num [blochF, weightSum_phase_zero]

private lemma weightSum_bandVector_zero (α : Bool) :
    bandVector true (0, 0) α = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  cases α <;>
    norm_num [bandVector, bandSign, weightSum_blochF_zero]

private lemma weightSum_bandValue_zero (M : Matrix Bool Bool ℂ) :
    bandValue true (0, 0) M =
      1 / 2 * ∑ α : Bool, ∑ β : Bool, (M α β).re := by
  have hr : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    bandValue true (0, 0) M =
        (1 / Real.sqrt 2 : ℝ) ^ 2 *
          ∑ α : Bool, ∑ β : Bool, (M α β).re := by
      simp [bandValue, Matrix.mulVec, dotProduct,
        weightSum_bandVector_zero, weightSum_sum_bool,
        Complex.mul_re, Complex.add_re] <;>
        ring_nf <;>
        norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
        ring
    _ = _ := by rw [hr]

private lemma weightSum_symbol_zero_re (W : Weight) (α β : Bool) :
    (W.symbol (0, 0) β α).re = ∑' R : Cell, W.kernel R α β := by
  change
    (∑' R : Cell, phase (0, 0) R * (W.kernel R α β : ℂ)).re =
      ∑' R : Cell, W.kernel R α β
  rw [Complex.re_tsum
    (weightSum_summable_symbol_terms W (0, 0) α β)]
  simp only [weightSum_phase_zero, one_mul, Complex.ofReal_re]

private lemma weightSum_kernel_normalized
    (W : Weight) (hW : W.IsBandDiagonal) :
    1 / 2 * ∑ α : Bool, ∑ β : Bool,
      ∑' R : Cell, W.kernel R α β = 1 := by
  have hn := hW.normalized
  rw [weightSum_bandValue_zero] at hn
  simp_rw [weightSum_symbol_zero_re] at hn
  simp only [weightSum_sum_bool] at hn ⊢
  linarith only [hn]

/-- Entrywise interchange of the spatial series and the Bochner integral. -/
private lemma weightSum_entry_fourier
    (W : Weight) (S : ℝ × ℝ → Matrix Bool Bool ℂ)
    (α β : Bool)
    (hS : Integrable (fun k => S k α β) bzMeasure) :
    HasSum
      (fun R : Cell =>
        (W.kernel R α β : ℂ) *
          ∫ k, phase k R * S k α β ∂bzMeasure)
      (∫ k, W.symbol k β α * S k α β ∂bzMeasure) := by
  let F : Cell → (ℝ × ℝ) → ℂ :=
    fun R k => phase k R * (W.kernel R α β : ℂ) * S k α β
  have hFnorm (R : Cell) (k : ℝ × ℝ) :
      ‖F R k‖ = |W.kernel R α β| * ‖S k α β‖ := by
    simp [F, norm_mul, weightSum_phase_norm, Real.norm_eq_abs]
  have hFint (R : Cell) : Integrable (F R) bzMeasure := by
    refine (hS.norm.const_mul |W.kernel R α β|).mono' ?_ ?_
    · exact
        ((weightSum_continuous_phase R).mul_const
          (W.kernel R α β : ℂ)).aestronglyMeasurable.mul
            hS.aestronglyMeasurable
    · filter_upwards [] with k
      exact le_of_eq (hFnorm R k)
  have hNormIntegral (R : Cell) :
      (∫ k, ‖F R k‖ ∂bzMeasure) =
        |W.kernel R α β| * ∫ k, ‖S k α β‖ ∂bzMeasure := by
    simp only [hFnorm, integral_const_mul]
  have hFsum :
      Summable (fun R : Cell => ∫ k, ‖F R k‖ ∂bzMeasure) := by
    simp_rw [hNormIntegral]
    exact (W.summable α β).mul_right _
  have hFourier :=
    hasSum_integral_of_summable_integral_norm hFint hFsum
  have hpoint (k : ℝ × ℝ) :
      (∑' R : Cell, F R k) = W.symbol k β α * S k α β := by
    exact
      ((weightSum_summable_symbol_terms W k α β).hasSum.mul_right
        (S k α β)).tsum_eq
  have hlim :
      (∫ k, (∑' R : Cell, F R k) ∂bzMeasure) =
        ∫ k, W.symbol k β α * S k α β ∂bzMeasure := by
    apply integral_congr_ae
    filter_upwards [] with k
    exact hpoint k
  have hI (R : Cell) :
      (∫ k, F R k ∂bzMeasure) =
        (W.kernel R α β : ℂ) *
          ∫ k, phase k R * S k α β ∂bzMeasure := by
    calc
      (∫ k, F R k ∂bzMeasure) =
          ∫ k, (W.kernel R α β : ℂ) *
            (phase k R * S k α β) ∂bzMeasure := by
        apply integral_congr_ae
        filter_upwards [] with k
        dsimp [F]
        ring
      _ = _ := integral_const_mul _ _
  rw [hlim] at hFourier
  simpa only [hI] using hFourier

private lemma weightSum_entry_fourier_re
    (W : Weight) (S : ℝ × ℝ → Matrix Bool Bool ℂ)
    (α β : Bool)
    (hS : Integrable (fun k => S k α β) bzMeasure) :
    HasSum
      (fun R : Cell =>
        W.kernel R α β *
          (∫ k, phase k R * S k α β ∂bzMeasure).re)
      (∫ k, W.symbol k β α * S k α β ∂bzMeasure).re := by
  have h := weightSum_entry_fourier W S α β hS
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using Complex.hasSum_re h

/-- The normalized atom and the regular Fourier contribution, before changing basis. -/
private lemma weightSum_correlation_fourier
    {ω : State} {a : Comp} {m : ℝ}
    {S : ℝ × ℝ → Matrix Bool Bool ℂ}
    (hS : IsRegularStructureFactor ω a m S)
    (W : Weight) (hW : W.IsBandDiagonal) :
    W.correlation ω a =
      m + 1 / 2 * ∑ α : Bool, ∑ β : Bool,
        (∫ k, W.symbol k β α * S k α β ∂bzMeasure).re := by
  have hentry (α β : Bool) :
      HasSum
        (fun R : Cell =>
          W.kernel R α β *
            (m + (∫ k, phase k R * S k α β ∂bzMeasure).re))
        ((∑' R : Cell, W.kernel R α β) * m +
          (∫ k, W.symbol k β α * S k α β ∂bzMeasure).re) := by
    simpa only [mul_add] using
      (((weightSum_summable_kernel W α β).hasSum.mul_right m).add
        (weightSum_entry_fourier_re W S α β (hS.integrable α β)))
  have hsum :=
    ((hentry false false).add (hentry false true)).add
      ((hentry true false).add (hentry true true))
  have hn := weightSum_kernel_normalized W hW
  have hm := congrArg (fun x : ℝ => m * x) hn
  rw [weightSum_correlation_insert hS W]
  simp only [weightSum_sum_bool]
  rw [hsum.tsum_eq]
  simp only [weightSum_sum_bool] at hm
  nlinarith only [hm]

private lemma weightSum_continuous_symbol
    (W : Weight) (α β : Bool) :
    Continuous (fun k : ℝ × ℝ => W.symbol k β α) := by
  change Continuous (fun k : ℝ × ℝ =>
    ∑' R : Cell, phase k R * (W.kernel R α β : ℂ))
  apply continuous_tsum
    (fun R => (weightSum_continuous_phase R).mul_const
      (W.kernel R α β : ℂ))
    (W.summable α β)
  intro R k
  simp [norm_mul, weightSum_phase_norm, Real.norm_eq_abs]

private lemma weightSum_symbol_bound
    (W : Weight) (k : ℝ × ℝ) (α β : Bool) :
    ‖W.symbol k β α‖ ≤ ∑' R : Cell, |W.kernel R α β| := by
  have hn :
      Summable (fun R : Cell =>
        ‖phase k R * (W.kernel R α β : ℂ)‖) := by
    simpa [norm_mul, weightSum_phase_norm, Real.norm_eq_abs] using
      W.summable α β
  change
    ‖∑' R : Cell, phase k R * (W.kernel R α β : ℂ)‖ ≤
      ∑' R : Cell, |W.kernel R α β|
  simpa [norm_mul, weightSum_phase_norm, Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm hn

private lemma weightSum_entry_product_integrable
    (W : Weight) (S : ℝ × ℝ → Matrix Bool Bool ℂ)
    (hInt : ∀ α β, Integrable (fun k => S k α β) bzMeasure)
    (α β : Bool) :
    Integrable (fun k => W.symbol k β α * S k α β) bzMeasure := by
  exact (hInt α β).bdd_mul
    (weightSum_continuous_symbol W α β).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => weightSum_symbol_bound W k α β)

private lemma weightSum_continuous_blochF :
    Continuous blochF := by
  change Continuous (fun k : ℝ × ℝ =>
    1 + phase k (1, 0) + phase k (0, 1))
  exact
    (continuous_const.add (weightSum_continuous_phase (1, 0))).add
      (weightSum_continuous_phase (0, 1))

private lemma weightSum_measurable_bandVector (s α : Bool) :
    Measurable (fun k : ℝ × ℝ => bandVector s k α) := by
  have hf : Measurable blochF := weightSum_continuous_blochF.measurable
  have hzero : MeasurableSet {k : ℝ × ℝ | blochF k = 0} :=
    (isClosed_eq weightSum_continuous_blochF continuous_const).measurableSet
  have hstar : Measurable (fun k : ℝ × ℝ => star (blochF k)) :=
    continuous_star.measurable.comp hf
  have hdiv :
      Measurable (fun k : ℝ × ℝ =>
        star (blochF k) / (‖blochF k‖ : ℂ)) :=
    hstar.div (Complex.continuous_ofReal.measurable.comp hf.norm)
  have hp :
      Measurable (fun k : ℝ × ℝ =>
        if blochF k = 0 then (1 : ℂ)
        else star (blochF k) / (‖blochF k‖ : ℂ)) := by
    first
    | exact Measurable.ite hzero measurable_const hdiv
    | exact measurable_const.ite hzero hdiv
    | exact measurable_const.ite hdiv hzero
  cases α with
  | false =>
      change Measurable (fun _ : ℝ × ℝ =>
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * 1)
      exact measurable_const
  | true =>
      change Measurable (fun k : ℝ × ℝ =>
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((bandSign s : ℂ) *
            (if blochF k = 0 then (1 : ℂ)
             else star (blochF k) / (‖blochF k‖ : ℂ))))
      exact measurable_const.mul (measurable_const.mul hp)

private lemma weightSum_bandVector_norm
    (s : Bool) (k : ℝ × ℝ) (α : Bool) :
    ‖bandVector s k α‖ = |1 / Real.sqrt 2| := by
  have hsign : ‖(bandSign s : ℂ)‖ = 1 := by
    cases s <;> norm_num [bandSign]
  have hphase :
      ‖(if blochF k = 0 then (1 : ℂ)
        else star (blochF k) / (‖blochF k‖ : ℂ))‖ = 1 := by
    split_ifs with h
    · simp
    · have hn : ‖blochF k‖ ≠ 0 := norm_ne_zero_iff.mpr h
      simp [norm_div, hn]
  cases α with
  | false =>
      simp [bandVector, Real.norm_eq_abs]
  | true =>
      change
        ‖((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((bandSign s : ℂ) *
            (if blochF k = 0 then (1 : ℂ)
             else star (blochF k) / (‖blochF k‖ : ℂ)))‖ =
          |1 / Real.sqrt 2|
      rw [norm_mul, norm_mul, hsign, hphase]
      simp [Real.norm_eq_abs]

private lemma weightSum_bandValue_entries
    (s : Bool) (k : ℝ × ℝ) (M : Matrix Bool Bool ℂ) :
    bandValue s k M =
      ∑ α : Bool, ∑ β : Bool,
        ((star (bandVector s k α) * bandVector s k β) * M α β).re := by
  have h :
      star (bandVector s k) ⬝ᵥ M *ᵥ bandVector s k =
        ∑ α : Bool, ∑ β : Bool,
          (star (bandVector s k α) * bandVector s k β) * M α β := by
    simp [Matrix.mulVec, dotProduct, weightSum_sum_bool] <;> ring
  unfold bandValue
  rw [h]
  simp only [weightSum_sum_bool, Complex.add_re]

private lemma weightSum_measurable_bandValue
    (M : ℝ × ℝ → Matrix Bool Bool ℂ)
    (hM : ∀ α β, Measurable (fun k => M k α β))
    (s : Bool) :
    Measurable (fun k => bandValue s k (M k)) := by
  have ht (α β : Bool) :
      Measurable (fun k : ℝ × ℝ =>
        ((star (bandVector s k α) * bandVector s k β) * M k α β).re) := by
    have hstar :
        Measurable (fun k : ℝ × ℝ => star (bandVector s k α)) :=
      continuous_star.measurable.comp
        (weightSum_measurable_bandVector s α)
    exact Complex.continuous_re.measurable.comp
      ((hstar.mul (weightSum_measurable_bandVector s β)).mul (hM α β))
  let F : Bool → Bool → (ℝ × ℝ) → ℝ :=
    fun α β k =>
      ((star (bandVector s k α) * bandVector s k β) * M k α β).re
  have heq :
      (fun k : ℝ × ℝ => bandValue s k (M k)) =
        (F false false + F false true) +
          (F true false + F true true) := by
    funext k
    simp only [Pi.add_apply, F, weightSum_bandValue_entries, weightSum_sum_bool]
  rw [heq]
  exact
    ((ht false false).add (ht false true)).add
      ((ht true false).add (ht true true))

private lemma weightSum_integrable_bandValue
    (M : ℝ × ℝ → Matrix Bool Bool ℂ)
    (hM : ∀ α β, Integrable (fun k => M k α β) bzMeasure)
    (s : Bool) :
    Integrable (fun k => bandValue s k (M k)) bzMeasure := by
  have ht (α β : Bool) :
      Integrable (fun k : ℝ × ℝ =>
        ((star (bandVector s k α) * bandVector s k β) * M k α β).re)
        bzMeasure := by
    have hstar :
        Measurable (fun k : ℝ × ℝ => star (bandVector s k α)) :=
      continuous_star.measurable.comp
        (weightSum_measurable_bandVector s α)
    have hm :
        AEStronglyMeasurable
          (fun k : ℝ × ℝ =>
            star (bandVector s k α) * bandVector s k β)
          bzMeasure :=
      (hstar.mul
        (weightSum_measurable_bandVector s β)).aestronglyMeasurable
    have hb :
        ∀ᵐ k ∂bzMeasure,
          ‖star (bandVector s k α) * bandVector s k β‖ ≤
            |1 / Real.sqrt 2| * |1 / Real.sqrt 2| := by
      filter_upwards [] with k
      simp only [norm_mul, norm_star, weightSum_bandVector_norm, le_refl]
    exact ((hM α β).bdd_mul hm hb).re
  let F : Bool → Bool → (ℝ × ℝ) → ℝ :=
    fun α β k =>
      ((star (bandVector s k α) * bandVector s k β) * M k α β).re
  have heq :
      (fun k : ℝ × ℝ => bandValue s k (M k)) =
        (F false false + F false true) +
          (F true false + F true true) := by
    funext k
    simp only [Pi.add_apply, F, weightSum_bandValue_entries, weightSum_sum_bool]
  rw [heq]
  exact
    ((ht false false).add (ht false true)).add
      ((ht true false).add (ht true true))

private lemma weightSum_bandValue_bound
    (s : Bool) (k : ℝ × ℝ) (M : Matrix Bool Bool ℂ)
    (B : Bool → Bool → ℝ)
    (hB : ∀ α β, ‖M α β‖ ≤ B α β) :
    ‖bandValue s k M‖ ≤
      (|1 / Real.sqrt 2| * |1 / Real.sqrt 2|) *
        ∑ α : Bool, ∑ β : Bool, B α β := by
  have ht (α β : Bool) :
      ‖((star (bandVector s k α) * bandVector s k β) * M α β).re‖ ≤
        (|1 / Real.sqrt 2| * |1 / Real.sqrt 2|) * B α β := by
    calc
      ‖((star (bandVector s k α) * bandVector s k β) * M α β).re‖ ≤
          ‖(star (bandVector s k α) * bandVector s k β) * M α β‖ := by
        simpa only [Real.norm_eq_abs] using
          Complex.abs_re_le_norm
            ((star (bandVector s k α) * bandVector s k β) * M α β)
      _ = (|1 / Real.sqrt 2| * |1 / Real.sqrt 2|) * ‖M α β‖ := by
        simp only [norm_mul, norm_star, weightSum_bandVector_norm]
      _ ≤ (|1 / Real.sqrt 2| * |1 / Real.sqrt 2|) * B α β :=
        mul_le_mul_of_nonneg_left (hB α β) (mul_self_nonneg _)
  rw [weightSum_bandValue_entries]
  calc
    ‖∑ α : Bool, ∑ β : Bool,
        ((star (bandVector s k α) * bandVector s k β) * M α β).re‖ ≤
        ∑ α : Bool, ∑ β : Bool,
          ‖((star (bandVector s k α) * bandVector s k β) * M α β).re‖ := by
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun α _ => norm_sum_le _ _)
    _ ≤ ∑ α : Bool, ∑ β : Bool,
        (|1 / Real.sqrt 2| * |1 / Real.sqrt 2|) * B α β := by
      exact Finset.sum_le_sum fun α _ =>
        Finset.sum_le_sum fun β _ => ht α β
    _ = (|1 / Real.sqrt 2| * |1 / Real.sqrt 2|) *
        ∑ α : Bool, ∑ β : Bool, B α β := by
      simp only [Finset.mul_sum]

private lemma weightSum_band_product_integrable
    (W : Weight) (S : ℝ × ℝ → Matrix Bool Bool ℂ)
    (hInt : ∀ α β, Integrable (fun k => S k α β) bzMeasure)
    (s : Bool) :
    Integrable
      (fun k => bandValue s k (W.symbol k) * bandValue s k (S k))
      bzMeasure := by
  have hm : Measurable (fun k => bandValue s k (W.symbol k)) :=
    weightSum_measurable_bandValue (fun k => W.symbol k)
      (fun α β => (weightSum_continuous_symbol W β α).measurable) s
  have hb :
      ∀ᵐ k ∂bzMeasure,
        ‖bandValue s k (W.symbol k)‖ ≤
          (|1 / Real.sqrt 2| * |1 / Real.sqrt 2|) *
            ∑ α : Bool, ∑ β : Bool,
              ∑' R : Cell, |W.kernel R β α| := by
    filter_upwards [] with k
    exact weightSum_bandValue_bound s k (W.symbol k)
      (fun α β => ∑' R : Cell, |W.kernel R β α|)
      (fun α β => weightSum_symbol_bound W k β α)
  exact (weightSum_integrable_bandValue S hInt s).bdd_mul
    hm.aestronglyMeasurable hb

/-- A two-component quadratic form with a unit relative phase. -/
private lemma weightSum_quadratic_phase
    (v : Bool → ℂ) (c p : ℂ)
    (hv0 : v false = c) (hv1 : v true = c * p)
    (hc : star c * c = (1 / 2 : ℂ))
    (hp : star p * p = 1)
    (M : Matrix Bool Bool ℂ) :
    star v ⬝ᵥ M *ᵥ v =
      (1 / 2 : ℂ) *
        (M false false + M false true * p +
          star p * M true false + M true true) := by
  calc
    star v ⬝ᵥ M *ᵥ v =
        (star c * c) *
          (M false false + M false true * p +
            star p * M true false + (star p * p) * M true true) := by
      simp only [Matrix.mulVec, dotProduct, weightSum_sum_bool,
        Pi.star_apply, hv0, hv1, star_mul]
      ring
    _ = _ := by rw [hc, hp, one_mul]

/-- The algebraic trace identity, given the relative phase and the two
coordinate consequences of commutation. The second matrix need not be Hermitian. -/
private lemma weightSum_trace_from_phase
    (k : ℝ × ℝ) (M N : Matrix Bool Bool ℂ) (p : ℂ)
    (hp : star p * p = 1)
    (hvp : bandVector true k true =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * p)
    (hvm : bandVector false k true =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-p))
    (hHerm : M.IsHermitian)
    (hd : M true true = M false false)
    (ho : M false true * p = star p * M true false) :
    (∑ α : Bool, ∑ β : Bool, (M β α * N α β).re) =
      ∑ s : Bool, bandValue s k M * bandValue s k N := by
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let Q (s : Bool) (L : Matrix Bool Bool ℂ) : ℂ :=
    star (bandVector s k) ⬝ᵥ L *ᵥ bandVector s k
  have hr : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hc : star c * c = (1 / 2 : ℂ) := by
    have hh := congrArg (fun r : ℝ => (r : ℂ)) hr
    simpa [c, pow_two] using hh
  have hv0 (s : Bool) : bandVector s k false = c := by
    simp [bandVector, c]
  have hpneg : star (-p) * (-p) = 1 := by
    simpa only [star_neg, neg_mul_neg] using hp
  have hplus (L : Matrix Bool Bool ℂ) :
      Q true L =
        (1 / 2 : ℂ) *
          (L false false + L false true * p +
            star p * L true false + L true true) :=
    weightSum_quadratic_phase (bandVector true k) c p
      (hv0 true) hvp hc hp L
  have hminus (L : Matrix Bool Bool ℂ) :
      Q false L =
        (1 / 2 : ℂ) *
          (L false false + L false true * (-p) +
            star (-p) * L true false + L true true) :=
    weightSum_quadratic_phase (bandVector false k) c (-p)
      (hv0 false) hvm hc hpneg L
  have hmp : Q true M = M false false + M false true * p := by
    rw [hplus M, hd, ← ho]
    ring
  have hmm : Q false M = M false false - M false true * p := by
    rw [hminus M]
    simp only [star_neg, mul_neg, neg_mul]
    rw [hd, ← ho]
    ring
  have ha : (M false false).im = 0 := by
    have hh := congrArg Complex.im (hHerm.coe_re_apply_self false)
    simpa using hh.symm
  have hstar : star (M false true) = M true false := by
    have hh := congrFun (congrFun hHerm.eq true) false
    simpa only [Matrix.conjTranspose_apply] using hh
  have hbpstar : star (M false true * p) = M false true * p := by
    calc
      star (M false true * p) = star p * star (M false true) := by
        simp only [star_mul]
      _ = star p * M true false := by rw [hstar]
      _ = M false true * p := ho.symm
  have hb : (M false true * p).im = 0 := by
    have hh := congrArg Complex.im hbpstar
    change -(M false true * p).im = (M false true * p).im at hh
    linarith
  have hreal (s : Bool) : (Q s M).im = 0 := by
    cases s with
    | false => simp only [hmm, Complex.sub_im, ha, hb, sub_self]
    | true => simp only [hmp, Complex.add_im, ha, hb, add_zero]
  have hpp : p * star p = 1 := by
    simpa only [mul_comm] using hp
  have hcp : M false true * p * p = M true false := by
    calc
      M false true * p * p = (star p * M true false) * p := by
        rw [ho]
      _ = M true false * (star p * p) := by ring
      _ = M true false := by rw [hp, mul_one]
  have hcomplex :
      (∑ α : Bool, ∑ β : Bool, M β α * N α β) =
        Q true M * Q true N + Q false M * Q false N := by
    rw [hmp, hmm, hplus N, hminus N]
    calc
      (∑ α : Bool, ∑ β : Bool, M β α * N α β) =
          M false false * N false false +
            M false false * N true true +
            (M false true * p * p) * N false true +
            M false true * (p * star p) * N true false := by
        simp only [weightSum_sum_bool]
        rw [hcp, hpp, hd]
        ring
      _ = _ := by
        simp only [star_neg]
        ring
  have hmul (s : Bool) :
      (Q s M * Q s N).re = (Q s M).re * (Q s N).re := by
    rw [Complex.mul_re, hreal s, zero_mul, sub_zero]
  have hre := congrArg Complex.re hcomplex
  simp only [weightSum_sum_bool, Complex.add_re, hmul] at hre
  simpa only [weightSum_sum_bool, bandValue, Q, add_comm] using hre

/-- Away from a Dirac point, commutation gives the two coordinate identities
needed by the algebraic trace calculation. -/
private lemma weightSum_pointwise_trace
    (W : Weight)
    (hHerm : ∀ k, (W.symbol k).IsHermitian)
    (hComm : ∀ k, W.symbol k * blochA k = blochA k * W.symbol k)
    (k : ℝ × ℝ) (hk : blochF k ≠ 0)
    (N : Matrix Bool Bool ℂ) :
    (∑ α : Bool, ∑ β : Bool, (W.symbol k β α * N α β).re) =
      ∑ s : Bool, bandValue s k (W.symbol k) * bandValue s k N := by
  let f : ℂ := blochF k
  let p : ℂ := star f / (‖f‖ : ℂ)
  have hf : f ≠ 0 := hk
  have hpstar : star p = f / (‖f‖ : ℂ) := by
    simp [p]
  have hpnorm : ‖p‖ = 1 := by
    simp [p, norm_div, norm_ne_zero_iff.mpr hf]
  have hsq : (1 : ℝ) = p.re * p.re + p.im * p.im := by
    have hh : ‖p‖ ^ 2 = p.re * p.re + p.im * p.im := by
      first
      | simpa [Complex.normSq_apply, pow_two] using
          (Complex.normSq_eq_norm_sq p).symm
      | rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg p)]
        rfl
    simpa only [hpnorm, one_pow] using hh
  have hp : star p * p = 1 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re]
      nlinarith only [hsq]
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_im]
      ring
  have h01 :
      W.symbol k false false * f = f * W.symbol k true true := by
    have hh := congrFun (congrFun (hComm k) false) true
    simpa [Matrix.mul_apply, blochA, weightSum_sum_bool, f] using hh
  have h00 :
      W.symbol k false true * star f = f * W.symbol k true false := by
    have hh := congrFun (congrFun (hComm k) false) false
    simpa [Matrix.mul_apply, blochA, weightSum_sum_bool, f] using hh
  have hd : W.symbol k true true = W.symbol k false false := by
    apply mul_left_cancel₀ hf
    calc
      f * W.symbol k true true = W.symbol k false false * f := h01.symm
      _ = f * W.symbol k false false := mul_comm _ _
  have ho :
      W.symbol k false true * p = star p * W.symbol k true false := by
    rw [hpstar]
    change
      W.symbol k false true * (star f / (‖f‖ : ℂ)) =
        (f / (‖f‖ : ℂ)) * W.symbol k true false
    calc
      W.symbol k false true * (star f / (‖f‖ : ℂ)) =
          (W.symbol k false true * star f) / (‖f‖ : ℂ) := by ring
      _ = (f * W.symbol k true false) / (‖f‖ : ℂ) := by rw [h00]
      _ = (f / (‖f‖ : ℂ)) * W.symbol k true false := by ring
  apply weightSum_trace_from_phase k (W.symbol k) N p hp
    ?_ ?_ (hHerm k) hd ho
  · simp [bandVector, bandSign, p, f, hk]
  · simp [bandVector, bandSign, p, f, hk]

/-- The Dirac set has zero Brillouin-zone measure. -/
private lemma weightSum_blochF_ne_zero_ae :
    ∀ᵐ k ∂bzMeasure, blochF k ≠ 0 := by
  classical
  let Z : Set (ℝ × ℝ) := {k | k ∈ brillouin ∧ blochF k = 0}
  have hzero : MeasurableSet {k : ℝ × ℝ | blochF k = 0} :=
    (isClosed_eq weightSum_continuous_blochF continuous_const).measurableSet
  have hZ : MeasurableSet Z := by
    change MeasurableSet (brillouin ∩ {k : ℝ × ℝ | blochF k = 0})
    exact (measurableSet_Ioc.prod measurableSet_Ioc).inter hzero
  have hfiber (x : ℝ) :
      (Prod.mk x ⁻¹' Z).Countable := by
    have hinj (y z : ℝ)
        (hy : (x, y) ∈ Z) (hz : (x, z) ∈ Z)
        (hyn : y ≠ Real.pi) (hzn : z ≠ Real.pi) :
        y = z := by
      have hyB : y ∈ Set.Ioc (-Real.pi) Real.pi := hy.1.2
      have hzB : z ∈ Set.Ioc (-Real.pi) Real.pi := hz.1.2
      have hylt : y < Real.pi :=
        (lt_or_eq_of_le hyB.2).resolve_right hyn
      have hzlt : z < Real.pi :=
        (lt_or_eq_of_le hzB.2).resolve_right hzn
      have hyF :
          1 + Complex.exp (-Complex.I * (x : ℂ)) +
            Complex.exp (-Complex.I * (y : ℂ)) = 0 := by
        simpa [blochF, phase] using hy.2
      have hzF :
          1 + Complex.exp (-Complex.I * (x : ℂ)) +
            Complex.exp (-Complex.I * (z : ℂ)) = 0 := by
        simpa [blochF, phase] using hz.2
      have he :
          Complex.exp (-Complex.I * (y : ℂ)) =
            Complex.exp (-Complex.I * (z : ℂ)) :=
        add_left_cancel (hyF.trans hzF.symm)
      have him (r : ℝ) :
          (-Complex.I * (r : ℂ)).im = -r := by
        simp [Complex.mul_im]
      have he' :
          -Complex.I * (y : ℂ) = -Complex.I * (z : ℂ) := by
        apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
        · rw [him]
          linarith
        · rw [him]
          linarith [hyB.1]
        · rw [him]
          linarith
        · rw [him]
          linarith [hzB.1]
        · exact he
      have hi := congrArg Complex.im he'
      simp only [him] at hi
      linarith
    by_cases hex : ∃ y : ℝ, (x, y) ∈ Z ∧ y ≠ Real.pi
    · obtain ⟨y, hy, hypi⟩ := hex
      refine
        ((Set.countable_singleton Real.pi).union
          (Set.countable_singleton y)).mono ?_
      intro z hz
      simp only [Set.mem_union, Set.mem_singleton_iff]
      by_cases hzpi : z = Real.pi
      · exact Or.inl hzpi
      · exact Or.inr (hinj z y hz hy hzpi hypi)
    · refine (Set.countable_singleton Real.pi).mono ?_
      intro y hy
      simp only [Set.mem_singleton_iff]
      by_contra hypi
      exact hex ⟨y, hy, hypi⟩
  have hprod :
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) Z = 0 := by
    rw [Measure.prod_apply hZ]
    have hsection (x : ℝ) :
        (volume : Measure ℝ) (Prod.mk x ⁻¹' Z) = 0 :=
      (hfiber x).measure_zero _
    simp only [hsection, lintegral_zero]
  have hvol : (volume : Measure (ℝ × ℝ)) Z = 0 := by
    first
    | exact hprod
    | simpa only [Measure.volume_eq_prod] using hprod
    | simpa only [volume_eq_prod] using hprod
  have hrestr :
      ((volume : Measure (ℝ × ℝ)).restrict brillouin)
        {k : ℝ × ℝ | blochF k = 0} = 0 := by
    rw [Measure.restrict_apply hzero]
    have heq :
        {k : ℝ × ℝ | blochF k = 0} ∩ brillouin = Z := by
      ext k
      change
        (blochF k = 0 ∧ k ∈ brillouin) ↔
          (k ∈ brillouin ∧ blochF k = 0)
      exact and_comm
    rw [heq]
    exact hvol
  have hbz :
      bzMeasure {k : ℝ × ℝ | blochF k = 0} = 0 := by
    simp [bzMeasure, Measure.smul_apply, hrestr]
  simpa only [ae_iff, not_not] using hbz

/-- The remaining change-of-basis identity under the integral.
The analytic bounds and the integrability of both kinds of products are separate. -/
private lemma weightSum_spectral_trace_identity
    (W : Weight)
    (hHerm : ∀ k, (W.symbol k).IsHermitian)
    (hComm : ∀ k, W.symbol k * blochA k = blochA k * W.symbol k)
    (S : ℝ × ℝ → Matrix Bool Bool ℂ)
    (hInt : ∀ α β, Integrable (fun k => S k α β) bzMeasure) :
    (∑ α : Bool, ∑ β : Bool,
      (∫ k, W.symbol k β α * S k α β ∂bzMeasure).re) =
      ∑ s : Bool,
        ∫ k, bandValue s k (W.symbol k) * bandValue s k (S k) ∂bzMeasure := by
  have hentry (α β : Bool) :
      Integrable
        (fun k => (W.symbol k β α * S k α β).re) bzMeasure :=
    (weightSum_entry_product_integrable W S hInt α β).re
  have hre (α β : Bool) :
      (∫ k, W.symbol k β α * S k α β ∂bzMeasure).re =
        ∫ k, (W.symbol k β α * S k α β).re ∂bzMeasure :=
    (integral_re (weightSum_entry_product_integrable W S hInt α β)).symm
  have hband (s : Bool) :
      Integrable
        (fun k => bandValue s k (W.symbol k) * bandValue s k (S k))
        bzMeasure :=
    weightSum_band_product_integrable W S hInt s
  have hleft :
      (∑ α : Bool, ∑ β : Bool,
        (∫ k, W.symbol k β α * S k α β ∂bzMeasure).re) =
        ∫ k, ∑ α : Bool, ∑ β : Bool,
          (W.symbol k β α * S k α β).re ∂bzMeasure := by
    have hReSum :=
      congrArg₂ (fun x y : ℝ => x + y)
        (congrArg₂ (fun x y : ℝ => x + y)
          (hre false false) (hre false true))
        (congrArg₂ (fun x y : ℝ => x + y)
          (hre true false) (hre true true))
    have hSumIntegral :=
      (integral_add
        ((hentry false false).add (hentry false true))
        ((hentry true false).add (hentry true true))).trans
        (congrArg₂ (fun x y : ℝ => x + y)
          (integral_add (hentry false false) (hentry false true))
          (integral_add (hentry true false) (hentry true true)))
    simpa only [weightSum_sum_bool, Pi.add_apply] using
      hReSum.trans hSumIntegral.symm
  have hright :
      (∫ k, ∑ s : Bool,
        bandValue s k (W.symbol k) * bandValue s k (S k) ∂bzMeasure) =
        ∑ s : Bool,
          ∫ k, bandValue s k (W.symbol k) * bandValue s k (S k) ∂bzMeasure := by
    simp only [weightSum_sum_bool]
    exact integral_add (hband false) (hband true)
  rw [hleft]
  calc
    (∫ k, ∑ α : Bool, ∑ β : Bool,
        (W.symbol k β α * S k α β).re ∂bzMeasure) =
        ∫ k, ∑ s : Bool,
          bandValue s k (W.symbol k) * bandValue s k (S k) ∂bzMeasure := by
      apply integral_congr_ae
      filter_upwards [weightSum_blochF_ne_zero_ae] with k hk
      exact weightSum_pointwise_trace W hHerm hComm k hk (S k)
    _ = _ := hright

/-- The remaining spectral step: boundedness and measurability of the band
coefficients, and the trace identity away from the null set of Dirac points.
No correlation or zero-momentum normalization is needed here. -/
private lemma weightSum_spectral_trace
    (W : Weight)
    (hHerm : ∀ k, (W.symbol k).IsHermitian)
    (hComm : ∀ k, W.symbol k * blochA k = blochA k * W.symbol k)
    (S : ℝ × ℝ → Matrix Bool Bool ℂ)
    (hInt : ∀ α β, Integrable (fun k => S k α β) bzMeasure) :
    (∀ s : Bool,
      Integrable
        (fun k => bandValue s k (W.symbol k) * bandValue s k (S k))
        bzMeasure) ∧
    (∑ α : Bool, ∑ β : Bool,
      (∫ k, W.symbol k β α * S k α β ∂bzMeasure).re) =
      ∑ s : Bool,
        ∫ k, bandValue s k (W.symbol k) * bandValue s k (S k) ∂bzMeasure := by
  exact ⟨weightSum_band_product_integrable W S hInt,
    weightSum_spectral_trace_identity W hHerm hComm S hInt⟩

/-- The Fourier expansion, normalization of the atom, and band decomposition.
This is independent of the proposed upper bounds on the structure-factor bands. -/
private lemma weightSum_band_expansion
    {ω : State} {a : Comp} {m : ℝ}
    {S : ℝ × ℝ → Matrix Bool Bool ℂ}
    (hS : IsRegularStructureFactor ω a m S)
    (W : Weight) (hW : W.IsBandDiagonal) :
    (∀ s : Bool,
      Integrable
        (fun k => bandValue s k (W.symbol k) * bandValue s k (S k))
        bzMeasure) ∧
    W.correlation ω a =
      m + 1 / 2 * ∑ s : Bool,
        ∫ k, bandValue s k (W.symbol k) * bandValue s k (S k) ∂bzMeasure := by
  obtain ⟨hbandInt, htrace⟩ :=
    weightSum_spectral_trace W hW.isHermitian hW.commute S hS.integrable
  refine ⟨hbandInt, ?_⟩
  rw [weightSum_correlation_fourier hS W hW, htrace]

/-- The sum rule for a band-diagonal weight. -/
theorem IsRegularStructureFactor.sumRule {ω : State} {a : Comp} {m : ℝ}
    {S : ℝ × ℝ → Matrix Bool Bool ℂ} (hS : IsRegularStructureFactor ω a m S) (W : Weight)
    (hW : W.IsBandDiagonal) (c : Bool → ℝ × ℝ → ℝ)
    (hc : ∀ s, ∀ᵐ k ∂bzMeasure, bandValue s k (S k) ≤ c s k)
    (hint : ∀ s, Integrable (fun k => max 0 (bandValue s k (W.symbol k)) * c s k) bzMeasure) :
    W.correlation ω a
      - 1 / 2 * ∑ s, ∫ k, max 0 (bandValue s k (W.symbol k)) * c s k ∂bzMeasure ≤ m := by
  obtain ⟨hbandInt, hcorrelation⟩ := weightSum_band_expansion hS W hW
  have hIntegral (s : Bool) :
      (∫ k, bandValue s k (W.symbol k) * bandValue s k (S k) ∂bzMeasure) ≤
        (∫ k, max 0 (bandValue s k (W.symbol k)) * c s k ∂bzMeasure) := by
    apply integral_mono_ae (hbandInt s) (hint s)
    filter_upwards [hc s] with k hk
    exact weightSum_mul_le_clipped (weightSum_band_nonneg hS s k) hk
  have hsum :
      (∑ s : Bool,
        ∫ k, bandValue s k (W.symbol k) * bandValue s k (S k) ∂bzMeasure) ≤
      ∑ s : Bool,
        ∫ k, max 0 (bandValue s k (W.symbol k)) * c s k ∂bzMeasure := by
    exact Finset.sum_le_sum (fun s _ => hIntegral s)
  rw [hcorrelation]
  nlinarith only [hsum]

end HoneycombXXZ
