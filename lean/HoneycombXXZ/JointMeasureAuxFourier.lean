-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.JointMeasureAuxMeas
public import HoneycombXXZ.JointMeasureAuxCalc

/-!
# Fourier analysis on the Brillouin zone

* The phases are orthonormal for the normalized measure: Parseval for finite sums.
* An inequality between two finite measures on the torus can be tested on the squared absolute
  values of trigonometric polynomials.
-/

@[expose] public section

open scoped Matrix ComplexOrder BoundedContinuousFunction ENNReal NNReal
open MeasureTheory Filter Topology

noncomputable section

namespace HoneycombXXZ

section Parseval

instance : IsFiniteMeasure bzMeasure := by
  have h : IsFiniteMeasure (volume.restrict brillouin) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, brillouin, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem measurableSet_brillouin : MeasurableSet brillouin := measurableSet_Ioc.prod measurableSet_Ioc

/-- One momentum integral of a phase. -/
theorem integral_phase_one (n : ℤ) :
    ∫ x in Set.Ioc (-Real.pi) Real.pi, Complex.exp (-Complex.I * n * x) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← intervalIntegral.integral_of_le hpi]
  by_cases hn : n = 0
  · simp [hn, two_mul]
  · have hc : -Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn)
    rw [ite_eq_right hn, integral_exp_mul_complex hc]
    have h : Complex.exp (-Complex.I * n * ((-Real.pi : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * n * (Real.pi : ℝ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨n, ?_⟩
      push_cast
      ring
    rw [h, sub_self, zero_div]

/-- The phases are orthogonal to `1`. -/
theorem integral_phase (R : Cell) : ∫ k, phase k R ∂bzMeasure = if R = 0 then 1 else 0 := by
  have h1 : ∀ k : ℝ × ℝ, phase k R =
      Complex.exp (-Complex.I * R.1 * k.1) * Complex.exp (-Complex.I * R.2 * k.2) := fun k => by
    rw [phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h1]
  rw [bzMeasure, integral_smul_measure, brillouin, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => Complex.exp (-Complex.I * R.1 * x))
      (fun x : ℝ => Complex.exp (-Complex.I * R.2 * x)), integral_phase_one, integral_phase_one,
    ENNReal.toReal_ofReal (by positivity)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases h2 : R.1 = 0
  · by_cases h3 : R.2 = 0
    · rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left (Prod.ext h2 h3), Complex.real_smul]
      push_cast
      field_simp
    · rw [ite_eq_right h3, ite_eq_right fun h => h3 (congrArg Prod.snd h), mul_zero, smul_zero]
  · rw [ite_eq_right h2, ite_eq_right fun h => h2 (congrArg Prod.fst h), zero_mul, smul_zero]

/-- The Fourier transform of a finitely supported function on the cells. -/
def cellTransform (k : ℝ × ℝ) : (Cell →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (phase k)

theorem cellTransform_apply (k : ℝ × ℝ) (d : Cell →₀ ℂ) :
    cellTransform k d = ∑ R ∈ d.support, d R * phase k R := by
  rw [cellTransform, Finsupp.linearCombination_apply, Finsupp.sum]
  rfl

theorem continuous_phase (R : Cell) : Continuous fun k : ℝ × ℝ => phase k R := by
  unfold phase
  fun_prop

theorem continuous_cellTransform (d : Cell →₀ ℂ) : Continuous fun k => cellTransform k d := by
  simp_rw [cellTransform_apply]
  exact continuous_finsetSum _ fun R _ => continuous_const.mul (continuous_phase R)

theorem conj_phase (k : ℝ × ℝ) (R : Cell) : (starRingEnd ℂ) (phase k R) = phase k (-R) := by
  rw [phase, phase, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast [Prod.fst_neg, Prod.snd_neg]
  ring

theorem phase_norm (k : ℝ × ℝ) (R : Cell) : ‖phase k R‖ = 1 := by
  rw [phase, neg_mul, mul_comm, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem integrable_phase (R : Cell) : Integrable (fun k => phase k R) bzMeasure :=
  Integrable.of_bound (continuous_phase R).aestronglyMeasurable 1
    (.of_forall fun k => (phase_norm k R).le)

/-- **Parseval** for finite sums. -/
theorem integral_norm_cellTransform_sq (d : Cell →₀ ℂ) :
    Integrable (fun k => ‖cellTransform k d‖ ^ 2) bzMeasure ∧
      ∫ k, ‖cellTransform k d‖ ^ 2 ∂bzMeasure = ∑ᶠ R, ‖d R‖ ^ 2 := by
  have h1 : ∀ k, ((‖cellTransform k d‖ ^ 2 : ℝ) : ℂ) = ∑ R ∈ d.support, ∑ S ∈ d.support,
      (starRingEnd ℂ) (d R) * d S * phase k (S - R) := by
    intro k
    push_cast
    rw [← Complex.conj_mul', cellTransform_apply, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun S _ => ?_
    rw [map_mul, conj_phase, sub_eq_add_neg, phase_add]
    ring
  have h2 : ∀ R S, Integrable (fun k => (starRingEnd ℂ) (d R) * d S * phase k (S - R)) bzMeasure :=
    fun R S => (integrable_phase _).const_mul _
  have h3 : Integrable (fun k => ((‖cellTransform k d‖ ^ 2 : ℝ) : ℂ)) bzMeasure := by
    simp_rw [h1]
    exact integrable_finsetSum _ fun R _ => integrable_finsetSum _ fun S _ => h2 R S
  refine ⟨h3.re.congr (.of_forall fun k => Complex.ofReal_re _), ?_⟩
  have h4 : ((∫ k, ‖cellTransform k d‖ ^ 2 ∂bzMeasure : ℝ) : ℂ) =
      ((∑ R ∈ d.support, ‖d R‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [h1]
    rw [integral_finsetSum _ fun R _ => integrable_finsetSum _ fun S _ => h2 R S]
    push_cast
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [integral_finsetSum _ fun S _ => h2 R S, Finset.sum_eq_single_of_mem R hR]
    · rw [integral_const_mul, integral_phase, sub_self, ite_eq_left rfl, mul_one, Complex.conj_mul']
    · intro S _ hSR
      rw [integral_const_mul, integral_phase, ite_eq_right (sub_ne_zero.mpr hSR), mul_zero]
  rw [Complex.ofReal_inj.mp h4, finsum_eq_sum_of_support_subset]
  intro R hR
  simp only [Function.mem_support] at hR
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  exact hR (by rw [h0]; simp)

end Parseval

section Torus

/-- The torus of the two momenta. -/
abbrev MomentumTorus : Type := UnitAddTorus (Fin 2)

/-- The map from the momenta to the torus, with the sign of the phase `e^{-i k·R}`. -/
def toTorus (k : ℝ × ℝ) : MomentumTorus :=
  ![((-(k.1 / (2 * Real.pi)) : ℝ) : UnitAddCircle), ((-(k.2 / (2 * Real.pi)) : ℝ) : UnitAddCircle)]

theorem measurable_toTorus : Measurable toTorus := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact (AddCircle.measurable_mk'.comp (by fun_prop :
      Measurable fun k : ℝ × ℝ => (-(k.1 / (2 * Real.pi)) : ℝ)))
  · exact (AddCircle.measurable_mk'.comp (by fun_prop :
      Measurable fun k : ℝ × ℝ => (-(k.2 / (2 * Real.pi)) : ℝ)))

theorem fourier_toTorus (n : ℤ) (x : ℝ) :
    fourier n ((-(x / (2 * Real.pi)) : ℝ) : UnitAddCircle) = Complex.exp (-Complex.I * (n * x)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

theorem mFourier_toTorus (n : Fin 2 → ℤ) (k : ℝ × ℝ) :
    UnitAddTorus.mFourier n (toTorus k) = phase k (n 0, n 1) := by
  rw [UnitAddTorus.mFourier]
  change ∏ i, fourier (n i) (toTorus k i) = _
  rw [Fin.prod_univ_two]
  change fourier (n 0) ((-(k.1 / (2 * Real.pi)) : ℝ) : UnitAddCircle) *
    fourier (n 1) ((-(k.2 / (2 * Real.pi)) : ℝ) : UnitAddCircle) = _
  rw [fourier_toTorus, fourier_toTorus, ← Complex.exp_add, phase]
  congr 1
  push_cast
  ring

/-- A trigonometric polynomial on the torus is a Fourier transform of finite support. -/
theorem exists_cellTransform_eq {q : C(MomentumTorus, ℂ)}
    (hq : q ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2)))) :
    ∃ d : Cell →₀ ℂ, ∀ k, q (toTorus k) = cellTransform k d := by
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    refine ⟨Finsupp.single (n 0, n 1) 1, fun k => ?_⟩
    rw [mFourier_toTorus, cellTransform, Finsupp.linearCombination_single, one_smul]
  | zero => exact ⟨0, fun k => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd⟩ := hx
    obtain ⟨d', hd'⟩ := hy
    exact ⟨d + d', fun k => by rw [map_add, ← hd, ← hd']; rfl⟩
  | smul c x _ hx =>
    obtain ⟨d, hd⟩ := hx
    exact ⟨c • d, fun k => by rw [map_smul, ← hd]; rfl⟩

/-- The momenta as functions on the torus. -/
def ofTorus (x : MomentumTorus) : ℝ × ℝ :=
  (Complex.arg (fourier (-1) (x 0)), Complex.arg (fourier (-1) (x 1)))

theorem measurable_ofTorus : Measurable ofTorus := by
  have h : ∀ i : Fin 2, Measurable fun x : MomentumTorus =>
      Complex.arg (fourier (-1) (x i) : ℂ) := fun i =>
    Complex.measurable_arg.comp ((fourier (-1)).continuous.comp (continuous_apply i)).measurable
  exact (h 0).prodMk (h 1)

theorem ofTorus_toTorus {k : ℝ × ℝ} (hk : k ∈ brillouin) : ofTorus (toTorus k) = k := by
  have h : ∀ x : ℝ, x ∈ Set.Ioc (-Real.pi) Real.pi →
      Complex.arg (fourier (-1) ((-(x / (2 * Real.pi)) : ℝ) : UnitAddCircle)) = x := by
    intro x hx
    rw [fourier_toTorus]
    have h1 : -Complex.I * (((-1 : ℤ) : ℂ) * (x : ℂ)) = (x : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I hx
  exact Prod.ext (h _ hk.1) (h _ hk.2)

/-- The integral of the squared absolute value is continuous in the function. -/
theorem continuous_integral_norm_sq (m : Measure MomentumTorus) [IsFiniteMeasure m] :
    Continuous fun f : C(MomentumTorus, ℂ) => ∫ x, ‖f x‖ ^ 2 ∂m := by
  refine continuous_iff_continuousAt.mpr fun f => ?_
  refine continuousAt_of_dominated (bound := fun _ => (‖f‖ + 1) ^ 2) ?_ ?_ (integrable_const _) ?_
  · exact .of_forall fun g => (g.continuous.norm.pow 2).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds f one_pos] with g hg
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 : ‖g - f‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hg
    calc ‖g x‖ ≤ ‖g‖ := g.norm_coe_le_norm x
      _ = ‖f + (g - f)‖ := by rw [add_sub_cancel]
      _ ≤ ‖f‖ + ‖g - f‖ := norm_add_le _ _
      _ ≤ ‖f‖ + 1 := by linarith
  · exact .of_forall fun x => ((continuous_eval_const (F := C(MomentumTorus, ℂ)) x).norm.pow 2).continuousAt

/-- An inequality between finite measures on the torus can be tested on the squared absolute values
of trigonometric polynomials. -/
theorem measure_le_of_trigonometric {P Q : Measure MomentumTorus} [IsFiniteMeasure P]
    [IsFiniteMeasure Q]
    (h : ∀ q ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))),
      ∫⁻ x, ENNReal.ofReal (‖q x‖ ^ 2) ∂P ≤ ∫⁻ x, ENNReal.ofReal (‖q x‖ ^ 2) ∂Q)
    {s : Set MomentumTorus} (hs : MeasurableSet s) : P s ≤ Q s := by
  have hint : ∀ (m : Measure MomentumTorus) [IsFiniteMeasure m] (f : C(MomentumTorus, ℂ)),
      Integrable (fun x => ‖f x‖ ^ 2) m := fun m _ f =>
    (f.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hof : ∀ (m : Measure MomentumTorus) [IsFiniteMeasure m] (f : C(MomentumTorus, ℂ)),
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂m = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂m) := fun m _ f =>
    (ofReal_integral_eq_lintegral_ofReal (hint m f) (.of_forall fun x => sq_nonneg _)).symm
  -- the inequality for all continuous functions
  have hall : ∀ f : C(MomentumTorus, ℂ), ∫ x, ‖f x‖ ^ 2 ∂P ≤ ∫ x, ‖f x‖ ^ 2 ∂Q := by
    intro f
    have hclosed : IsClosed {f : C(MomentumTorus, ℂ) | ∫ x, ‖f x‖ ^ 2 ∂P ≤ ∫ x, ‖f x‖ ^ 2 ∂Q} :=
      isClosed_le (continuous_integral_norm_sq P) (continuous_integral_norm_sq Q)
    have hsub : ((Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2)))) :
        Set C(MomentumTorus, ℂ)) ⊆
        {f : C(MomentumTorus, ℂ) | ∫ x, ‖f x‖ ^ 2 ∂P ≤ ∫ x, ‖f x‖ ^ 2 ∂Q} := by
      intro q hq
      have h1 := h q hq
      rw [hof, hof, ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => sq_nonneg _)] at h1
      exact h1
    have hmem : f ∈ (Submodule.span ℂ
        (Set.range (UnitAddTorus.mFourier (d := Fin 2)))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]
      trivial
    exact closure_minimal hsub hclosed hmem
  refine measure_le_of_forall_lintegral_le (fun θ => ?_) hs
  let f : C(MomentumTorus, ℂ) := ⟨fun x => ((Real.sqrt (θ x) : ℝ) : ℂ), by fun_prop⟩
  have hf : ∀ x, ENNReal.ofReal (‖f x‖ ^ 2) = (θ x : ℝ≥0∞) := by
    intro x
    change ENNReal.ofReal (‖((Real.sqrt (θ x) : ℝ) : ℂ)‖ ^ 2) = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]
  have h1 := ENNReal.ofReal_le_ofReal (hall f)
  rw [← hof, ← hof] at h1
  simpa only [hf] using h1

end Torus

end HoneycombXXZ
