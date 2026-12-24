-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SumRuleAuxBloch

/-!
# The joint spectral measure as an integral over the momenta

Away from `k = 0` the matrix measure `D dν` is `D₁(k, E) dL_k(E) dk` with finite measures `L_k` on
the energies and a positive semidefinite density `D₁`. For almost every `k` the odd moments of the
fibre are the entries of `momentMatrix`, and the fibre obeys the infrared bound for every
polarization.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder ENNReal NNReal
open Filter Topology MeasureTheory ProbabilityTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

variable {Δ : ℝ} {a : Comp} {ω : State} {ν : Measure ((ℝ × ℝ) × ℝ)}
  {D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ}

section UnitDensity

/-- The trace of the density. -/
def densityTrace (D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  (D p false false).re + (D p true true).re

/-- The density divided by its trace. -/
def unitDensity (D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ) (p : (ℝ × ℝ) × ℝ) : Matrix Bool Bool ℂ :=
  (((densityTrace D p)⁻¹ : ℝ) : ℂ) • D p

theorem coe_densityTrace {p : (ℝ × ℝ) × ℝ} (h : (D p).PosSemidef) :
    ((densityTrace D p : ℝ) : ℂ) = (D p).trace := by
  have h1 : ∀ α, ((D p α α).re : ℂ) = D p α α := fun α => h.1.coe_re_apply_self α
  rw [densityTrace, Complex.ofReal_add, h1, h1, Matrix.trace, Fintype.sum_bool, add_comm]
  rfl

theorem densityTrace_nonneg {p : (ℝ × ℝ) × ℝ} (h : (D p).PosSemidef) : 0 ≤ densityTrace D p := by
  have h1 := h.trace_nonneg
  rw [← coe_densityTrace h] at h1
  exact Complex.zero_le_real.mp h1

theorem densityTrace_smul_unitDensity {p : (ℝ × ℝ) × ℝ} (h : (D p).PosSemidef) :
    ((densityTrace D p : ℝ) : ℂ) • unitDensity D p = D p := by
  by_cases h0 : densityTrace D p = 0
  · have h1 : D p = 0 := by
      refine h.trace_eq_zero_iff.mp ?_
      rw [← coe_densityTrace h, h0, Complex.ofReal_zero]
    rw [unitDensity, h1, smul_zero, smul_zero]
  · rw [unitDensity, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one,
      one_smul]

theorem posSemidef_unitDensity {p : (ℝ × ℝ) × ℝ} (h : (D p).PosSemidef) :
    (unitDensity D p).PosSemidef :=
  h.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (densityTrace_nonneg h)))

theorem aemeasurable_densityTrace (hD : IsJointSpectralMeasure ω Δ a ν D) :
    AEMeasurable (densityTrace D) ν :=
  (hD.integrable false false).re.1.aemeasurable.add (hD.integrable true true).re.1.aemeasurable

theorem aemeasurable_unitDensity (hD : IsJointSpectralMeasure ω Δ a ν D) (α β : Bool) :
    AEMeasurable (fun p => unitDensity D p α β) ν :=
  (Complex.measurable_ofReal.comp_aemeasurable (aemeasurable_densityTrace hD).inv).mul
    (hD.integrable α β).1.aemeasurable

/-- The trace of the matrix measure away from `k = 0`. -/
def fibreMeasure (ν : Measure ((ℝ × ℝ) × ℝ)) (D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ) :
    Measure ((ℝ × ℝ) × ℝ) :=
  (ν.restrict {p | p.1 ≠ 0}).withDensity fun p => ENNReal.ofReal (densityTrace D p)

theorem measurableSet_ne_zero : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1 ≠ 0} :=
  (measurable_fst (measurableSet_singleton (0 : ℝ × ℝ))).compl

theorem fibreMeasure_absolutelyContinuous (ν : Measure ((ℝ × ℝ) × ℝ))
    (D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ) : fibreMeasure ν D ≪ ν :=
  (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

theorem isFiniteMeasure_fibreMeasure (hD : IsJointSpectralMeasure ω Δ a ν D) :
    IsFiniteMeasure (fibreMeasure ν D) := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact ((hD.integrable false false).re.add (hD.integrable true true).re).restrict.2

theorem fibreMeasure_restrict {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) :
    (fibreMeasure ν D).restrict (Prod.fst ⁻¹' N) =
      (ν.restrict (Prod.fst ⁻¹' (N \ {0}))).withDensity
        fun p => ENNReal.ofReal (densityTrace D p) := by
  rw [fibreMeasure, restrict_withDensity (measurable_fst hN),
    Measure.restrict_restrict (measurable_fst hN)]
  rfl

/-- The first marginal is absolutely continuous. -/
theorem IsInfraredState.fst_fibreMeasure (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ)
    (hD : IsJointSpectralMeasure ω Δ a ν D) : (fibreMeasure ν D).fst ≪ bzMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.fst_apply hN, ← Measure.restrict_apply_univ, fibreMeasure_restrict hN,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine (lintegral_eq_zero_of_ae_eq_zero ?_)
  have hm : MeasurableSet (Prod.fst ⁻¹' (N \ {0}) : Set ((ℝ × ℝ) × ℝ)) :=
    measurable_fst (hN.diff (measurableSet_singleton 0))
  filter_upwards [ae_restrict_of_ae (hω.density_eq_zero hg hD hN h0), ae_restrict_mem hm] with p h1 h2
  have h3 : D p = 0 := h1 h2.1 h2.2
  simp [densityTrace, h3]

end UnitDensity

section Transfer

variable {L : Kernel (ℝ × ℝ) ℝ}

/-- Integrals over the fibres are integrals against the joint measure away from `k = 0`. -/
theorem fibre_integral (hD : IsJointSpectralMeasure ω Δ a ν D) [IsSFiniteKernel L]
    (hL : fibreMeasure ν D = bzMeasure ⊗ₘ L) {G : (ℝ × ℝ) × ℝ → ℂ} {α β : Bool}
    (hG : Integrable (fun p => G p * D p α β) ν) :
    Integrable (fun p => G p * unitDensity D p α β) (bzMeasure ⊗ₘ L) ∧
      ∀ N, MeasurableSet N → ∫ k in N, ∫ E, G (k, E) * unitDensity D (k, E) α β ∂(L k) ∂bzMeasure =
        ∫ p in Prod.fst ⁻¹' (N \ {0}), G p * D p α β ∂ν := by
  have h1 : ∀ p, (ENNReal.ofReal (densityTrace D p)).toReal • (G p * unitDensity D p α β) =
      G p * D p α β := by
    intro p
    have h2 := congrFun (congrFun (densityTrace_smul_unitDensity (hD.posSemidef p)) α) β
    rw [Matrix.smul_apply, smul_eq_mul] at h2
    rw [ENNReal.toReal_ofReal (densityTrace_nonneg (hD.posSemidef p)), Complex.real_smul,
      ← h2]
    ring
  have hlt : ∀ m : Measure ((ℝ × ℝ) × ℝ), ∀ᵐ p ∂m, ENNReal.ofReal (densityTrace D p) < ∞ :=
    fun m => .of_forall fun _ => ENNReal.ofReal_lt_top
  have hm := (aemeasurable_densityTrace hD).ennreal_ofReal
  have hint : Integrable (fun p => G p * unitDensity D p α β) (bzMeasure ⊗ₘ L) := by
    rw [← hL, fibreMeasure, integrable_withDensity_iff_integrable_smul₀' hm.restrict (hlt _)]
    simp_rw [h1]
    exact hG.restrict
  refine ⟨hint, fun N hN => ?_⟩
  have h2 := Measure.setIntegral_compProd (κ := L) (μ := bzMeasure) hN MeasurableSet.univ
    (f := fun p => G p * unitDensity D p α β) hint.integrableOn
  simp only [Measure.restrict_univ, Set.prod_univ] at h2
  rw [← h2, ← hL, fibreMeasure_restrict hN,
    integral_withDensity_eq_integral_toReal_smul₀ hm.restrict (hlt _)]
  simp_rw [h1]

/-- The same for integrals of nonnegative functions. -/
theorem fibre_lintegral (hD : IsJointSpectralMeasure ω Δ a ν D) [IsSFiniteKernel L]
    (hL : fibreMeasure ν D = bzMeasure ⊗ₘ L) {F : (ℝ × ℝ) × ℝ → ℝ≥0∞} (hF : AEMeasurable F ν) :
    AEMeasurable (fun k => ∫⁻ E, F (k, E) ∂(L k)) bzMeasure ∧
      ∀ N, MeasurableSet N → ∫⁻ k in N, ∫⁻ E, F (k, E) ∂(L k) ∂bzMeasure =
        ∫⁻ p in Prod.fst ⁻¹' (N \ {0}), ENNReal.ofReal (densityTrace D p) * F p ∂ν := by
  have hF' : AEMeasurable F (bzMeasure ⊗ₘ L) := by
    rw [← hL]
    exact hF.mono_ac (fibreMeasure_absolutelyContinuous ν D)
  have h1 : ∀ᵐ k ∂bzMeasure, ∫⁻ E, F (k, E) ∂(L k) = ∫⁻ E, hF'.mk F (k, E) ∂(L k) := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hF'.ae_eq_mk] with k hk
    exact lintegral_congr_ae hk
  have hm := (aemeasurable_densityTrace hD).ennreal_ofReal
  refine ⟨⟨_, hF'.measurable_mk.lintegral_kernel_prod_right', h1⟩, fun N hN => ?_⟩
  have h2 := Measure.setLIntegral_compProd (κ := L) (μ := bzMeasure) hF'.measurable_mk hN
    MeasurableSet.univ
  simp only [Measure.restrict_univ, Set.prod_univ] at h2
  rw [lintegral_congr_ae (ae_restrict_of_ae h1), ← h2,
    ← lintegral_congr_ae (ae_restrict_of_ae hF'.ae_eq_mk), ← hL, fibreMeasure_restrict hN,
    lintegral_withDensity_eq_lintegral_mul₀ hm.restrict hF.restrict]
  rfl

end Transfer

section Polarizations

/-- A bound for the inverse moments that holds for a dense sequence of polarizations holds for all
polarizations. -/
theorem lintegral_inverse_le_of_dense {μ : Measure ℝ} {M : ℝ → Matrix Bool Bool ℂ}
    (hM : ∀ α β, AEMeasurable (fun E => M E α β) μ)
    (K : Matrix Bool Bool ℂ) {r : (Bool → ℂ) → ℝ} (hr : Continuous r)
    (h : ∀ i, ∫⁻ E, ENNReal.ofReal (star (K *ᵥ TopologicalSpace.denseSeq (Bool → ℂ) i) ⬝ᵥ
        M E *ᵥ (K *ᵥ TopologicalSpace.denseSeq (Bool → ℂ) i)).re / ENNReal.ofReal E ∂μ ≤
      ENNReal.ofReal (r (TopologicalSpace.denseSeq (Bool → ℂ) i))) (c : Bool → ℂ) :
    ∫⁻ E, ENNReal.ofReal (star (K *ᵥ c) ⬝ᵥ M E *ᵥ (K *ᵥ c)).re / ENNReal.ofReal E ∂μ ≤
      ENNReal.ofReal (r c) := by
  let q : ℝ → (Bool → ℂ) → ℝ := fun E c => (star (K *ᵥ c) ⬝ᵥ M E *ᵥ (K *ᵥ c)).re
  have hq : ∀ E, Continuous (q E) := fun E => by
    have h1 : Continuous fun c : Bool → ℂ => K *ᵥ c := continuous_const.matrix_mulVec continuous_id
    exact Complex.continuous_re.comp
      ((continuous_star.comp h1).dotProduct (continuous_const.matrix_mulVec h1))
  have hqm : ∀ c, AEMeasurable (fun E => q E c) μ := by
    intro c
    refine Complex.measurable_re.comp_aemeasurable ?_
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.aemeasurable_fun_sum _ fun α _ => (Finset.aemeasurable_fun_sum _ fun β _ =>
      (hM α β).mul_const _).const_mul _
  obtain ⟨u, hu, huc⟩ := mem_closure_iff_seq_limit.mp
    ((TopologicalSpace.denseRange_denseSeq (Bool → ℂ)) c)
  -- the integrand is lower semicontinuous in the polarization
  have hlow : ∀ E, ENNReal.ofReal (q E c) / ENNReal.ofReal E ≤
      liminf (fun j => ENNReal.ofReal (q E (u j)) / ENNReal.ofReal E) atTop := by
    intro E
    by_cases h0 : ENNReal.ofReal (q E c) = 0
    · rw [h0, ENNReal.zero_div]
      exact zero_le
    · have h1 : Tendsto (fun j => ENNReal.ofReal (q E (u j)) / ENNReal.ofReal E) atTop
          (𝓝 (ENNReal.ofReal (q E c) / ENNReal.ofReal E)) :=
        ENNReal.Tendsto.div_const
          (ENNReal.tendsto_ofReal (((hq E).tendsto c).comp huc)) (Or.inl h0)
      exact h1.liminf_eq.ge
  calc ∫⁻ E, ENNReal.ofReal (q E c) / ENNReal.ofReal E ∂μ
      ≤ ∫⁻ E, liminf (fun j => ENNReal.ofReal (q E (u j)) / ENNReal.ofReal E) atTop ∂μ :=
        lintegral_mono hlow
    _ ≤ liminf (fun j => ∫⁻ E, ENNReal.ofReal (q E (u j)) / ENNReal.ofReal E ∂μ) atTop :=
        lintegral_liminf_le' fun j => (hqm (u j)).ennreal_ofReal.div (by fun_prop)
    _ ≤ liminf (fun j => ENNReal.ofReal (r (u j))) atTop := by
        refine liminf_le_liminf (.of_forall fun j => ?_)
        obtain ⟨i, hi⟩ := hu j
        rw [← hi]
        exact h i
    _ = ENNReal.ofReal (r c) :=
        (ENNReal.tendsto_ofReal ((hr.tendsto c).comp huc)).liminf_eq

end Polarizations

section Fibres

variable {L : Kernel (ℝ × ℝ) ℝ}

/-- The matrix of the `n`-th moments of a fibre. -/
def fibreMoment (L : Kernel (ℝ × ℝ) ℝ) (D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ) (n : ℕ)
    (k : ℝ × ℝ) : Matrix Bool Bool ℂ :=
  fun α β => ∫ E, (E : ℂ) ^ n * unitDensity D (k, E) α β ∂(L k)

/-- Almost every fibre has all moments. -/
theorem IsInfraredState.ae_integrable_fibre (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) [IsSFiniteKernel L]
    (hL : fibreMeasure ν D = bzMeasure ⊗ₘ L) : ∀ᵐ k ∂bzMeasure, ∀ (n : ℕ) (α β : Bool),
      Integrable (fun E : ℝ => (E : ℂ) ^ n * unitDensity D (k, E) α β) (L k) := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun α => ae_all_iff.mpr fun β => ?_
  have h1 := (fibre_integral hD hL (G := fun p => (p.2 : ℂ) ^ n)
    (hω.integrable_moment hD n α β)).1
  exact ((Measure.integrable_compProd_iff h1.1).mp h1).1

theorem IsInfraredState.integrable_fibreMoment (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) [IsSFiniteKernel L]
    (hL : fibreMeasure ν D = bzMeasure ⊗ₘ L) (n : ℕ) (α β : Bool) :
    Integrable (fun k => fibreMoment L D n k α β) bzMeasure := by
  have h1 := (fibre_integral hD hL (G := fun p => (p.2 : ℂ) ^ n)
    (hω.integrable_moment hD n α β)).1
  have h2 := MeasureTheory.Integrable.integral_compProd (κ := Kernel.const Unit bzMeasure)
    (η := Kernel.prodMkLeft Unit L) (a := ()) h1
  simpa [fibreMoment] using h2

/-- **The odd moments of almost every fibre** are the entries of the trigonometric polynomial. -/
theorem IsInfraredState.ae_fibreMoment_eq (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) [IsSFiniteKernel L]
    (hL : fibreMeasure ν D = bzMeasure ⊗ₘ L) {n : ℕ} (hn : Odd n) :
    ∀ᵐ k ∂bzMeasure, fibreMoment L D n k = momentMatrix ω Δ a n k := by
  have h1 : ∀ᵐ k ∂bzMeasure, ∀ α β, fibreMoment L D n k α β = momentMatrix ω Δ a n k α β := by
    refine ae_all_iff.mpr fun α => ae_all_iff.mpr fun β => ?_
    refine (hω.integrable_fibreMoment hD hL n α β).ae_eq_of_forall_setIntegral_eq _ _
      (hω.integrable_momentMatrix hn α β) fun N hN _ => ?_
    have h2 := (fibre_integral hD hL (G := fun p => (p.2 : ℂ) ^ n)
      (hω.integrable_moment hD n α β)).2 N hN
    refine h2.trans ?_
    rw [hω.setIntegral_moment hD hn α β (hN.diff (measurableSet_singleton 0))]
    refine setIntegral_congr_set ?_
    exact sdiff_null_ae_eq_self (bzMeasure_singleton 0)
  filter_upwards [h1] with k hk
  ext α β
  exact hk α β

/-- The energies of almost every fibre are nonnegative. -/
theorem IsJointSpectralMeasure.ae_fibre_nonneg (hD : IsJointSpectralMeasure ω Δ a ν D)
    [IsSFiniteKernel L] (hL : fibreMeasure ν D = bzMeasure ⊗ₘ L) :
    ∀ᵐ k ∂bzMeasure, ∀ᵐ E ∂(L k), 0 ≤ E := by
  have h1 : ∀ᵐ p ∂(bzMeasure ⊗ₘ L), 0 ≤ p.2 := by
    rw [← hL]
    exact (fibreMeasure_absolutelyContinuous ν D).ae_le (hD.ae_mem.mono fun _ hp => hp.2)
  exact Measure.ae_ae_of_ae_compProd h1

/-- **The infrared bound of almost every fibre**, for all polarizations. -/
theorem IsInfraredState.ae_fibre_infrared (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ)
    (hD : IsJointSpectralMeasure ω Δ a ν D) [IsSFiniteKernel L]
    (hL : fibreMeasure ν D = bzMeasure ⊗ₘ L) : ∀ᵐ k ∂bzMeasure, ∀ c : Bool → ℂ,
      ∫⁻ E, ENNReal.ofReal (star (blochK k *ᵥ c) ⬝ᵥ unitDensity D (k, E) *ᵥ (blochK k *ᵥ c)).re
          / ENNReal.ofReal E ∂(L k) ≤
        ENNReal.ofReal ((star c ⬝ᵥ blochK k *ᵥ c).re / (2 * a.coupling Δ)) := by
  let F : (Bool → ℂ) → (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun c p => ENNReal.ofReal
    (star (blochK p.1 *ᵥ c) ⬝ᵥ unitDensity D p *ᵥ (blochK p.1 *ᵥ c)).re / ENNReal.ofReal p.2
  let r : ℝ × ℝ → (Bool → ℂ) → ℝ := fun k c => (star c ⬝ᵥ blochK k *ᵥ c).re / (2 * a.coupling Δ)
  have hunit : ∀ᵐ k ∂bzMeasure, ∀ α β,
      AEMeasurable (fun E => unitDensity D (k, E) α β) (L k) := by
    filter_upwards [hω.ae_integrable_fibre hD hL] with k hk α β
    simpa using (hk 0 α β).1.aemeasurable
  have hF : ∀ c, AEMeasurable (F c) ν := by
    intro c
    refine AEMeasurable.div (AEMeasurable.ennreal_ofReal ?_) (by fun_prop)
    refine Complex.measurable_re.comp_aemeasurable ?_
    change AEMeasurable (fun p : (ℝ × ℝ) × ℝ => ∑ α, star ((blochK p.1 *ᵥ c) α) *
      ∑ β, unitDensity D p α β * (blochK p.1 *ᵥ c) β) ν
    have h1 : ∀ α, Measurable fun p : (ℝ × ℝ) × ℝ => (blochK p.1 *ᵥ c) α := fun α =>
      (continuous_blochK_mulVec c α).measurable.comp measurable_fst
    exact Finset.aemeasurable_fun_sum _ fun α _ =>
      (continuous_star.measurable.comp (h1 α)).aemeasurable.mul (Finset.aemeasurable_fun_sum _
        fun β _ => (aemeasurable_unitDensity hD α β).mul (h1 β).aemeasurable)
  -- the bound for one polarization
  have hone : ∀ c, ∀ᵐ k ∂bzMeasure, ∫⁻ E, F c (k, E) ∂(L k) ≤ ENNReal.ofReal (r k c) := by
    intro c
    obtain ⟨h1, h2⟩ := fibre_lintegral hD hL (hF c)
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ h1 fun N hN _ => ?_
    have h3 : ∀ p, ENNReal.ofReal (densityTrace D p) * F c p = ENNReal.ofReal
        (star (blochK p.1 *ᵥ c) ⬝ᵥ D p *ᵥ (blochK p.1 *ᵥ c)).re / ENNReal.ofReal p.2 := by
      intro p
      simp only [F]
      rw [← mul_div_assoc, ← ENNReal.ofReal_mul (densityTrace_nonneg (hD.posSemidef p))]
      congr 2
      conv_rhs => rw [← densityTrace_smul_unitDensity (hD.posSemidef p)]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [h2 N hN]
    simp_rw [h3]
    have h4 := hω.infrared_bound_aux hg hD c N hN
    have h5 : ∫⁻ p in Prod.fst ⁻¹' (N \ {0}), ENNReal.ofReal (star (blochK p.1 *ᵥ c) ⬝ᵥ
          D p *ᵥ (blochK p.1 *ᵥ c)).re / ENNReal.ofReal p.2 ∂ν ≤
        ∫⁻ p in N ×ˢ Set.univ, ENNReal.ofReal (star (blochK p.1 *ᵥ c) ⬝ᵥ
          D p *ᵥ (blochK p.1 *ᵥ c)).re / ENNReal.ofReal p.2 ∂ν :=
      lintegral_mono_set fun p hp => ⟨hp.1, trivial⟩
    refine h5.trans ?_
    -- divide the infrared bound by two
    obtain ⟨h₀, hh₀⟩ := exists_siteTransform_eq c (Finsupp.single 0 1)
    have hc : ∀ k, siteTransform k h₀ = c := fun k => by
      rw [hh₀, cellTransform, Finsupp.linearCombination_single, phase_zero, one_smul, one_smul]
    have hr : Integrable (fun k => (star c ⬝ᵥ blochK k *ᵥ c).re) bzMeasure := by
      have h1 := (integral_energy h₀).1
      simpa only [hc] using h1
    have hr0 : ∀ k, 0 ≤ (star c ⬝ᵥ blochK k *ᵥ c).re := fun k => by
      have h1 := star_dotProduct_blochK k h₀
      rw [hc] at h1
      rw [h1, Complex.ofReal_re]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h6 : ∫⁻ k in N, ENNReal.ofReal (r k c) ∂bzMeasure =
        ENNReal.ofReal (∫ k in N, r k c ∂bzMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal (hr.div_const _).integrableOn
        (.of_forall fun k => div_nonneg (hr0 k) (by positivity))).symm
    rw [h6]
    have h7 : ∫ k in N, (star c ⬝ᵥ blochK k *ᵥ c).re / a.coupling Δ ∂bzMeasure =
        2 * ∫ k in N, r k c ∂bzMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun k => ?_)
      simp only [r]
      field_simp
    rw [h7, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h4
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h4
  filter_upwards [hunit, ae_all_iff.mpr fun i => hone (TopologicalSpace.denseSeq (Bool → ℂ) i)]
    with k hk1 hk2 c
  refine lintegral_inverse_le_of_dense hk1 (blochK k) (r := r k) ?_ hk2 c
  refine Continuous.div_const (Complex.continuous_re.comp ?_) _
  exact continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)

end Fibres

end HoneycombXXZ
