-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Measure theory for the joint spectral measure

* Linear relations between finite measures can be tested on bounded continuous functions.
* An inequality between finite measures can be tested on nonnegative continuous functions.
* Four finite measures that come from a positive sesquilinear form on `ℂ²` have a common density
  with positive semidefinite matrix values.
-/

@[expose] public section

open scoped Matrix ComplexOrder BoundedContinuousFunction ENNReal NNReal
open MeasureTheory Filter Topology

noncomputable section

namespace HoneycombXXZ

section Continuous

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]

/-- A linear relation between finite measures that holds for the integrals of all bounded continuous
functions holds for all measurable sets. -/
theorem sum_measureReal_eq_zero [HasOuterApproxClosed Z] [BorelSpace Z] {ι : Type*} [Fintype ι]
    (m : ι → Measure Z) [∀ i, IsFiniteMeasure (m i)] (t : ι → ℝ)
    (h : ∀ f : Z →ᵇ ℝ, ∑ i, t i * ∫ x, f x ∂(m i) = 0) (s : Set Z) :
    ∑ i, t i * (m i).real s = 0 := by
  -- the relation with the positive coefficients on one side and the negative ones on the other
  let P : (ι → ℝ) → Measure Z := fun r => ∑ i, ENNReal.ofReal (r i) • m i
  have hfin : ∀ (r : ι → ℝ) (i : ι), IsFiniteMeasure (ENNReal.ofReal (r i) • m i) := fun r i =>
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hP : ∀ r, IsFiniteMeasure (P r) := fun r => by
    have := hfin r
    infer_instance
  have hint : ∀ (r : ι → ℝ) (f : Z →ᵇ ℝ), ∫ x, f x ∂(P r) = ∑ i, max (r i) 0 * ∫ x, f x ∂(m i) := by
    intro r f
    have := hfin r
    rw [integral_finset_sum_measure fun i _ => f.integrable _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal', smul_eq_mul]
  have hreal : ∀ r : ι → ℝ, (P r).real s = ∑ i, max (r i) 0 * (m i).real s := by
    intro r
    have := hfin r
    simp only [P, measureReal_def, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul]
    rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  have hPN : P t = P (-t) := by
    have := hP t
    have := hP (-t)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [hint, hint, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ (h f)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_mul, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
  have h1 := hreal t
  rw [hPN, hreal, eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]

/-- An inequality between finite measures can be tested on nonnegative continuous functions. -/
theorem measure_le_of_forall_lintegral_le [TopologicalSpace.PseudoMetrizableSpace Z] [BorelSpace Z]
    {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : Z →ᵇ ℝ≥0, ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν) {s : Set Z} (hs : MeasurableSet s) :
    μ s ≤ ν s := by
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hKc => ?_
  refine le_trans ?_ (measure_mono hK)
  exact le_of_tendsto_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hKc μ)
    (HasOuterApproxClosed.tendsto_lintegral_apprSeq hKc ν) fun n => h _

end Continuous

section Density

variable {Y : Type*} [MeasurableSpace Y]

/-- The Hermitian matrix with the quadratic form
`|a|² dA + |b|² dB + Re(a* b) (dP - dA - dB) + Im(a* b) (dI - dA - dB)`. -/
def polarMatrix (dA dB dP dI : ℝ) : Matrix Bool Bool ℂ := fun α β =>
  match α, β with
  | false, false => dA
  | true, true => dB
  | false, true => ((dP - dA - dB : ℝ) - Complex.I * (dI - dA - dB : ℝ)) / 2
  | true, false => ((dP - dA - dB : ℝ) + Complex.I * (dI - dA - dB : ℝ)) / 2

/-- The quadratic form of `polarMatrix`. -/
def polarForm (dA dB dP dI : ℝ) (c : Bool → ℂ) : ℝ :=
  ‖c false‖ ^ 2 * dA + ‖c true‖ ^ 2 * dB
    + ((starRingEnd ℂ) (c false) * c true).re * (dP - dA - dB)
    + ((starRingEnd ℂ) (c false) * c true).im * (dI - dA - dB)

theorem star_dotProduct_polarMatrix (dA dB dP dI : ℝ) (c : Bool → ℂ) :
    star c ⬝ᵥ polarMatrix dA dB dP dI *ᵥ c = polarForm dA dB dP dI c := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, polarMatrix, polarForm, Pi.star_apply,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  apply Complex.ext <;> simp <;> ring

theorem polarMatrix_isHermitian (dA dB dP dI : ℝ) : (polarMatrix dA dB dP dI).IsHermitian := by
  ext α β
  cases α <;> cases β <;> simp [polarMatrix, Matrix.conjTranspose_apply, sub_eq_add_neg]

theorem polarMatrix_posSemidef {dA dB dP dI : ℝ} (h : ∀ c, 0 ≤ polarForm dA dB dP dI c) :
    (polarMatrix dA dB dP dI).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (polarMatrix_isHermitian _ _ _ _) fun c => ?_
  rw [star_dotProduct_polarMatrix]
  exact Complex.zero_le_real.mpr (h c)

theorem continuous_polarForm (dA dB dP dI : ℝ) : Continuous (polarForm dA dB dP dI) := by
  unfold polarForm
  fun_prop

/-- Four finite measures that come from a positive sesquilinear form on `ℂ²` have a common density
with positive semidefinite matrix values. -/
theorem exists_matrix_density (A B P I : Measure Y) [IsFiniteMeasure A] [IsFiniteMeasure B]
    [IsFiniteMeasure P] [IsFiniteMeasure I]
    (hpos : ∀ s, MeasurableSet s → ∀ c : Bool → ℂ,
      0 ≤ polarForm (A.real s) (B.real s) (P.real s) (I.real s) c) :
    ∃ D : Y → Matrix Bool Bool ℂ, (∀ p, (D p).PosSemidef) ∧
      (∀ α β, Integrable (fun p => D p α β) (A + B)) ∧
      ∀ G : Y → ℂ, Integrable G A → Integrable G B → Integrable G P → Integrable G I →
        (∫ p, G p * D p false false ∂(A + B) = ∫ p, G p ∂A) ∧
        (∫ p, G p * D p true true ∂(A + B) = ∫ p, G p ∂B) ∧
        (∫ p, G p * D p false true ∂(A + B) =
          ((∫ p, G p ∂P - ∫ p, G p ∂A - ∫ p, G p ∂B)
            - Complex.I * (∫ p, G p ∂I - ∫ p, G p ∂A - ∫ p, G p ∂B)) / 2) ∧
        (∫ p, G p * D p true false ∂(A + B) =
          ((∫ p, G p ∂P - ∫ p, G p ∂A - ∫ p, G p ∂B)
            + Complex.I * (∫ p, G p ∂I - ∫ p, G p ∂A - ∫ p, G p ∂B)) / 2) := by
  set ν := A + B with hν
  -- all four measures are absolutely continuous
  have hA : A ≪ ν := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hB : B ≪ ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hzero : ∀ s, MeasurableSet s → ν s = 0 → A.real s = 0 ∧ B.real s = 0 := by
    intro s _ h0
    rw [hν, Measure.add_apply, add_eq_zero] at h0
    simp [measureReal_def, h0.1, h0.2]
  have hP : P ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    obtain ⟨h1, h2⟩ := hzero s hs h0
    have h3 := hpos s hs fun α => if α then -1 else 1
    simp only [polarForm, h1, h2] at h3
    have h4 : P.real s = 0 := le_antisymm (by simpa using h3) measureReal_nonneg
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using h4
  have hI : I ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    obtain ⟨h1, h2⟩ := hzero s hs h0
    have h3 := hpos s hs fun α => if α then -Complex.I else 1
    simp only [polarForm, h1, h2] at h3
    have h4 : I.real s = 0 := le_antisymm (by simpa using h3) measureReal_nonneg
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using h4
  -- the densities
  let d : Measure Y → Y → ℝ := fun m p => (m.rnDeriv ν p).toReal
  let D₀ : Y → Matrix Bool Bool ℂ := fun p => polarMatrix (d A p) (d B p) (d P p) (d I p)
  have hd : ∀ m : Measure Y, IsFiniteMeasure m → Integrable (d m) ν := fun m _ =>
    Measure.integrable_toReal_rnDeriv
  have hset : ∀ (m : Measure Y) (_ : IsFiniteMeasure m) (_ : m ≪ ν) (s : Set Y),
      ∫ p in s, d m p ∂ν = m.real s := fun m _ hm s => Measure.setIntegral_toReal_rnDeriv hm s
  -- the matrix of the densities is positive semidefinite almost everywhere
  have hform : ∀ c : Bool → ℂ, ∀ᵐ p ∂ν, 0 ≤ polarForm (d A p) (d B p) (d P p) (d I p) c := by
    intro c
    have hAi := hd A inferInstance
    have hBi := hd B inferInstance
    have hPi := hd P inferInstance
    have hIi := hd I inferInstance
    refine ae_nonneg_of_forall_setIntegral_nonneg ?_ fun s hs _ => ?_
    · unfold polarForm
      exact (((hAi.const_mul _).add (hBi.const_mul _)).add
        (((hPi.sub hAi).sub hBi).const_mul _)).add (((hIi.sub hAi).sub hBi).const_mul _)
    · have h1 := hpos s hs c
      rw [← hset A inferInstance hA s, ← hset B inferInstance hB s, ← hset P inferInstance hP s,
        ← hset I inferInstance hI s] at h1
      refine h1.trans_eq ?_
      unfold polarForm
      have hAs := hAi.integrableOn (s := s)
      have hBs := hBi.integrableOn (s := s)
      have hPs := hPi.integrableOn (s := s)
      have hIs := hIi.integrableOn (s := s)
      rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_sub, integral_sub, integral_sub,
        integral_sub]
      · exact hIs
      · exact hAs
      · exact hIs.sub hAs
      · exact hBs
      · exact hPs
      · exact hAs
      · exact hPs.sub hAs
      · exact hBs
      · exact hAs.const_mul _
      · exact hBs.const_mul _
      · exact (hAs.const_mul _).add (hBs.const_mul _)
      · exact ((hPs.sub hAs).sub hBs).const_mul _
      · exact ((hAs.const_mul _).add (hBs.const_mul _)).add (((hPs.sub hAs).sub hBs).const_mul _)
      · exact ((hIs.sub hAs).sub hBs).const_mul _
  have hpsd : ∀ᵐ p ∂ν, (D₀ p).PosSemidef := by
    have h1 := ae_all_iff.mpr fun n : ℕ => hform (TopologicalSpace.denseSeq (Bool → ℂ) n)
    filter_upwards [h1] with p hp
    refine polarMatrix_posSemidef fun c => ?_
    have h2 : IsClosed {c : Bool → ℂ | 0 ≤ polarForm (d A p) (d B p) (d P p) (d I p) c} :=
      isClosed_le continuous_const (continuous_polarForm _ _ _ _)
    exact (TopologicalSpace.denseRange_denseSeq (Bool → ℂ)).induction_on (p := fun c =>
      0 ≤ polarForm (d A p) (d B p) (d P p) (d I p) c) c h2 hp
  classical
  let D : Y → Matrix Bool Bool ℂ := fun p => if (D₀ p).PosSemidef then D₀ p else 0
  have hD : ∀ᵐ p ∂ν, D p = D₀ p := by
    filter_upwards [hpsd] with p hp
    exact if_pos hp
  have hdc : ∀ m : Measure Y, IsFiniteMeasure m → Integrable (fun p => (d m p : ℂ)) ν :=
    fun m hm => (hd m hm).ofReal
  have hD₀ : ∀ α β, Integrable (fun p => D₀ p α β) ν := by
    have h1 : Integrable (fun p => ((d P p - d A p - d B p : ℝ) : ℂ)) ν :=
      (((hd P inferInstance).sub (hd A inferInstance)).sub (hd B inferInstance)).ofReal
    have h2 : Integrable (fun p => ((d I p - d A p - d B p : ℝ) : ℂ)) ν :=
      (((hd I inferInstance).sub (hd A inferInstance)).sub (hd B inferInstance)).ofReal
    intro α β
    cases α <;> cases β
    · exact hdc A inferInstance
    · exact (h1.sub (h2.const_mul Complex.I)).div_const 2
    · exact (h1.add (h2.const_mul Complex.I)).div_const 2
    · exact hdc B inferInstance
  refine ⟨D, fun p => ?_, fun α β => ?_, fun G hGA hGB hGP hGI => ?_⟩
  · by_cases hp : (D₀ p).PosSemidef
    · simpa only [D, if_pos hp] using hp
    · simpa only [D, if_neg hp] using Matrix.PosSemidef.zero
  · refine (hD₀ α β).congr ?_
    filter_upwards [hD] with p hp
    rw [hp]
  · -- the integrals against the densities
    have hi : ∀ (m : Measure Y) (_ : IsFiniteMeasure m) (_ : m ≪ ν), Integrable G m →
        Integrable (fun p => G p * (d m p : ℂ)) ν ∧ ∫ p, G p * (d m p : ℂ) ∂ν = ∫ p, G p ∂m := by
      intro m _ hm hG
      have h1 : (fun p => G p * (d m p : ℂ)) = fun p => (m.rnDeriv ν p).toReal • G p := by
        funext p
        rw [Complex.real_smul, mul_comm]
      rw [h1]
      exact ⟨(integrable_rnDeriv_smul_iff hm).mpr hG, integral_rnDeriv_smul hm⟩
    obtain ⟨iA, eA⟩ := hi A inferInstance hA hGA
    obtain ⟨iB, eB⟩ := hi B inferInstance hB hGB
    obtain ⟨iP, eP⟩ := hi P inferInstance hP hGP
    obtain ⟨iI, eI⟩ := hi I inferInstance hI hGI
    have hcongr : ∀ α β, ∫ p, G p * D p α β ∂ν = ∫ p, G p * D₀ p α β ∂ν := fun α β =>
      integral_congr_ae (by filter_upwards [hD] with p hp; rw [hp])
    have hsub : ∀ m : Measure Y, Integrable (fun p => G p * (d m p : ℂ)) ν →
        ∫ p, G p * (d m p : ℂ) ∂ν = ∫ p, G p ∂m →
        Integrable (fun p => G p * (d m p : ℂ) - G p * (d A p : ℂ) - G p * (d B p : ℂ)) ν ∧
        ∫ p, (G p * (d m p : ℂ) - G p * (d A p : ℂ) - G p * (d B p : ℂ)) ∂ν =
          ∫ p, G p ∂m - ∫ p, G p ∂A - ∫ p, G p ∂B := by
      intro m im em
      refine ⟨(im.sub iA).sub iB, (integral_sub (im.sub iA) iB).trans ?_⟩
      rw [← em, ← eA, ← eB]
      exact congrArg (· - _) (integral_sub im iA)
    obtain ⟨jP, fP⟩ := hsub P iP eP
    obtain ⟨jI, fI⟩ := hsub I iI eI
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcongr]; exact eA
    · rw [hcongr]; exact eB
    · rw [hcongr, ← fP, ← fI, ← integral_const_mul, ← integral_sub jP (jI.const_mul _),
        ← integral_div]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [D₀, polarMatrix]
      push_cast
      ring
    · rw [hcongr, ← fP, ← fI, ← integral_const_mul, ← integral_add jP (jI.const_mul _),
        ← integral_div]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [D₀, polarMatrix]
      push_cast
      ring

end Density

end HoneycombXXZ
