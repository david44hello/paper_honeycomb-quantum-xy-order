-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SumRuleAuxFibre
public import HoneycombXXZ.StieltjesCap

/-!
# The regular structure factor and its caps

The structure factor `S(k)` is the total mass of the fibre of the joint spectral measure. In each
band it is the total mass of a measure on `[0, ∞)` with inverse moment at most `χ̄_s / 2` and with
the odd moments of the band of `momentMatrix`, so it obeys the Stieltjes caps.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder ENNReal NNReal
open Filter Topology MeasureTheory ProbabilityTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

section OneFibre

/-- The entrywise integral of matrices. -/
def matrixIntegral (μ : Measure ℝ) (M : ℝ → Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  fun α β => ∫ E, M E α β ∂μ

/-- The quadratic form of an integral of matrices. -/
theorem quadratic_integral {μ : Measure ℝ} {M : ℝ → Matrix Bool Bool ℂ}
    (hM : ∀ α β, Integrable (fun E => M E α β) μ) (v : Bool → ℂ) :
    Integrable (fun E => star v ⬝ᵥ M E *ᵥ v) μ ∧
      star v ⬝ᵥ matrixIntegral μ M *ᵥ v = ∫ E, star v ⬝ᵥ M E *ᵥ v ∂μ := by
  have h1 : ∀ N : Matrix Bool Bool ℂ, star v ⬝ᵥ N *ᵥ v = ∑ α, ∑ β, star (v α) * (N α β * v β) := by
    intro N
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  have h2 : ∀ α β, Integrable (fun E => star (v α) * (M E α β * v β)) μ := fun α β =>
    ((hM α β).mul_const _).const_mul _
  have h3 : ∀ α, Integrable (fun E => ∑ β, star (v α) * (M E α β * v β)) μ := fun α =>
    integrable_finsetSum _ fun β _ => h2 α β
  have h4 : (fun E => star v ⬝ᵥ M E *ᵥ v) = fun E => ∑ α, ∑ β, star (v α) * (M E α β * v β) :=
    funext fun E => h1 (M E)
  rw [h4, h1]
  refine ⟨integrable_finsetSum _ fun α _ => h3 α, ?_⟩
  rw [integral_finsetSum _ fun α _ => h3 α]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => h2 α β]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_const_mul, integral_mul_const]
  rfl

/-- The integral of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_integral {μ : Measure ℝ} {M : ℝ → Matrix Bool Bool ℂ}
    (hM : ∀ α β, Integrable (fun E => M E α β) μ) (hpos : ∀ E, (M E).PosSemidef) :
    (matrixIntegral μ M).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext α β
    change star (∫ E, M E β α ∂μ) = ∫ E, M E α β ∂μ
    rw [Complex.star_def, ← integral_conj]
    exact integral_congr_ae (.of_forall fun E => (hpos E).1.apply α β)
  · rw [(quadratic_integral hM v).2]
    exact integral_nonneg fun E => (hpos E).dotProduct_mulVec_nonneg v

variable {μ : Measure ℝ} {M : ℝ → Matrix Bool Bool ℂ}

/-- The measure of a polarization `v` on the energies. -/
def polarizedMeasure (μ : Measure ℝ) (M : ℝ → Matrix Bool Bool ℂ) (v : Bool → ℂ) : Measure ℝ :=
  μ.withDensity fun E => ENNReal.ofReal (star v ⬝ᵥ M E *ᵥ v).re

/-- The quadratic form of the matrix of the `n`-th moments. -/
def polarizedMoment (μ : Measure ℝ) (M : ℝ → Matrix Bool Bool ℂ) (v : Bool → ℂ) (n : ℕ) : ℝ :=
  (star v ⬝ᵥ matrixIntegral μ (fun E => ((E : ℂ) ^ n) • M E) *ᵥ v).re

theorem integral_polarizedMeasure (hpos : ∀ E, (M E).PosSemidef)
    (hint : ∀ (n : ℕ) α β, Integrable (fun E : ℝ => (E : ℂ) ^ n * M E α β) μ) (v : Bool → ℂ)
    (n : ℕ) : Integrable (fun E : ℝ => E ^ n) (polarizedMeasure μ M v) ∧
      ∫ E, E ^ n ∂(polarizedMeasure μ M v) = polarizedMoment μ M v n := by
  have h0 : ∀ α β, Integrable (fun E => M E α β) μ := fun α β => by simpa using hint 0 α β
  have hm : AEMeasurable (fun E => ENNReal.ofReal (star v ⬝ᵥ M E *ᵥ v).re) μ :=
    (quadratic_integral h0 v).1.re.1.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ E ∂μ, ENNReal.ofReal (star v ⬝ᵥ M E *ᵥ v).re < ∞ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  obtain ⟨h1, h2⟩ := quadratic_integral (M := fun E => ((E : ℂ) ^ n) • M E)
    (fun α β => by simpa using hint n α β) v
  have h3 : ∀ E : ℝ, (ENNReal.ofReal (star v ⬝ᵥ M E *ᵥ v).re).toReal • E ^ n =
      (star v ⬝ᵥ (((E : ℂ) ^ n) • M E) *ᵥ v).re := by
    intro E
    have h4 := (Complex.nonneg_iff.mp ((hpos E).dotProduct_mulVec_nonneg v)).1
    rw [ENNReal.toReal_ofReal h4, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_comm]
  constructor
  · rw [polarizedMeasure, integrable_withDensity_iff_integrable_smul₀' hm hlt]
    simp_rw [h3]
    exact h1.re
  · rw [polarizedMeasure, integral_withDensity_eq_integral_toReal_smul₀ hm hlt]
    simp_rw [h3]
    rw [polarizedMoment, h2]
    exact integral_re h1

/-- **All caps for one fibre and one polarization.** -/
theorem caps_of_fibre (hpos : ∀ E, (M E).PosSemidef)
    (hint : ∀ (n : ℕ) α β, Integrable (fun E : ℝ => (E : ℂ) ^ n * M E α β) μ)
    (hE : ∀ᵐ E ∂μ, 0 ≤ E) (v : Bool → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hinv : ∫⁻ E, ENNReal.ofReal (star v ⬝ᵥ M E *ᵥ v).re / ENNReal.ofReal E ∂μ ≤
      ENNReal.ofReal A) :
    let m := polarizedMoment μ M v
    m 0 ≤ Real.sqrt (m 1 * A) ∧ (∀ γ : ℝ, 0 < γ → m 0 ≤ (γ * m 1 + A / γ) / 2) ∧
      ∀ ξ₁ ξ₂ : ℝ, 0 < ξ₁ → 0 < ξ₂ →
        let σ := ξ₁ + ξ₂
        let p := ξ₁ * ξ₂
        m 0 ≤ j3Lambda ξ₁ ξ₂ * A
          + (σ ^ 4 - p * σ ^ 2 + 3 * p ^ 2) / (2 * p * σ ^ 3) * m 1
          + (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3) * m 3 + 1 / (2 * p * σ ^ 3) * m 5 := by
  intro m
  have h0 : ∀ α β, Integrable (fun E => M E α β) μ := fun α β => by simpa using hint 0 α β
  have hq := (quadratic_integral h0 v).1.re
  have hfin : IsFiniteMeasure (polarizedMeasure μ M v) := isFiniteMeasure_withDensity_ofReal hq.2
  have hmom := integral_polarizedMeasure hpos hint v
  have hae : ∀ᵐ E ∂(polarizedMeasure μ M v), 0 ≤ E :=
    (withDensity_absolutelyContinuous _ _).ae_le hE
  have hneg : polarizedMeasure μ M v (Set.Iio 0) = 0 := by
    rw [ae_iff] at hae
    simp only [not_le] at hae
    exact hae
  have hmass : (polarizedMeasure μ M v).real Set.univ = m 0 := by
    refine Eq.trans ?_ (hmom 0).2
    simp
  have hinv' : ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂(polarizedMeasure μ M v) ≤ ENNReal.ofReal A := by
    have hm : AEMeasurable (fun E => ENNReal.ofReal (star v ⬝ᵥ M E *ᵥ v).re) μ :=
      hq.1.aemeasurable.ennreal_ofReal
    have hm' : AEMeasurable (fun E : ℝ => (ENNReal.ofReal E)⁻¹) μ := by fun_prop
    rw [polarizedMeasure, lintegral_withDensity_eq_lintegral_mul₀ hm hm']
    simpa only [Pi.mul_apply, div_eq_mul_inv] using hinv
  have h1 : Integrable (fun E : ℝ => E) (polarizedMeasure μ M v) := by simpa using (hmom 1).1
  have hm1 : ∫ E, E ∂(polarizedMeasure μ M v) = m 1 := by simpa using (hmom 1).2
  have hm1' : 0 ≤ m 1 := by
    rw [← hm1]
    exact integral_nonneg_of_ae hae
  have htan : ∀ γ : ℝ, 0 < γ → m 0 ≤ (γ * m 1 + A / γ) / 2 := fun γ hγ => by
    rw [← hmass, ← hm1]
    exact mass_le_tangent hneg hinv' hA h1 hγ
  refine ⟨le_sqrt_of_tangents hm1' hA htan, htan, fun ξ₁ ξ₂ hξ₁ hξ₂ => ?_⟩
  have h2 := (statement41Part1 ξ₁ ξ₂ hξ₁ hξ₂).2.2.2 (polarizedMeasure μ M v) A hfin hneg hinv' hA
    (hmom 5).1
  rw [hmass, hm1, (hmom 3).2, (hmom 5).2] at h2
  exact h2

end OneFibre

section StructureFactor

variable {Δ : ℝ} {a : Comp} {ω : State} {ν : Measure ((ℝ × ℝ) × ℝ)}
  {D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ} {L : Kernel (ℝ × ℝ) ℝ}

open Classical in
/-- The regular structure factor: the total mass of the fibre at `k`. -/
def structureFactor (L : Kernel (ℝ × ℝ) ℝ) (D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ) (k : ℝ × ℝ) :
    Matrix Bool Bool ℂ :=
  if ∀ α β, Integrable (fun E => unitDensity D (k, E) α β) (L k) then fibreMoment L D 0 k else 0

theorem posSemidef_structureFactor (hD : IsJointSpectralMeasure ω Δ a ν D) (k : ℝ × ℝ) :
    (structureFactor L D k).PosSemidef := by
  unfold structureFactor
  split_ifs with h
  · have h1 := posSemidef_integral h fun E => posSemidef_unitDensity (hD.posSemidef (k, E))
    have h2 : fibreMoment L D 0 k = matrixIntegral (L k) fun E => unitDensity D (k, E) := by
      ext α β
      simp only [fibreMoment, matrixIntegral, pow_zero, one_mul]
    rwa [h2]
  · exact .zero

theorem IsInfraredState.ae_structureFactor_eq (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) [IsSFiniteKernel L]
    (hL : fibreMeasure ν D = bzMeasure ⊗ₘ L) :
    ∀ᵐ k ∂bzMeasure, structureFactor L D k = fibreMoment L D 0 k := by
  filter_upwards [hω.ae_integrable_fibre hD hL] with k hk
  exact ite_eq_left fun α β => by simpa using hk 0 α β

theorem ae_ne_zero : ∀ᵐ k ∂bzMeasure, k ≠ 0 := by
  rw [ae_iff]
  simpa using bzMeasure_singleton 0

/-- The inverse moment of a band. -/
theorem band_inverse_moment {g : ℝ} (hg : 0 < g) {μ : Measure ℝ} {M : ℝ → Matrix Bool Bool ℂ}
    {k : ℝ × ℝ} (hk : ‖blochF k‖ < 3) (s : Bool)
    (h : ∀ c : Bool → ℂ, ∫⁻ E, ENNReal.ofReal (star (blochK k *ᵥ c) ⬝ᵥ M E *ᵥ (blochK k *ᵥ c)).re
        / ENNReal.ofReal E ∂μ ≤ ENNReal.ofReal ((star c ⬝ᵥ blochK k *ᵥ c).re / (2 * g))) :
    ∫⁻ E, ENNReal.ofReal (star (bandVector s k) ⬝ᵥ M E *ᵥ bandVector s k).re
      / ENNReal.ofReal E ∂μ ≤ ENNReal.ofReal (chiBar g s k / 2) := by
  have hl : 0 < 3 * (1 - bandY s k) := by linarith [bandY_lt_one hk s]
  set l : ℝ := 3 * (1 - bandY s k) with hldef
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have h1 : blochK k *ᵥ (((l⁻¹ : ℝ) : ℂ) • bandVector s k) = bandVector s k := by
    rw [Matrix.mulVec_smul, blochK_bandVector, ← hldef, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hl.ne', Complex.ofReal_one, one_smul]
  have h2 := h (((l⁻¹ : ℝ) : ℂ) • bandVector s k)
  rw [h1] at h2
  refine h2.trans (le_of_eq ?_)
  congr 1
  rw [star_smul, smul_dotProduct, bandVector_dotProduct, Complex.star_def, Complex.conj_ofReal,
    smul_eq_mul, mul_one, Complex.ofReal_re, chiBar, show 3 * g * (1 - bandY s k) = g * l by
      rw [hldef]; ring]
  field_simp

/-- **The caps of the regular structure factor.** -/
theorem IsInfraredState.ae_caps (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ)
    (hD : IsJointSpectralMeasure ω Δ a ν D) [IsSFiniteKernel L]
    (hL : fibreMeasure ν D = bzMeasure ⊗ₘ L) (s : Bool) : ∀ᵐ k ∂bzMeasure,
      let χ := chiBar (a.coupling Δ) s k / 2
      let m₁ := bandValue s k (momentMatrix ω Δ a 1 k)
      let m₃ := bandValue s k (momentMatrix ω Δ a 3 k)
      let m₅ := bandValue s k (momentMatrix ω Δ a 5 k)
      bandValue s k (structureFactor L D k) ≤ Real.sqrt (m₁ * χ) ∧
      (∀ γ : ℝ, 0 < γ → bandValue s k (structureFactor L D k) ≤ (γ * m₁ + χ / γ) / 2) ∧
      ∀ ξ₁ ξ₂ : ℝ, 0 < ξ₁ → 0 < ξ₂ →
        let σ := ξ₁ + ξ₂
        let p := ξ₁ * ξ₂
        bandValue s k (structureFactor L D k) ≤ j3Lambda ξ₁ ξ₂ * χ
          + (σ ^ 4 - p * σ ^ 2 + 3 * p ^ 2) / (2 * p * σ ^ 3) * m₁
          + (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3) * m₃ + 1 / (2 * p * σ ^ 3) * m₅ := by
  filter_upwards [hω.ae_structureFactor_eq hD hL, hω.ae_integrable_fibre hD hL,
    hω.ae_fibreMoment_eq hD hL (n := 1) (by decide), hω.ae_fibreMoment_eq hD hL (n := 3) (by decide),
    hω.ae_fibreMoment_eq hD hL (n := 5) (by decide), hD.ae_fibre_nonneg hL,
    hω.ae_fibre_infrared hg hD hL, ae_mem_brillouin, ae_ne_zero] with k h0 hint h1 h3 h5 hE hI hk hk0
  have hf := norm_blochF_lt hk hk0
  have hy := bandY_lt_one hf s
  have hA : 0 ≤ chiBar (a.coupling Δ) s k / 2 := by
    have h6 : 0 < 1 - bandY s k := by linarith
    unfold chiBar
    positivity
  have h7 := caps_of_fibre (M := fun E => unitDensity D (k, E))
    (fun E => posSemidef_unitDensity (hD.posSemidef (k, E))) hint hE (bandVector s k) hA
    (band_inverse_moment hg hf s hI)
  have h8 : ∀ n, polarizedMoment (L k) (fun E => unitDensity D (k, E)) (bandVector s k) n =
      bandValue s k (fibreMoment L D n k) := fun n => rfl
  simp only [h8] at h7
  rw [h0, ← h1, ← h3, ← h5]
  exact h7

end StructureFactor

end HoneycombXXZ
