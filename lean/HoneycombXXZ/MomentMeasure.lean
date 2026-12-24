-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.MomentFinite
public import HoneycombXXZ.MomentLimit

/-!
# A measure on the half-line with the moments of a symmetric nonnegative operator
-/

@[expose] public section

open scoped InnerProductSpace
open MeasureTheory

noncomputable section

namespace HoneycombXXZ

/-- A symmetric nonnegative linear operator `L` on a complex vector space `𝓥` that is mapped into a
Hilbert space by `ι` has, for every vector `A`, a finite measure on `[0, ∞)` whose moments are
`⟨ι A, ι (Lⁿ A)⟩`. -/
theorem exists_moment_measure {H 𝓥 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup 𝓥] [Module ℂ 𝓥] (ι : 𝓥 →ₗ[ℂ] H) (L : 𝓥 →ₗ[ℂ] 𝓥)
    (hsymm : ∀ A B, ⟪ι (L A), ι B⟫_ℂ = ⟪ι A, ι (L B)⟫_ℂ)
    (hnonneg : ∀ A, 0 ≤ (⟪ι A, ι (L A)⟫_ℂ).re) (A : 𝓥) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      ∀ n : ℕ, Integrable (fun E : ℝ => E ^ n) μ ∧
        ((∫ E, E ^ n ∂μ : ℝ) : ℂ) = ⟪ι A, ι ((L ^ n) A)⟫_ℂ := by
  have hpair : ∀ (C : 𝓥) (n : ℕ) (c : ℂ),
      ⟪ι (c • C), ι ((L ^ n) (c • C))⟫_ℂ = (starRingEnd ℂ c * c) * ⟪ι C, ι ((L ^ n) C)⟫_ℂ := by
    intro C n c
    rw [map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right]
    ring
  by_cases h0 : ι A = 0
  · refine ⟨0, inferInstance, by simp, fun n => ⟨by simp, ?_⟩⟩
    simp [h0]
  · -- normalize the vector, take the limit of the finite approximations, and scale back
    have hc : 0 < ‖ι A‖ := norm_pos_iff.mpr h0
    set c : ℂ := ((‖ι A‖⁻¹ : ℝ) : ℂ) with hcdef
    have hA' : ‖ι (c • A)‖ = 1 := by
      rw [map_smul, norm_smul, hcdef, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ hc.ne']
    obtain ⟨μ, hμ, hsupp, hmom⟩ := exists_measure_of_finite_moments
      (fun n => (⟪ι (c • A), ι ((L ^ n) (c • A))⟫_ℂ).re) fun N => by
        obtain ⟨μ, hμ, hsupp, hmom⟩ := exists_finite_moment_measure ι L hsymm hnonneg hA' N
        refine ⟨μ, hμ, hsupp, fun n hn => ⟨(hmom n hn).1, ?_⟩⟩
        rw [← (hmom n hn).2, Complex.ofReal_re]
    have him : ∀ n, (⟪ι (c • A), ι ((L ^ n) (c • A))⟫_ℂ).im = 0 := by
      intro n
      obtain ⟨ν, -, -, hν⟩ := exists_finite_moment_measure ι L hsymm hnonneg hA' n
      rw [← (hν n le_rfl).2, Complex.ofReal_im]
    refine ⟨ENNReal.ofReal (‖ι A‖ ^ 2) • μ, ?_, ?_, fun n => ⟨?_, ?_⟩⟩
    · exact Measure.smul_finite μ ENNReal.ofReal_ne_top
    · simp [hsupp]
    · exact (hmom n).1.smul_measure ENNReal.ofReal_ne_top
    · rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), (hmom n).2, smul_eq_mul,
        Complex.ofReal_mul]
      have hre : (((⟪ι (c • A), ι ((L ^ n) (c • A))⟫_ℂ).re : ℝ) : ℂ)
          = ⟪ι (c • A), ι ((L ^ n) (c • A))⟫_ℂ :=
        Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him n])
      rw [hre, hpair, hcdef, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      have : ‖ι A‖ ^ 2 * (‖ι A‖⁻¹ * ‖ι A‖⁻¹) = 1 := by field_simp
      rw [this, Complex.ofReal_one, one_mul]

end HoneycombXXZ
