-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SumRuleStatement
public import HoneycombXXZ.SumRuleAuxOrder

/-!
# The staggered magnetization of large balls

Let `M_R` be the mean of the staggered spins over the graph ball `B_R`. All its correlations are
integrals over the joint spectral measure, and in the limit `R → ∞` only the atom at `k = 0`
contributes. The atom has the mass `m` and lives at zero energy. So the vectors `M_R Ω` converge,
`ω(τ_u M_R) → m`, `ω(M_R M_R) → m`, and `[H, M_R] Ω → 0`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

variable {Δ : ℝ} {a : Comp} {ω : State} {ν : Measure ((ℝ × ℝ) × ℝ)}
  {D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ}

section Means

/-- The mean of the staggered spins over the graph ball. -/
def ballMean (a : Comp) (R : ℕ) : LocalAlgebra :=
  ((graphBall R).card : ℂ)⁻¹ • ∑ u ∈ graphBall R, staggeredAt a u

/-- The normalized indicator field of the graph ball. -/
def ballWeight (R : ℕ) : Site →₀ ℂ := ((graphBall R).card : ℂ)⁻¹ • ballField R

theorem siteObservable_ballWeight (a : Comp) (R : ℕ) :
    siteObservable a (ballWeight R) = ballMean a R := by
  rw [ballWeight, map_smul, siteObservable_ballField, ballMean]

theorem siteTransform_ballWeight (k : ℝ × ℝ) (R : ℕ) (α : Bool) :
    siteTransform k (ballWeight R) α =
      siteTransform k (ballField R) α / ((graphBall R).card : ℂ) := by
  rw [ballWeight, map_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]

theorem star_ballMean (a : Comp) (R : ℕ) : star (ballMean a R) = ballMean a R := by
  rw [ballMean, star_smul, star_sum, Complex.star_def, map_inv₀, Complex.conj_natCast]
  simp only [star_staggeredAt]

/-- The limit of the transforms of the balls. -/
def ballLimit (k : ℝ × ℝ) (_ : Bool) : ℂ := if k = 0 then 1 / 2 else 0

theorem norm_siteTransform_ballWeight_le (k : ℝ × ℝ) (R : ℕ) (α : Bool) :
    ‖siteTransform k (ballWeight R) α‖ ≤ 1 := by
  rw [siteTransform_ballWeight]
  exact norm_siteTransform_ballField_le k R α

theorem tendsto_siteTransform_ballWeight {k : ℝ × ℝ} (hk : k ∈ brillouin) (α : Bool) :
    Tendsto (fun R => siteTransform k (ballWeight R) α) atTop (𝓝 (ballLimit k α)) := by
  simp only [siteTransform_ballWeight]
  exact tendsto_siteTransform_ballField hk α

end Means

/-- Dominated convergence for the moments of two sequences of fields. -/
theorem IsInfraredState.tendsto_field_moment (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) (n : ℕ) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w w' : ι → Site →₀ ℂ} {x y : ℝ × ℝ → Bool → ℂ}
    (hw : ∀ i k α, ‖siteTransform k (w i) α‖ ≤ 2) (hw' : ∀ i k α, ‖siteTransform k (w' i) α‖ ≤ 2)
    (hx : ∀ k ∈ brillouin, ∀ α, Tendsto (fun i => siteTransform k (w i) α) l (𝓝 (x k α)))
    (hy : ∀ k ∈ brillouin, ∀ α, Tendsto (fun i => siteTransform k (w' i) α) l (𝓝 (y k α))) :
    Tendsto (fun i => ω (star (siteObservable a (w i)) *
        (commutatorH Δ)^[n] (siteObservable a (w' i)))) l
      (𝓝 (∫ p, (p.2 : ℂ) ^ n * ∑ α, ∑ β, star (x p.1 α) * (y p.1 β * D p α β) ∂ν)) := by
  simp_rw [← fun i => (hω.field_moment hD n (w i) (w' i)).2]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => ∑ α, ∑ β, 4 * ‖(p.2 : ℂ) ^ n * D p α β‖)
    (.of_forall fun i => (hω.field_moment hD n (w i) (w' i)).1.1)
    (.of_forall fun i => .of_forall fun p => ?_)
    (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
      (hω.integrable_moment hD n α β).norm.const_mul _) ?_
  · rw [fieldForm_eq, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    have h1 := hw i p.1 α
    have h2 := hw' i p.1 β
    simp only [norm_mul, norm_star]
    calc ‖(p.2 : ℂ) ^ n‖ *
          (‖siteTransform p.1 (w i) α‖ * (‖siteTransform p.1 (w' i) β‖ * ‖D p α β‖))
        ≤ ‖(p.2 : ℂ) ^ n‖ * (2 * (2 * ‖D p α β‖)) := by gcongr
      _ = 4 * (‖(p.2 : ℂ) ^ n‖ * ‖D p α β‖) := by ring
  · filter_upwards [hD.ae_mem] with p hp
    simp only [fieldForm_eq]
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => ?_)
    exact ((continuous_star.tendsto _).comp (hx p.1 hp.1 α)).mul ((hy p.1 hp.1 β).mul_const _)

/-- **The atom at `k = 0` lives at zero energy.** The first moment has the density `momentMatrix`
with respect to the momentum, so it has no atom. -/
theorem IsInfraredState.atom_energy_zero (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ)
    (hD : IsJointSpectralMeasure ω Δ a ν D) :
    ∀ᵐ p ∂ν, p.1 = 0 → ∀ α β, (p.2 : ℂ) * D p α β = 0 := by
  have h1 := hω.setIntegral_moment hD (n := 1) (by decide) false false (measurableSet_singleton 0)
  rw [setIntegral_measure_zero _ (bzMeasure_singleton 0)] at h1
  have hint := hω.integrable_moment hD 1 false false
  simp only [pow_one] at h1 hint
  have h2 : ∫ p in Prod.fst ⁻¹' {0}, ((p.2 : ℂ) * D p false false).re ∂ν = 0 := by
    have h3 := integral_re (𝕜 := ℂ) (hint.restrict (s := Prod.fst ⁻¹' {0}))
    rw [h1] at h3
    simpa using h3
  have h3 : 0 ≤ᵐ[ν.restrict (Prod.fst ⁻¹' {0})] fun p => ((p.2 : ℂ) * D p false false).re := by
    filter_upwards [ae_restrict_of_ae hD.ae_mem] with p hp
    change 0 ≤ ((p.2 : ℂ) * D p false false).re
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg hp.2 (Complex.nonneg_iff.mp (hD.posSemidef p).diag_nonneg).1
  have h4 := (setIntegral_eq_zero_iff_of_nonneg_ae h3 hint.re.integrableOn).mp h2
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_atom] at h4
  filter_upwards [h4, hω.density_at_zero hg hD] with p h5 h6 hp α β
  have h7 := h5 hp
  rw [Complex.re_ofReal_mul, Pi.zero_apply] at h7
  rw [h6 hp α β, ← Complex.ofReal_mul, h7, Complex.ofReal_zero]

section Limits

/-- The mean converges in the GNS space. -/
theorem IsInfraredState.cauchySeq_ballMean (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) :
    CauchySeq fun R => gnsVector ω (ballMean a R) := by
  let w : ℕ × ℕ → Site →₀ ℂ := fun q => ballWeight q.1 - ballWeight q.2
  have hw : ∀ i k α, ‖siteTransform k (w i) α‖ ≤ 2 := fun i k α => by
    simp only [w, map_sub, Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_siteTransform_ballWeight_le k i.1 α, norm_siteTransform_ballWeight_le k i.2 α]
  have hlim : ∀ k ∈ brillouin, ∀ α,
      Tendsto (fun i => siteTransform k (w i) α) atTop (𝓝 ((fun _ _ => 0 : ℝ × ℝ → Bool → ℂ) k α)) :=
    fun k hk α => by
      have h1 := tendsto_siteTransform_ballWeight hk α
      have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
        rw [← prod_atTop_atTop_eq]
        exact tendsto_fst
      have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
        rw [← prod_atTop_atTop_eq]
        exact tendsto_snd
      have h2 := (h1.comp hfst).sub (h1.comp hsnd)
      rw [sub_self] at h2
      refine h2.congr fun i => ?_
      simp only [w, map_sub, Pi.sub_apply, Function.comp_apply]
  have h1 := hω.tendsto_field_moment hD 0 hw hw hlim hlim
  simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, integral_zero,
    Function.iterate_zero, id_eq] at h1
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  have h3 := (Real.continuous_sqrt.tendsto _).comp h2
  rw [Complex.zero_re, Real.sqrt_zero] at h3
  refine h3.congr fun q => ?_
  simp only [Function.comp_apply]
  rw [← norm_gnsVector_sq, Real.sqrt_sq (norm_nonneg _), dist_eq_norm, ← map_sub]
  simp only [w, map_sub, siteObservable_ballWeight]

/-- The correlation of one staggered spin with the mean tends to the squared order parameter. -/
theorem IsInfraredState.tendsto_staggered_ballMean (hω : IsInfraredState Δ a ω)
    (hg : 0 < a.coupling Δ) (hD : IsJointSpectralMeasure ω Δ a ν D) (u : Site) :
    Tendsto (fun R => ω (staggeredAt a u * ballMean a R)) atTop (𝓝 (atomMass ν D : ℂ)) := by
  have h1 := hω.tendsto_field_moment hD 0 (l := atTop) (w := fun _ : ℕ => Finsupp.single u 1)
    (w' := ballWeight) (x := fun k α => siteTransform k (Finsupp.single u 1) α) (y := ballLimit)
    (fun _ k α => by
      rw [siteTransform_single]
      split_ifs
      · rw [one_mul, phase_norm]
        norm_num
      · norm_num)
    (fun R k α => (norm_siteTransform_ballWeight_le k R α).trans (by norm_num))
    (fun _ _ _ => tendsto_const_nhds) (fun _ hk α => tendsto_siteTransform_ballWeight hk α)
  simp only [Function.iterate_zero, id_eq, siteObservable_single, siteObservable_ballWeight,
    star_staggeredAt] at h1
  convert h1 using 2
  rw [← hω.integral_atom hg hD false false, ← integral_indicator measurableSet_atom]
  refine integral_congr_ae ?_
  filter_upwards [hω.density_at_zero hg hD] with p hp
  by_cases h0 : p.1 = 0
  · have h3 : p ∈ (Prod.fst ⁻¹' {0} : Set ((ℝ × ℝ) × ℝ)) := h0
    have h4 : phase p.1 u.1 = 1 := by simp [h0, phase]
    rw [Set.indicator_of_mem h3]
    have h5 : ∀ α β, D p α β = D p false false := fun α β => by rw [hp h0 α β, ← hp h0 false false]
    simp only [ballLimit, ite_eq_left h0, siteTransform_single, h4, h5]
    rcases u with ⟨c, s⟩
    cases s <;> simp
  · have h3 : p ∉ (Prod.fst ⁻¹' {0} : Set ((ℝ × ℝ) × ℝ)) := h0
    rw [Set.indicator_of_notMem h3]
    simp only [ballLimit, ite_eq_right h0, zero_mul, mul_zero, Finset.sum_const_zero]

/-- The commutator of the mean with the Hamiltonian tends to zero in the GNS space. -/
theorem IsInfraredState.tendsto_commutatorH_ballMean (hω : IsInfraredState Δ a ω)
    (hg : 0 < a.coupling Δ) (hD : IsJointSpectralMeasure ω Δ a ν D) :
    Tendsto (fun R => gnsVector ω (commutatorH Δ (ballMean a R))) atTop (𝓝 0) := by
  have hb : ∀ (R : ℕ) k α, ‖siteTransform k (ballWeight R) α‖ ≤ 2 := fun R k α =>
    (norm_siteTransform_ballWeight_le k R α).trans (by norm_num)
  have h1 := hω.tendsto_field_moment hD 2 hb hb
    (fun _ hk α => tendsto_siteTransform_ballWeight hk α)
    (fun _ hk α => tendsto_siteTransform_ballWeight hk α)
  -- the limit is zero, because the atom lives at zero energy
  have h2 : ∫ p, (p.2 : ℂ) ^ 2 * ∑ α, ∑ β, star (ballLimit p.1 α) * (ballLimit p.1 β * D p α β) ∂ν =
      0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hω.atom_energy_zero hg hD] with p hp
    by_cases h0 : p.1 = 0
    · rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun β _ => ?_
      calc (p.2 : ℂ) ^ 2 * (star (ballLimit p.1 α) * (ballLimit p.1 β * D p α β))
          = (p.2 : ℂ) * star (ballLimit p.1 α) * ballLimit p.1 β * ((p.2 : ℂ) * D p α β) := by ring
        _ = 0 := by rw [hp h0 α β, mul_zero]
    · simp only [ballLimit, ite_eq_right h0, zero_mul, mul_zero, Finset.sum_const_zero,
        Pi.zero_apply]
  rw [h2] at h1
  simp only [siteObservable_ballWeight] at h1
  have h3 := (Real.continuous_sqrt.tendsto _).comp ((Complex.continuous_re.tendsto _).comp h1)
  rw [Complex.zero_re, Real.sqrt_zero] at h3
  refine squeeze_zero_norm (fun R => le_of_eq ?_) h3
  simp only [Function.comp_apply]
  have h4 : ω (star (ballMean a R) * (commutatorH Δ)^[2] (ballMean a R)) =
      ω (star (commutatorH Δ (ballMean a R)) * commutatorH Δ (ballMean a R)) :=
    (hω.commutatorH_symm _ _).symm
  rw [h4, ← norm_gnsVector_sq, Real.sqrt_sq (norm_nonneg _)]

end Limits

end HoneycombXXZ
