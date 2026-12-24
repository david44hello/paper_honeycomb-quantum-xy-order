-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SumRuleAuxCaps
public import HoneycombXXZ.GraphBall

/-!
# The order parameter and the static correlations

* The normalized Fourier transform of a graph ball tends to `1/2` at `k = 0` and to `0` elsewhere.
* So the order parameter is the mass `m` of the atom of the joint spectral measure at `k = 0`.
* The static correlations are `m` plus the Fourier coefficients of the regular structure factor.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder ENNReal NNReal
open Filter Topology MeasureTheory ProbabilityTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

section Ball

/-- The indicator field of the graph ball. -/
def ballField (R : ℕ) : Site →₀ ℂ := ∑ u ∈ graphBall R, Finsupp.single u 1

theorem siteObservable_ballField (a : Comp) (R : ℕ) :
    siteObservable a (ballField R) = ∑ u ∈ graphBall R, staggeredAt a u := by
  rw [ballField, map_sum]
  exact Finset.sum_congr rfl fun u _ => siteObservable_single a u

theorem siteTransform_ballField (k : ℝ × ℝ) (R : ℕ) (α : Bool) :
    siteTransform k (ballField R) α = ∑ u ∈ (graphBall R).filter (fun u => u.2 = α), phase k u.1 := by
  rw [ballField, map_sum, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [siteTransform_single, one_mul]

theorem graphBall_card_pos (R : ℕ) : 0 < (graphBall R).card := by
  refine Finset.card_pos.mpr ⟨((0, 0), false), ?_⟩
  induction R with
  | zero => simp [graphBall]
  | succ R ih => exact Finset.mem_union_left _ ih

theorem norm_siteTransform_ballField_le (k : ℝ × ℝ) (R : ℕ) (α : Bool) :
    ‖siteTransform k (ballField R) α / ((graphBall R).card : ℂ)‖ ≤ 1 := by
  have hpos : (0 : ℝ) < (graphBall R).card := Nat.cast_pos.mpr (graphBall_card_pos R)
  rw [norm_div, Complex.norm_natCast, div_le_one hpos, siteTransform_ballField]
  refine (norm_sum_le _ _).trans ?_
  simp only [phase_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Only the sites near the boundary contribute to the transform, up to a factor. -/
theorem norm_siteTransform_ballField_boundary (k : ℝ × ℝ) (d : Cell) (R : ℕ) (α : Bool) :
    ‖phase k d - 1‖ * ‖siteTransform k (ballField R) α‖ ≤
      2 * ((graphBall R).filter fun u => u.2 = α ∧ (u.1 + d, u.2) ∉ graphBall R).card := by
  set S := (graphBall R).filter (fun u => u.2 = α) with hS
  set T := S.map (shiftSites d) with hT
  have h1 : ∑ u ∈ T, phase k u.1 = phase k d * ∑ u ∈ S, phase k u.1 := by
    rw [hT, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change phase k (u.1 + d) = _
    rw [phase_add, mul_comm]
  have h2 : (phase k d - 1) * siteTransform k (ballField R) α =
      ∑ u ∈ T \ S, phase k u.1 - ∑ u ∈ S \ T, phase k u.1 := by
    rw [Finset.sum_sdiff_sub_sum_sdiff, h1, siteTransform_ballField]
    ring
  have hcard : (S \ T).card = (T \ S).card :=
    Finset.card_sdiff_comm (by rw [hT, Finset.card_map])
  have h3 : (T \ S).card ≤
      ((graphBall R).filter fun u => u.2 = α ∧ (u.1 + d, u.2) ∉ graphBall R).card := by
    refine le_of_le_of_eq (Finset.card_le_card (t := ((graphBall R).filter
      fun u => u.2 = α ∧ (u.1 + d, u.2) ∉ graphBall R).map (shiftSites d)) fun v hv => ?_)
      (Finset.card_map _)
    obtain ⟨hvT, hvS⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hvT
    obtain ⟨huB, huα⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨huB, huα, fun h => hvS ?_⟩)
    exact Finset.mem_filter.mpr ⟨h, huα⟩
  have h4 : ∀ U : Finset Site, ‖∑ u ∈ U, phase k u.1‖ ≤ U.card := fun U => by
    refine (norm_sum_le _ _).trans ?_
    simp only [phase_norm, Finset.sum_const, nsmul_eq_mul, mul_one, le_refl]
  rw [← norm_mul, h2]
  refine (norm_sub_le _ _).trans ?_
  have h5 := h4 (T \ S)
  have h6 := h4 (S \ T)
  rw [hcard] at h6
  have h7 : ((T \ S).card : ℝ) ≤
      ((graphBall R).filter fun u => u.2 = α ∧ (u.1 + d, u.2) ∉ graphBall R).card :=
    Nat.cast_le.mpr h3
  linarith

/-- Away from `k = 0` one of the two unit translations has a nontrivial phase. -/
theorem exists_phase_ne_one {k : ℝ × ℝ} (hk : k ∈ brillouin) (h0 : k ≠ 0) :
    ∃ d : Cell, phase k d ≠ 1 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h1 : blochF k = 3 := by
    rw [blochF, h, h]
    norm_num
  have h2 := norm_blochF_lt hk h0
  rw [h1] at h2
  norm_num at h2

/-- **The normalized transform of the graph ball.** -/
theorem tendsto_siteTransform_ballField {k : ℝ × ℝ} (hk : k ∈ brillouin) (α : Bool) :
    Tendsto (fun R => siteTransform k (ballField R) α / ((graphBall R).card : ℂ)) atTop
      (𝓝 (if k = 0 then 1 / 2 else 0)) := by
  split_ifs with h0
  · have h1 := (Complex.continuous_ofReal.tendsto _).comp (graphBall_folner α 0).2
    have h2 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
    rw [h2] at h1
    refine h1.congr fun R => ?_
    have h3 : ∀ c : Cell, phase k c = 1 := fun c => by simp [h0, phase]
    simp only [Function.comp_apply, siteTransform_ballField, h3, Finset.sum_const, nsmul_eq_mul,
      mul_one, Complex.ofReal_div, Complex.ofReal_natCast]
  · obtain ⟨d, hd⟩ := exists_phase_ne_one hk h0
    have hd' : 0 < ‖phase k d - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hd)
    have h1 := ((graphBall_folner α d).1.const_mul (2 / ‖phase k d - 1‖))
    rw [mul_zero] at h1
    refine squeeze_zero_norm (fun R => ?_) h1
    have hpos : (0 : ℝ) < (graphBall R).card := Nat.cast_pos.mpr (graphBall_card_pos R)
    have h2 := norm_siteTransform_ballField_boundary k d R α
    rw [norm_div, Complex.norm_natCast, div_mul_div_comm]
    rw [div_le_div_iff₀ hpos (by positivity)]
    calc ‖siteTransform k (ballField R) α‖ * (‖phase k d - 1‖ * (graphBall R).card)
        = (‖phase k d - 1‖ * ‖siteTransform k (ballField R) α‖) * (graphBall R).card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hpos.le

end Ball

section Atom

variable {Δ : ℝ} {a : Comp} {ω : State} {ν : Measure ((ℝ × ℝ) × ℝ)}
  {D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ}

/-- The mass of the atom at `k = 0` per matrix entry. -/
def atomMass (ν : Measure ((ℝ × ℝ) × ℝ)) (D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ) : ℝ :=
  ∫ p in Prod.fst ⁻¹' {0}, (D p false false).re ∂ν

theorem measurableSet_atom : MeasurableSet (Prod.fst ⁻¹' {0} : Set ((ℝ × ℝ) × ℝ)) :=
  measurable_fst (measurableSet_singleton _)

theorem IsInfraredState.integral_atom (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ)
    (hD : IsJointSpectralMeasure ω Δ a ν D) (α β : Bool) :
    ∫ p in Prod.fst ⁻¹' {0}, D p α β ∂ν = atomMass ν D := by
  rw [atomMass, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hω.density_at_zero hg hD), ae_restrict_mem measurableSet_atom]
    with p h1 h2
  exact h1 h2 α β

/-- **The order parameter is the mass of the atom at `k = 0`.** -/
theorem IsInfraredState.isOrderParameter (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ)
    (hD : IsJointSpectralMeasure ω Δ a ν D) : IsOrderParameter ω a (atomMass ν D) := by
  let t : ℕ → (ℝ × ℝ) → Bool → ℂ := fun R k α =>
    siteTransform k (ballField R) α / ((graphBall R).card : ℂ)
  let u : ℝ × ℝ → ℂ := fun k => if k = 0 then 1 / 2 else 0
  -- the expectation value as an integral
  have h1 : ∀ R, ω ((∑ u ∈ graphBall R, staggeredAt a u) ^ 2) / ((graphBall R).card : ℂ) ^ 2 =
      ∫ p, ∑ α, ∑ β, star (t R p.1 α) * (t R p.1 β * D p α β) ∂ν := by
    intro R
    have h2 := (hω.field_moment hD 0 (ballField R) (ballField R)).2
    have h3 : star (siteObservable a (ballField R)) = siteObservable a (ballField R) := by
      rw [siteObservable_ballField, star_sum]
      exact Finset.sum_congr rfl fun u _ => star_staggeredAt a u
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq] at h2
    rw [h3, siteObservable_ballField, ← sq] at h2
    rw [← h2, ← integral_div]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [fieldForm_eq, t, Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Complex.star_def, map_div₀, Complex.conj_natCast]
    ring
  -- the limit of the integrand
  have h2 : ∫ p, ∑ α, ∑ β, star (u p.1) * (u p.1 * D p α β) ∂ν = atomMass ν D := by
    rw [← hω.integral_atom hg hD false false, ← integral_indicator measurableSet_atom]
    refine integral_congr_ae ?_
    filter_upwards [hω.density_at_zero hg hD] with p hp
    by_cases h0 : p.1 = 0
    · have h3 : p ∈ (Prod.fst ⁻¹' {0} : Set ((ℝ × ℝ) × ℝ)) := h0
      rw [Set.indicator_of_mem h3]
      have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
      simp only [u, ite_eq_left h0, Fintype.sum_bool, hs]
      rw [hp h0 true true, hp h0 true false, hp h0 false true]
      linear_combination (-3 / 4 : ℂ) * hp h0 false false
    · have h3 : p ∉ (Prod.fst ⁻¹' {0} : Set ((ℝ × ℝ) × ℝ)) := h0
      rw [Set.indicator_of_notMem h3]
      simp only [u, ite_eq_right h0, zero_mul, mul_zero, Finset.sum_const_zero]
  unfold IsOrderParameter
  simp_rw [h1]
  rw [← h2]
  refine tendsto_integral_of_dominated_convergence (fun p => ∑ α, ∑ β, ‖D p α β‖) (fun R => ?_)
    (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => (hD.integrable α β).norm)
    (fun R => .of_forall fun p => ?_) ?_
  · have h3 : ∀ α, AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => t R p.1 α) ν := fun α =>
      (((exists_bound_siteTransform (ballField R) α).1.div_const _).comp
        continuous_fst).aestronglyMeasurable
    refine Finset.aestronglyMeasurable_fun_sum _ fun α _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun β _ => ?_
    exact (continuous_star.comp_aestronglyMeasurable (h3 α)).mul
      ((h3 β).mul (hD.integrable α β).1)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun β _ => ?_))
    rw [norm_mul, norm_mul, norm_star]
    have h3 := norm_siteTransform_ballField_le p.1 R α
    have h4 := norm_siteTransform_ballField_le p.1 R β
    calc ‖t R p.1 α‖ * (‖t R p.1 β‖ * ‖D p α β‖) ≤ 1 * (1 * ‖D p α β‖) := by
          gcongr
      _ = ‖D p α β‖ := by ring
  · filter_upwards [hD.ae_mem] with p hp
    have h3 : ∀ α, Tendsto (fun R => t R p.1 α) atTop (𝓝 (u p.1)) := fun α =>
      tendsto_siteTransform_ballField hp.1 α
    refine tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => ?_
    exact ((continuous_star.tendsto _).comp (h3 α)).mul ((h3 β).mul_const _)

/-- **The static correlations.** -/
theorem IsInfraredState.isRegularStructureFactor (hω : IsInfraredState Δ a ω)
    (hg : 0 < a.coupling Δ) (hD : IsJointSpectralMeasure ω Δ a ν D) {L : Kernel (ℝ × ℝ) ℝ}
    [IsSFiniteKernel L] (hL : fibreMeasure ν D = bzMeasure ⊗ₘ L) :
    IsRegularStructureFactor ω a (atomMass ν D) (structureFactor L D) where
  posSemidef := posSemidef_structureFactor hD
  integrable α β := by
    refine (hω.integrable_fibreMoment hD hL 0 α β).congr ?_
    filter_upwards [hω.ae_structureFactor_eq hD hL] with k hk
    rw [hk]
  correlation R α β := by
    have h1 := hω.integral_phase_moment hD 0 α β R
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq] at h1
    have hint : Integrable (fun p => phase p.1 R * D p α β) ν :=
      (hD.integrable α β).bdd_mul (c := 1)
        ((continuous_phase R).comp continuous_fst).aestronglyMeasurable
        (.of_forall fun p => (phase_norm p.1 R).le)
    rw [← h1, ← integral_add_compl measurableSet_atom hint]
    congr 1
    · -- the atom
      rw [← hω.integral_atom hg hD α β]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_atom] with p hp
      have h2 : p.1 = 0 := hp
      simp [h2, phase]
    · -- the absolutely continuous part
      have h2 := (fibre_integral hD hL (G := fun p => phase p.1 R) hint).2 Set.univ MeasurableSet.univ
      have h3 : (Prod.fst ⁻¹' (Set.univ \ {0}) : Set ((ℝ × ℝ) × ℝ)) = (Prod.fst ⁻¹' {0})ᶜ := by
        ext p
        simp
      rw [h3, Measure.restrict_univ] at h2
      rw [← h2]
      refine integral_congr_ae ?_
      filter_upwards [hω.ae_structureFactor_eq hD hL] with k hk
      rw [integral_const_mul, hk]
      simp only [fibreMoment, pow_zero, one_mul]

end Atom

end HoneycombXXZ
