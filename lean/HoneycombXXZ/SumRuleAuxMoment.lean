-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.JointMeasure
public import HoneycombXXZ.SumRuleAuxMeas

/-!
# Frequency moments of the joint spectral measure

* `∫ e^{-i k·R} Eⁿ D_{αβ} dν = ω(τ_α(0) [H, .. [H, τ_β(R)]])` for all `n`.
* For odd `n` the measure `∫ Eⁿ D dν(·, E)` on the Brillouin zone has the density `momentMatrix`,
  a trigonometric polynomial. In particular it has no atom at `k = 0`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder ENNReal NNReal BoundedContinuousFunction
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

variable {Δ : ℝ} {a : Comp} {ω : State} {ν : Measure ((ℝ × ℝ) × ℝ)}
  {D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ}

section Moments

/-- The moments of the spectral measure of the vector of a field. -/
theorem IsInfraredState.diagonal_moment (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) (n : ℕ) (w : Site →₀ ℂ) :
    Integrable (fun p => (p.2 : ℂ) ^ n * fieldForm D w w p) ν ∧
      ∫ p, (p.2 : ℂ) ^ n * fieldForm D w w p ∂ν =
        ω (star (siteObservable a w) * (commutatorH Δ)^[n] (siteObservable a w)) := by
  obtain ⟨μ, -, huniq, -, -, hmom⟩ := hω.exists_spectralMeasure (siteObservable a w)
  have hμ := huniq _ (hω.isSpectralMeasure_field hD w)
  obtain ⟨h1, h2⟩ := hmom n
  rw [← h2, ← hμ]
  rw [← hμ, fieldMeasure, integrable_map_measure (by fun_prop) measurable_snd.aemeasurable] at h1
  have hm : AEMeasurable (fun p => ENNReal.ofReal (fieldForm D w w p).re) ν :=
    (integrable_fieldForm hD w w).re.1.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ p ∂ν, ENNReal.ofReal (fieldForm D w w p).re < ∞ :=
    .of_forall fun p => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul₀' hm hlt] at h1
  have h3 : ∀ p : (ℝ × ℝ) × ℝ, (((ENNReal.ofReal (fieldForm D w w p).re).toReal • p.2 ^ n : ℝ) : ℂ) =
      (p.2 : ℂ) ^ n * fieldForm D w w p := fun p => by
    obtain ⟨h4, h5⟩ := Complex.nonneg_iff.mp (fieldForm_nonneg hD w p)
    have h6 : fieldForm D w w p = ((fieldForm D w w p).re : ℂ) :=
      Complex.ext rfl (by simp [← h5])
    rw [ENNReal.toReal_ofReal h4, smul_eq_mul, Complex.ofReal_mul, ← h6, Complex.ofReal_pow,
      mul_comm]
  refine ⟨h1.ofReal.congr (.of_forall h3), ?_⟩
  rw [fieldMeasure, integral_map measurable_snd.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul₀ hm hlt, ← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun p => (h3 p).symm)

/-- Polarization of the form `ŵ† D ŵ'`. -/
theorem fieldForm_polarization (w w' : Site →₀ ℂ) (p : (ℝ × ℝ) × ℝ) :
    fieldForm D w w' p = (1 / 2 : ℂ) * (fieldForm D (w + w') (w + w') p
      - Complex.I * fieldForm D (w + Complex.I • w') (w + Complex.I • w') p
      - (1 - Complex.I) * (fieldForm D w w p + fieldForm D w' w' p)) := by
  simp only [fieldForm, map_add, map_smul, star_add, star_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Complex.star_def, Complex.conj_I]
  linear_combination ((1 / 2) * (star (siteTransform p.1 w) ⬝ᵥ D p *ᵥ siteTransform p.1 w')
    - (1 / 2) * (star (siteTransform p.1 w') ⬝ᵥ D p *ᵥ siteTransform p.1 w)
    - (1 / 2) * Complex.I * (star (siteTransform p.1 w') ⬝ᵥ D p *ᵥ siteTransform p.1 w'))
      * Complex.I_sq

theorem commutatorH_iterate_eq (Δ : ℝ) (n : ℕ) (A : LocalAlgebra) :
    (commutatorH Δ)^[n] A = (commutatorLinear Δ ^ n) A := by
  rw [Module.End.pow_apply]
  rfl

/-- Polarization of the moments of the state. -/
theorem state_polarization (ω : State) (Δ : ℝ) (n : ℕ) (A B : LocalAlgebra) :
    ω (star A * (commutatorH Δ)^[n] B) = (1 / 2 : ℂ) *
      (ω (star (A + B) * (commutatorH Δ)^[n] (A + B))
      - Complex.I * ω (star (A + Complex.I • B) * (commutatorH Δ)^[n] (A + Complex.I • B))
      - (1 - Complex.I) * (ω (star A * (commutatorH Δ)^[n] A)
        + ω (star B * (commutatorH Δ)^[n] B))) := by
  simp only [commutatorH_iterate_eq, map_add, map_smul, star_add, star_smul, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_eq_mul, Complex.star_def, Complex.conj_I]
  linear_combination ((1 / 2) * ω (star A * (commutatorLinear Δ ^ n) B)
    - (1 / 2) * ω (star B * (commutatorLinear Δ ^ n) A)
    - (1 / 2) * Complex.I * ω (star B * (commutatorLinear Δ ^ n) B)) * Complex.I_sq

/-- The mixed moments of two fields. -/
theorem IsInfraredState.field_moment (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) (n : ℕ) (w w' : Site →₀ ℂ) :
    Integrable (fun p => (p.2 : ℂ) ^ n * fieldForm D w w' p) ν ∧
      ∫ p, (p.2 : ℂ) ^ n * fieldForm D w w' p ∂ν =
        ω (star (siteObservable a w) * (commutatorH Δ)^[n] (siteObservable a w')) := by
  obtain ⟨i1, e1⟩ := hω.diagonal_moment hD n (w + w')
  obtain ⟨i2, e2⟩ := hω.diagonal_moment hD n (w + Complex.I • w')
  obtain ⟨i3, e3⟩ := hω.diagonal_moment hD n w
  obtain ⟨i4, e4⟩ := hω.diagonal_moment hD n w'
  have h1 : (fun p => (p.2 : ℂ) ^ n * fieldForm D w w' p) = fun p => (1 / 2 : ℂ) *
      ((p.2 : ℂ) ^ n * fieldForm D (w + w') (w + w') p
      - Complex.I * ((p.2 : ℂ) ^ n * fieldForm D (w + Complex.I • w') (w + Complex.I • w') p)
      - (1 - Complex.I) * ((p.2 : ℂ) ^ n * fieldForm D w w p
        + (p.2 : ℂ) ^ n * fieldForm D w' w' p)) := by
    funext p
    rw [fieldForm_polarization w w' p]
    ring
  have i12 := i1.sub (i2.const_mul Complex.I)
  have i34 := (i3.add i4).const_mul (1 - Complex.I)
  rw [h1]
  refine ⟨(i12.sub i34).const_mul _, ?_⟩
  rw [state_polarization, ← map_smul, ← map_add, ← map_add, ← e1, ← e2, ← e3, ← e4,
    integral_const_mul]
  congr 1
  refine (integral_sub i12 i34).trans (congrArg₂ _ ?_ ?_)
  · exact (integral_sub i1 (i2.const_mul Complex.I)).trans (by rw [integral_const_mul])
  · exact (integral_const_mul _ _).trans (congrArg _ (integral_add i3 i4))

theorem siteObservable_single (a : Comp) (u : Site) :
    siteObservable a (Finsupp.single u 1) = staggeredAt a u := by
  rw [siteObservable, Finsupp.linearCombination_single, one_smul]

theorem fieldForm_single (α β : Bool) (R : Cell) (p : (ℝ × ℝ) × ℝ) :
    fieldForm D (Finsupp.single ((0, 0), α) 1) (Finsupp.single (R, β) 1) p =
      phase p.1 R * D p α β := by
  rw [fieldForm_eq, Finset.sum_eq_single_of_mem α (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem β (Finset.mem_univ _)]
  · have h0 : phase p.1 (0, 0) = 1 := phase_zero p.1
    simp [siteTransform_single, h0]
  · intro β' _ hβ
    simp [siteTransform_single, hβ.symm]
  · intro α' _ hα
    simp [siteTransform_single, hα.symm]

theorem IsInfraredState.integrable_moment (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) (n : ℕ) (α β : Bool) :
    Integrable (fun p => (p.2 : ℂ) ^ n * D p α β) ν := by
  refine (hω.field_moment hD n (Finsupp.single ((0, 0), α) 1)
    (Finsupp.single ((0, 0), β) 1)).1.congr (.of_forall fun p => ?_)
  have h0 : phase p.1 (0, 0) = 1 := phase_zero p.1
  simp only [fieldForm_single, h0, one_mul]

/-- **The Fourier coefficients of the frequency moments.** -/
theorem IsInfraredState.integral_phase_moment (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) (n : ℕ) (α β : Bool) (R : Cell) :
    ∫ p, phase p.1 R * ((p.2 : ℂ) ^ n * D p α β) ∂ν =
      ω (staggeredAt a ((0, 0), α) * (commutatorH Δ)^[n] (staggeredAt a (R, β))) := by
  have h1 := (hω.field_moment hD n (Finsupp.single ((0, 0), α) 1) (Finsupp.single (R, β) 1)).2
  rw [siteObservable_single, siteObservable_single, star_staggeredAt] at h1
  rw [← h1]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [fieldForm_single]
  ring

end Moments

section Commutator

theorem star_commutatorH_iterate (Δ : ℝ) (n : ℕ) (A : LocalAlgebra) :
    star ((commutatorH Δ)^[n] A) = (-1 : ℂ) ^ n • (commutatorH Δ)^[n] (star A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := commutatorH_star Δ ((commutatorH Δ)^[n] A)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← neg_eq_iff_eq_neg.mpr h1, ih,
      commutatorH_smul, pow_succ, mul_neg_one, neg_smul]

theorem conjugate_commutatorH_iterate (Δ : ℝ) (n : ℕ) (A : LocalAlgebra) :
    LocalAlgebra.conjugate ((commutatorH Δ)^[n] A) =
      (commutatorH Δ)^[n] (LocalAlgebra.conjugate A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', conjugate_commutatorH, ih]

theorem translate_commutatorH_iterate (Δ : ℝ) (R : Cell) (n : ℕ) (A : LocalAlgebra) :
    LocalAlgebra.translate R ((commutatorH Δ)^[n] A) =
      (commutatorH Δ)^[n] (LocalAlgebra.translate R A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', translate_commutatorH, ih]

/-- For odd `n` the moment is half the expectation value of the commutator. -/
theorem IsInfraredState.commutator_moment (hω : IsInfraredState Δ a ω) {n : ℕ} (hn : Odd n)
    (u v : Site) :
    ω (staggeredAt a u * (commutatorH Δ)^[n] (staggeredAt a v)
      - (commutatorH Δ)^[n] (staggeredAt a v) * staggeredAt a u) / 2 =
      ω (staggeredAt a u * (commutatorH Δ)^[n] (staggeredAt a v)) := by
  set A := staggeredAt a u with hA
  set Y := (commutatorH Δ)^[n] (staggeredAt a v) with hY
  have hsA : star A = A := star_staggeredAt a u
  have hsY : star Y = -Y := by
    rw [hY, star_commutatorH_iterate, star_staggeredAt, hn.neg_one_pow, neg_one_smul]
  -- the moment is real
  have hreal : (starRingEnd ℂ) (ω (A * Y)) = ω (A * Y) := by
    rw [← hω.conjugate, map_mul, hA, hY, conjugate_commutatorH_iterate, conjugate_staggeredAt,
      conjugate_staggeredAt]
  have h1 : ω (Y * A) = -ω (A * Y) := by
    have h2 := ω.conj_star_mul A Y
    rw [hsA, hsY, hreal, neg_mul, map_neg] at h2
    rw [h2, neg_neg]
  rw [map_sub, h1]
  ring

/-- The commutator with a distant staggered spin vanishes. -/
theorem exists_finite_range (ω : State) (Δ : ℝ) (a : Comp) (n : ℕ) (α β : Bool) :
    ∃ T : Finset Cell, ∀ R, R ∉ T →
      ω (staggeredAt a ((0, 0), α) * (commutatorH Δ)^[n] (staggeredAt a (R, β))
        - (commutatorH Δ)^[n] (staggeredAt a (R, β)) * staggeredAt a ((0, 0), α)) = 0 := by
  obtain ⟨X, M, hM⟩ := exists_ofLocal ((commutatorH Δ)^[n] (staggeredAt a ((0, 0), β)))
  refine ⟨X.image fun u => -u.1, fun R hR => ?_⟩
  have h1 : (commutatorH Δ)^[n] (staggeredAt a (R, β)) =
      ofLocal (X.map (shiftSites R)) (embed (mapSites (shiftSites R) X) M) := by
    rw [← translate_ofLocal, ← hM, translate_commutatorH_iterate, translate_staggeredAt]
  have h2 : (((0, 0), α) : Site) ∉ X.map (shiftSites R) := by
    intro h
    obtain ⟨u, hu, huR⟩ := Finset.mem_map.mp h
    refine hR (Finset.mem_image.mpr ⟨u, hu, ?_⟩)
    have h3 : u.1 + R = (0, 0) := congrArg Prod.fst huR
    exact neg_eq_of_add_eq_zero_right h3
  rw [h1, staggeredAt, smul_mul_assoc, mul_smul_comm, spinAt_commute_ofLocal _ h2, sub_self,
    map_zero]

/-- For odd `n` the matrix of moments is a trigonometric polynomial. -/
theorem IsInfraredState.momentMatrix_eq (hω : IsInfraredState Δ a ω) {n : ℕ} (hn : Odd n)
    (α β : Bool) : ∃ T : Finset Cell, (∀ k, momentMatrix ω Δ a n k α β = ∑ R ∈ T, phase k (-R) *
        ω (staggeredAt a ((0, 0), α) * (commutatorH Δ)^[n] (staggeredAt a (R, β)))) ∧
      ∀ R, R ∉ T → ω (staggeredAt a ((0, 0), α) * (commutatorH Δ)^[n] (staggeredAt a (R, β))) = 0 := by
  obtain ⟨T, hT⟩ := exists_finite_range ω Δ a n α β
  have hzero : ∀ R, R ∉ T →
      ω (staggeredAt a ((0, 0), α) * (commutatorH Δ)^[n] (staggeredAt a (R, β))) = 0 := by
    intro R hR
    rw [← hω.commutator_moment hn, hT R hR, zero_div]
  refine ⟨T, fun k => ?_, hzero⟩
  unfold momentMatrix
  simp only [hω.commutator_moment hn, Complex.star_def, conj_phase]
  refine finsum_eq_sum_of_support_subset _ fun R hR => ?_
  by_contra h
  exact hR (by simp only [hzero R h, mul_zero])

theorem IsInfraredState.continuous_momentMatrix (hω : IsInfraredState Δ a ω) {n : ℕ} (hn : Odd n)
    (α β : Bool) : Continuous fun k => momentMatrix ω Δ a n k α β := by
  obtain ⟨T, hT, -⟩ := hω.momentMatrix_eq hn α β
  simp_rw [hT]
  exact continuous_finsetSum _ fun R _ => (continuous_phase _).mul continuous_const

theorem IsInfraredState.integrable_momentMatrix (hω : IsInfraredState Δ a ω) {n : ℕ} (hn : Odd n)
    (α β : Bool) : Integrable (fun k => momentMatrix ω Δ a n k α β) bzMeasure := by
  obtain ⟨T, hT, -⟩ := hω.momentMatrix_eq hn α β
  simp_rw [hT]
  exact integrable_finsetSum _ fun R _ => (integrable_phase _).mul_const _

/-- The Fourier coefficients of the matrix of moments. -/
theorem IsInfraredState.integral_phase_momentMatrix (hω : IsInfraredState Δ a ω) {n : ℕ}
    (hn : Odd n) (α β : Bool) (R : Cell) :
    ∫ k, phase k R * momentMatrix ω Δ a n k α β ∂bzMeasure =
      ω (staggeredAt a ((0, 0), α) * (commutatorH Δ)^[n] (staggeredAt a (R, β))) := by
  obtain ⟨T, hT, hzero⟩ := hω.momentMatrix_eq hn α β
  have h1 : ∀ k, phase k R * momentMatrix ω Δ a n k α β = ∑ S ∈ T, phase k (R - S) *
      ω (staggeredAt a ((0, 0), α) * (commutatorH Δ)^[n] (staggeredAt a (S, β))) := by
    intro k
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [sub_eq_add_neg, phase_add, mul_assoc]
  simp_rw [h1]
  rw [integral_finsetSum _ fun S _ => (integrable_phase _).mul_const _]
  simp_rw [integral_mul_const, integral_phase, ite_mul, one_mul, zero_mul, sub_eq_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (hzero R h).symm

end Commutator

section Density

/-- The integral against a density is continuous in the function on the torus. -/
theorem continuous_integral_mul {X : Type*} [MeasurableSpace X] {m : Measure X} {f : X → ℂ}
    (hf : Integrable f m) {T : X → MomentumTorus} (hT : Measurable T) :
    Continuous fun g : C(MomentumTorus, ℂ) => ∫ x, g (T x) * f x ∂m := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  refine continuousAt_of_dominated (bound := fun x => (‖g‖ + 1) * ‖f x‖) ?_ ?_
    (hf.norm.const_mul _) ?_
  · exact .of_forall fun g' => (g'.continuous.measurable.comp hT).aestronglyMeasurable.mul hf.1
  · filter_upwards [Metric.ball_mem_nhds g one_pos] with g' hg'
    refine .of_forall fun x => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : ‖g' - g‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hg'
    calc ‖g' (T x)‖ ≤ ‖g'‖ := g'.norm_coe_le_norm _
      _ = ‖g + (g' - g)‖ := by rw [add_sub_cancel]
      _ ≤ ‖g‖ + ‖g' - g‖ := norm_add_le _ _
      _ ≤ ‖g‖ + 1 := by linarith
  · exact .of_forall fun x =>
      ((continuous_eval_const (F := C(MomentumTorus, ℂ)) (T x)).mul continuous_const).continuousAt

theorem integrable_mul_torus {X : Type*} [MeasurableSpace X] {m : Measure X} {f : X → ℂ}
    (hf : Integrable f m) {T : X → MomentumTorus} (hT : Measurable T) (g : C(MomentumTorus, ℂ)) :
    Integrable (fun x => g (T x) * f x) m :=
  hf.bdd_mul (c := ‖g‖) (g.continuous.measurable.comp hT).aestronglyMeasurable
    (.of_forall fun _ => g.norm_coe_le_norm _)

/-- Two densities with the same Fourier coefficients agree on all measurable sets of momenta. -/
theorem setIntegral_eq_of_fourier {X : Type*} [MeasurableSpace X] {m : Measure X} {f : X → ℂ}
    (hf : Integrable f m) {q : X → ℝ × ℝ} (hq : Measurable q) (hqb : ∀ᵐ x ∂m, q x ∈ brillouin)
    {f' : ℝ × ℝ → ℂ} (hf' : Integrable f' bzMeasure)
    (h : ∀ R : Cell, ∫ x, phase (q x) R * f x ∂m = ∫ k, phase k R * f' k ∂bzMeasure)
    {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) :
    ∫ x in q ⁻¹' N, f x ∂m = ∫ k in N, f' k ∂bzMeasure := by
  have hT₁ : Measurable fun x => toTorus (q x) := measurable_toTorus.comp hq
  -- the integrals agree for all continuous functions on the torus
  have hall : ∀ g : C(MomentumTorus, ℂ),
      ∫ x, g (toTorus (q x)) * f x ∂m = ∫ k, g (toTorus k) * f' k ∂bzMeasure := by
    intro g
    have hclosed : IsClosed {g : C(MomentumTorus, ℂ) |
        ∫ x, g (toTorus (q x)) * f x ∂m = ∫ k, g (toTorus k) * f' k ∂bzMeasure} :=
      isClosed_eq (continuous_integral_mul hf hT₁) (continuous_integral_mul hf' measurable_toTorus)
    have hsub : ((Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2)))) :
        Set C(MomentumTorus, ℂ)) ⊆ {g : C(MomentumTorus, ℂ) |
        ∫ x, g (toTorus (q x)) * f x ∂m = ∫ k, g (toTorus k) * f' k ∂bzMeasure} := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n, rfl⟩ := hx
        simp only [Set.mem_ofPred_eq, mFourier_toTorus]
        exact h _
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply, add_mul] at hx hy ⊢
        rw [integral_add (integrable_mul_torus hf hT₁ x) (integrable_mul_torus hf hT₁ y),
          integral_add (integrable_mul_torus hf' measurable_toTorus x)
            (integrable_mul_torus hf' measurable_toTorus y), hx, hy]
      | smul c x _ hx =>
        simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc] at hx ⊢
        rw [integral_const_mul, integral_const_mul, hx]
    have hmem : g ∈ (Submodule.span ℂ
        (Set.range (UnitAddTorus.mFourier (d := Fin 2)))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]
      trivial
    exact closure_minimal hsub hclosed hmem
  have hs : MeasurableSet (ofTorus ⁻¹' N) := measurable_ofTorus hN
  have h1 := setIntegral_eq_of_continuous hf hf' hT₁ measurable_toTorus (fun g =>
    hall ⟨fun x => ((g x : ℝ) : ℂ), by fun_prop⟩) hs
  have h2 : (fun x => toTorus (q x)) ⁻¹' (ofTorus ⁻¹' N) =ᵐ[m] q ⁻¹' N := by
    filter_upwards [hqb] with x hx
    refine propext ?_
    change ofTorus (toTorus (q x)) ∈ N ↔ q x ∈ N
    rw [ofTorus_toTorus hx]
  have h3 : toTorus ⁻¹' (ofTorus ⁻¹' N) =ᵐ[bzMeasure] N := by
    filter_upwards [ae_mem_brillouin] with k hk
    refine propext ?_
    change ofTorus (toTorus k) ∈ N ↔ k ∈ N
    rw [ofTorus_toTorus hk]
  rwa [setIntegral_congr_set h2, setIntegral_congr_set h3] at h1

theorem IsJointSpectralMeasure.ae_mem (hD : IsJointSpectralMeasure ω Δ a ν D) :
    ∀ᵐ p ∂ν, p.1 ∈ brillouin ∧ 0 ≤ p.2 := by
  have h1 := hD.support
  filter_upwards [compl_mem_ae_iff.mpr h1] with p hp
  rw [compl_compl] at hp
  exact hp

/-- **The odd frequency moments have the density `momentMatrix`.** -/
theorem IsInfraredState.setIntegral_moment (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) {n : ℕ} (hn : Odd n) (α β : Bool)
    {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) :
    ∫ p in Prod.fst ⁻¹' N, (p.2 : ℂ) ^ n * D p α β ∂ν =
      ∫ k in N, momentMatrix ω Δ a n k α β ∂bzMeasure :=
  setIntegral_eq_of_fourier (hω.integrable_moment hD n α β) measurable_fst
    (hD.ae_mem.mono fun _ hp => hp.1) (hω.integrable_momentMatrix hn α β)
    (fun R => by rw [hω.integral_phase_moment hD, hω.integral_phase_momentMatrix hn]) hN

end Density

end HoneycombXXZ
