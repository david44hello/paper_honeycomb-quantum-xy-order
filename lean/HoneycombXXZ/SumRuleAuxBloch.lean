-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SumRuleAuxMoment

/-!
# The kernel of the Bloch Laplacian and the support of the joint spectral measure

* `|f(k)| < 3` for `k ≠ 0` in the Brillouin zone, so `K(k)` is invertible there.
* On a null set of momenta without `0` the density of the joint measure vanishes, and at `k = 0` it
  is a multiple of the matrix with all entries `1`.
* The band vectors are normalized eigenvectors of `K(k)`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder ENNReal NNReal
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

variable {Δ : ℝ} {a : Comp} {ω : State} {ν : Measure ((ℝ × ℝ) × ℝ)}
  {D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ}

section Bloch

theorem phase_eq_cos_sin (k : ℝ × ℝ) (R : Cell) : phase k R =
    ((Real.cos (k.1 * R.1 + k.2 * R.2) : ℝ) : ℂ) -
      ((Real.sin (k.1 * R.1 + k.2 * R.2) : ℝ) : ℂ) * Complex.I := by
  rw [phase, show -Complex.I * ((k.1 * R.1 + k.2 * R.2 : ℝ) : ℂ) =
    ((-(k.1 * R.1 + k.2 * R.2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem blochF_zero : blochF 0 = 3 := by
  simp [blochF, phase]
  norm_num

/-- `|f(k)|² = 3 + 2 cos k₁ + 2 cos k₂ + 2 cos (k₁ - k₂)`. -/
theorem norm_blochF_sq (k : ℝ × ℝ) : ‖blochF k‖ ^ 2 =
    3 + 2 * Real.cos k.1 + 2 * Real.cos k.2 + 2 * Real.cos (k.1 - k.2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, blochF, phase_eq_cos_sin, phase_eq_cos_sin]
  have h1 := Real.sin_sq_add_cos_sq k.1
  have h2 := Real.sin_sq_add_cos_sq k.2
  simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero, zero_add, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Real.cos_sub]
  linear_combination h1 + h2

theorem norm_blochF_lt {k : ℝ × ℝ} (hk : k ∈ brillouin) (h0 : k ≠ 0) : ‖blochF k‖ < 3 := by
  have hpi := Real.pi_pos
  have hlt : ∀ x : ℝ, x ∈ Set.Ioc (-Real.pi) Real.pi → x ≠ 0 → Real.cos x < 1 := by
    intro x hx hx0
    refine lt_of_le_of_ne (Real.cos_le_one x) fun h => hx0 ?_
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hx.1]) (by linarith [hx.2])).mp h
  have h1 : Real.cos k.1 + Real.cos k.2 < 2 := by
    by_cases h : k.1 = 0
    · have h2 : k.2 ≠ 0 := fun h2 => h0 (Prod.ext h h2)
      linarith [hlt _ hk.2 h2, Real.cos_le_one k.1]
    · linarith [hlt _ hk.1 h, Real.cos_le_one k.2]
  have h2 : ‖blochF k‖ ^ 2 < 3 ^ 2 := by
    rw [norm_blochF_sq]
    linarith [Real.cos_le_one (k.1 - k.2)]
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2

/-- The Bloch Laplacian is invertible where `|f(k)| ≠ 3`. -/
theorem eq_zero_of_mul_blochK {k : ℝ × ℝ} (hk : ‖blochF k‖ < 3) {M : Matrix Bool Bool ℂ}
    (h : ∀ c, M *ᵥ (blochK k *ᵥ c) = 0) : M = 0 := by
  have hne : (9 - blochF k * star (blochF k) : ℂ) ≠ 0 := by
    rw [Complex.star_def, Complex.mul_conj']
    intro h0
    have h1 : (9 - ‖blochF k‖ ^ 2 : ℝ) = 0 := by exact_mod_cast h0
    nlinarith [norm_nonneg (blochF k)]
  -- the vectors that `K` maps to multiples of the unit vectors
  let c₁ : Bool → ℂ := fun α => if α then star (blochF k) else 3
  let c₂ : Bool → ℂ := fun α => if α then 3 else blochF k
  have h1 : blochK k *ᵥ c₁ = (9 - blochF k * star (blochF k) : ℂ) • Pi.single false 1 := by
    obtain ⟨h2, h3⟩ := blochK_mulVec k c₁
    funext α
    cases α
    · rw [h2]; simp [c₁]; ring
    · rw [h3]; simp [c₁]; ring
  have h2 : blochK k *ᵥ c₂ = (9 - blochF k * star (blochF k) : ℂ) • Pi.single true 1 := by
    obtain ⟨h2, h3⟩ := blochK_mulVec k c₂
    funext α
    cases α
    · rw [h2]; simp [c₂]; ring
    · rw [h3]; simp [c₂]; ring
  have h3 := h c₁
  have h4 := h c₂
  rw [h1, Matrix.mulVec_smul, smul_eq_zero_iff_right hne] at h3
  rw [h2, Matrix.mulVec_smul, smul_eq_zero_iff_right hne] at h4
  ext α β
  cases β
  · simpa using congrFun h3 α
  · simpa using congrFun h4 α

/-- At `k = 0` the Bloch Laplacian vanishes exactly on the uniform vector. -/
theorem entries_of_mul_blochK_zero {M : Matrix Bool Bool ℂ} (hM : M.IsHermitian)
    (h : ∀ c, M *ᵥ (blochK 0 *ᵥ c) = 0) (α β : Bool) :
    M α β = ((M false false).re : ℂ) := by
  have h1 : blochK 0 *ᵥ (Pi.single false 1) = fun α => if α then (-3 : ℂ) else 3 := by
    obtain ⟨h2, h3⟩ := blochK_mulVec 0 (Pi.single false 1)
    funext α
    cases α
    · rw [h2]; simp
    · rw [h3, blochF_zero]; simp
  have h2 := h (Pi.single false 1)
  rw [h1] at h2
  have h3 := congrFun h2 false
  have h4 := congrFun h2 true
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Pi.zero_apply] at h3 h4
  have hd : ((M false false).re : ℂ) = M false false := hM.coe_re_apply_self false
  have h5 : M false true = M false false := by
    simp at h3
    linear_combination (-1 / 3 : ℂ) * h3
  have h6 : M true true = M true false := by
    simp at h4
    linear_combination (-1 / 3 : ℂ) * h4
  have h7 : M true false = M false false := by
    rw [← hM.apply true false, h5, ← hd, Complex.star_def, Complex.conj_ofReal]
  rw [hd]
  cases α <;> cases β
  · rfl
  · exact h5
  · exact h7
  · rw [h6, h7]

end Bloch

section Band

theorem bandSign_mul_self (s : Bool) : bandSign s * bandSign s = 1 := by
  cases s <;> simp [bandSign]

theorem bandY_lt_one {k : ℝ × ℝ} (hk : ‖blochF k‖ < 3) (s : Bool) : bandY s k < 1 := by
  have h := norm_nonneg (blochF k)
  cases s <;> simp only [bandY, bandSign] <;> norm_num <;> linarith

theorem bandVector_dotProduct (s : Bool) (k : ℝ × ℝ) :
    star (bandVector s k) ⬝ᵥ bandVector s k = 1 := by
  have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
    push_cast
    ring
  have hs : (bandSign s : ℂ) * (bandSign s : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, bandSign_mul_self, Complex.ofReal_one]
  have hu : ∀ z : ℂ, star z * z = 1 →
      star (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((bandSign s : ℂ) * z)) *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((bandSign s : ℂ) * z)) = 1 / 2 := by
    intro z hz
    rw [Complex.star_def, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [Complex.star_def] at hz
    linear_combination (((bandSign s : ℂ) * (bandSign s : ℂ)) * ((starRingEnd ℂ) z * z)) * h2 +
      (1 / 2 : ℂ) * ((starRingEnd ℂ) z * z) * hs + (1 / 2 : ℂ) * hz
  have h1 : star (bandVector s k true) * bandVector s k true = 1 / 2 := by
    simp only [bandVector, ite_true]
    refine hu _ ?_
    split_ifs with h
    · simp
    · have h3 : (‖blochF k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal,
        div_mul_div_comm, Complex.mul_conj', sq, div_self (mul_ne_zero h3 h3)]
  have h3 : star (bandVector s k false) * bandVector s k false = 1 / 2 := by
    simp only [bandVector, Bool.false_eq_true, ite_false, mul_one]
    rw [Complex.star_def, Complex.conj_ofReal, h2]
  simp only [dotProduct, Fintype.sum_bool, Pi.star_apply, h1, h3]
  norm_num

/-- The band vectors are eigenvectors of the Bloch Laplacian. -/
theorem blochK_bandVector (s : Bool) (k : ℝ × ℝ) :
    blochK k *ᵥ bandVector s k = ((3 * (1 - bandY s k) : ℝ) : ℂ) • bandVector s k := by
  obtain ⟨h1, h2⟩ := blochK_mulVec k (bandVector s k)
  have hs : (bandSign s : ℂ) * (bandSign s : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, bandSign_mul_self, Complex.ofReal_one]
  by_cases h : blochF k = 0
  · funext α
    cases α
    · rw [h1]; simp [h, bandY]
    · rw [h2]; simp [h, bandY]
  · have h3 : (‖blochF k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    have h4 : blochF k * star (blochF k) = (‖blochF k‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj']
    funext α
    cases α
    · rw [h1, Pi.smul_apply, smul_eq_mul]
      simp only [bandVector, bandY, ite_eq_right h, ite_true, Bool.false_eq_true, ite_false]
      push_cast
      field_simp
      linear_combination (-(bandSign s : ℂ)) * h4
    · rw [h2, Pi.smul_apply, smul_eq_mul]
      simp only [bandVector, bandY, ite_eq_right h, ite_true, Bool.false_eq_true, ite_false]
      push_cast
      field_simp
      linear_combination (star (blochF k) * (‖blochF k‖ : ℂ)) * hs

end Band

section Support

theorem aemeasurable_quadratic (hD : IsJointSpectralMeasure ω Δ a ν D) {v : ℝ × ℝ → Bool → ℂ}
    (hv : ∀ α, Continuous fun k => v k α) :
    AEMeasurable (fun p => (star (v p.1) ⬝ᵥ D p *ᵥ v p.1).re) ν := by
  have h : (fun p : (ℝ × ℝ) × ℝ => (star (v p.1) ⬝ᵥ D p *ᵥ v p.1).re) =
      fun p => (∑ α, ∑ β, star (v p.1 α) * (D p α β * v p.1 β)).re := by
    funext p
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  rw [h]
  refine Complex.measurable_re.comp_aemeasurable ?_
  refine Finset.aemeasurable_fun_sum _ fun α _ => Finset.aemeasurable_fun_sum _ fun β _ => ?_
  have h1 : ∀ α, Measurable fun p : (ℝ × ℝ) × ℝ => v p.1 α := fun α =>
    (hv α).measurable.comp measurable_fst
  exact (continuous_star.measurable.comp (h1 α)).aemeasurable.mul
    ((hD.integrable α β).1.aemeasurable.mul (h1 β).aemeasurable)

theorem continuous_blochF : Continuous blochF :=
  (continuous_const.add (continuous_phase _)).add (continuous_phase _)

theorem continuous_blochK_mulVec (c : Bool → ℂ) (α : Bool) :
    Continuous fun k => (blochK k *ᵥ c) α := by
  cases α
  · simp_rw [fun k => (blochK_mulVec k c).1]
    exact continuous_const.sub (continuous_blochF.mul continuous_const)
  · simp_rw [fun k => (blochK_mulVec k c).2]
    exact continuous_const.sub ((continuous_star.comp continuous_blochF).mul continuous_const)

/-- On a null set of momenta the density vanishes on the range of the Bloch Laplacian. -/
theorem IsInfraredState.density_mul_blochK (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ)
    (hD : IsJointSpectralMeasure ω Δ a ν D) {N : Set (ℝ × ℝ)} (hN : MeasurableSet N)
    (h0 : bzMeasure N = 0) : ∀ᵐ p ∂ν, p.1 ∈ N → ∀ c, D p *ᵥ (blochK p.1 *ᵥ c) = 0 := by
  have key : ∀ c, ∀ᵐ p ∂ν, p.1 ∈ N → D p *ᵥ (blochK p.1 *ᵥ c) = 0 := by
    intro c
    have h1 := hω.infrared_bound_aux hg hD c N hN
    rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure, ENNReal.ofReal_zero,
      nonpos_iff_eq_zero, mul_eq_zero, or_iff_right two_ne_zero] at h1
    have hm : AEMeasurable (fun p => ENNReal.ofReal (star (blochK p.1 *ᵥ c) ⬝ᵥ
        D p *ᵥ (blochK p.1 *ᵥ c)).re / ENNReal.ofReal p.2) ν :=
      (aemeasurable_quadratic hD (v := fun k => blochK k *ᵥ c)
        (continuous_blochK_mulVec c)).ennreal_ofReal.div (by fun_prop)
    rw [lintegral_eq_zero_iff' hm.restrict] at h1
    filter_upwards [(ae_restrict_iff' (hN.prod MeasurableSet.univ)).mp h1] with p hp hpN
    have h2 := hp ⟨hpN, trivial⟩
    simp only [Pi.zero_apply, ENNReal.div_eq_zero_iff, ENNReal.ofReal_ne_top, or_false,
      ENNReal.ofReal_eq_zero] at h2
    have h3 := (hD.posSemidef p).dotProduct_mulVec_nonneg (blochK p.1 *ᵥ c)
    refine (hD.posSemidef p).dotProduct_mulVec_zero_iff.mp ?_
    obtain ⟨h4, h5⟩ := Complex.nonneg_iff.mp h3
    exact Complex.ext (le_antisymm h2 h4) h5.symm
  filter_upwards [key (Pi.single false 1), key (Pi.single true 1)] with p h1 h2 hp c
  have h3 : c = c false • (Pi.single false 1 : Bool → ℂ) + c true • (Pi.single true 1 : Bool → ℂ) := by
    funext α
    cases α <;> simp
  rw [h3, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, h1 hp, h2 hp]
  simp

/-- **Absolute continuity**: away from `k = 0` the density vanishes on null sets of momenta. -/
theorem IsInfraredState.density_eq_zero (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ)
    (hD : IsJointSpectralMeasure ω Δ a ν D) {N : Set (ℝ × ℝ)} (hN : MeasurableSet N)
    (h0 : bzMeasure N = 0) : ∀ᵐ p ∂ν, p.1 ∈ N → p.1 ≠ 0 → D p = 0 := by
  filter_upwards [hω.density_mul_blochK hg hD hN h0, hD.ae_mem] with p h1 h2 hp hp0
  exact eq_zero_of_mul_blochK (norm_blochF_lt h2.1 hp0) (h1 hp)

theorem bzMeasure_singleton (k : ℝ × ℝ) : bzMeasure {k} = 0 := by
  rw [bzMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton _)]
  rw [measure_mono_null Set.inter_subset_left (measure_singleton k), mul_zero]

/-- **The atom**: at `k = 0` all entries of the density are equal. -/
theorem IsInfraredState.density_at_zero (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ)
    (hD : IsJointSpectralMeasure ω Δ a ν D) :
    ∀ᵐ p ∂ν, p.1 = 0 → ∀ α β, D p α β = ((D p false false).re : ℂ) := by
  filter_upwards [hω.density_mul_blochK hg hD (measurableSet_singleton 0)
    (bzMeasure_singleton 0)] with p h1 hp
  refine entries_of_mul_blochK_zero (hD.posSemidef p).1 ?_
  have h2 := h1 hp
  rwa [hp] at h2

end Support

end HoneycombXXZ
