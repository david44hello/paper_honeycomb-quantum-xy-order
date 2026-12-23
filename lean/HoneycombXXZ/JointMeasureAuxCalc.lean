-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.JointMeasureAuxMeas
public import HoneycombXXZ.Bloch

/-!
# Joint spectral measures of translations and a resolvent

Commuting unitary translations `U R` and the resolvents `T z` of a self-adjoint operator generate a
commutative C*-algebra. By the Gelfand transform and the representation theorem of Riesz, Markov
and Kakutani every vector has a measure on the character space. A character is a pair of a
momentum and an energy, except for the characters that vanish on the resolvents; these have measure
zero for every vector in the range of the resolvent.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder BoundedContinuousFunction CompactlySupported
open MeasureTheory Filter Topology WeakDual

noncomputable section

namespace HoneycombXXZ

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Gelfand

variable {A : Type*} [CommCStarAlgebra A]

/-- The element of a commutative C*-algebra with a given real Gelfand transform. -/
def ofRealTransform (g : C(characterSpace ℂ A, ℝ)) : A :=
  (gelfandStarTransform A).symm ⟨fun χ => (g χ : ℂ), by fun_prop⟩

theorem apply_ofRealTransform (g : C(characterSpace ℂ A, ℝ)) (χ : characterSpace ℂ A) :
    χ (ofRealTransform g) = (g χ : ℂ) := by
  have h := (gelfandStarTransform A).apply_symm_apply ⟨fun χ => (g χ : ℂ), by fun_prop⟩
  exact congrArg (fun f : C(characterSpace ℂ A, ℂ) => f χ) h

/-- Two elements of a commutative C*-algebra with the same values on all characters are equal. -/
theorem eq_of_forall_character {a b : A} (h : ∀ χ : characterSpace ℂ A, χ a = χ b) : a = b :=
  (gelfandStarTransform A).injective (ContinuousMap.ext h)

theorem star_ofRealTransform (g : C(characterSpace ℂ A, ℝ)) :
    star (ofRealTransform g) = ofRealTransform g :=
  eq_of_forall_character fun χ => by simp [map_star, apply_ofRealTransform]

/-- The quadratic form of a self-adjoint element is real. -/
theorem inner_star_eq (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) (x y : H) :
    ⟪x, π (star a) y⟫_ℂ = ⟪π a x, y⟫_ℂ := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem inner_ofRealTransform (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (g : C(characterSpace ℂ A, ℝ)) (x : H) :
    ⟪x, π (ofRealTransform g) x⟫_ℂ = ((⟪x, π (ofRealTransform g) x⟫_ℂ).re : ℂ) := by
  have h : (starRingEnd ℂ) ⟪x, π (ofRealTransform g) x⟫_ℂ = ⟪x, π (ofRealTransform g) x⟫_ℂ := by
    rw [inner_conj_symm, ← inner_star_eq, star_ofRealTransform]
  exact (Complex.conj_eq_iff_re.mp h).symm

variable [MeasurableSpace (characterSpace ℂ A)] [BorelSpace (characterSpace ℂ A)]

/-- **The spectral measure of a vector on the character space.** -/
theorem exists_gelfand_measure (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ψ : H) :
    ∃ μ : Measure (characterSpace ℂ A), IsFiniteMeasure μ ∧
      ∀ a : A, ⟪ψ, π a ψ⟫_ℂ = ∫ χ, (χ a : ℂ) ∂μ := by
  let val : C(characterSpace ℂ A, ℝ) → ℝ := fun g => (⟪ψ, π (ofRealTransform g) ψ⟫_ℂ).re
  have hadd : ∀ g g', val (g + g') = val g + val g' := by
    intro g g'
    have h : ofRealTransform (g + g') = ofRealTransform g + ofRealTransform g' :=
      eq_of_forall_character fun χ => by simp [map_add, apply_ofRealTransform]
    simp only [val, h, map_add, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re]
  have hsmul : ∀ (r : ℝ) g, val (r • g) = r * val g := by
    intro r g
    have h : ofRealTransform (r • g) = (r : ℂ) • ofRealTransform g :=
      eq_of_forall_character fun χ => by
        rw [apply_ofRealTransform, map_smul, apply_ofRealTransform]
        simp
    simp only [val, h, map_smul, _root_.smul_apply, inner_smul_right,
      Complex.re_ofReal_mul]
  have hnonneg : ∀ g : C(characterSpace ℂ A, ℝ), (∀ χ, 0 ≤ g χ) → 0 ≤ val g := by
    intro g hg
    let q : C(characterSpace ℂ A, ℝ) := ⟨fun χ => Real.sqrt (g χ), by fun_prop⟩
    have h : ofRealTransform g = star (ofRealTransform q) * ofRealTransform q :=
      eq_of_forall_character fun χ => by
        rw [star_ofRealTransform, map_mul, apply_ofRealTransform, apply_ofRealTransform,
          ← Complex.ofReal_mul]
        exact congrArg _ (Real.mul_self_sqrt (hg χ)).symm
    simp only [val, h, map_mul]
    rw [mul_apply_eq_comp, inner_star_eq]
    exact inner_self_nonneg (𝕜 := ℂ)
  -- the positive functional and its measure
  let Λ : C_c(characterSpace ℂ A, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun g => val g.toContinuousMap
      map_add' := fun g g' => hadd _ _
      map_smul' := fun r g => hsmul r _ }
    fun g hg => hnonneg _ fun χ => hg χ
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun a => ?_⟩
  have hint : ∀ g : C(characterSpace ℂ A, ℝ), ∫ χ, g χ ∂(RealRMK.rieszMeasure Λ) = val g :=
    fun g => RealRMK.integral_rieszMeasure Λ ⟨g, HasCompactSupport.of_compactSpace _⟩
  let re : C(characterSpace ℂ A, ℝ) := ⟨fun χ => (χ a).re, by
    exact Complex.continuous_re.comp (gelfandTransform ℂ A a).continuous⟩
  let im : C(characterSpace ℂ A, ℝ) := ⟨fun χ => (χ a).im, by
    exact Complex.continuous_im.comp (gelfandTransform ℂ A a).continuous⟩
  have ha : a = ofRealTransform re + Complex.I • ofRealTransform im :=
    eq_of_forall_character fun χ => by
      rw [map_add, map_smul, apply_ofRealTransform, apply_ofRealTransform, smul_eq_mul, mul_comm]
      exact (Complex.re_add_im (χ a)).symm
  have hii : ∀ g : C(characterSpace ℂ A, ℝ), Integrable (fun χ => (g χ : ℂ))
      (RealRMK.rieszMeasure Λ) := fun g =>
    (BoundedContinuousFunction.mkOfCompact
      (⟨fun χ => (g χ : ℂ), by fun_prop⟩ : C(characterSpace ℂ A, ℂ))).integrable _
  calc ⟪ψ, π a ψ⟫_ℂ = (val re : ℂ) + Complex.I * (val im : ℂ) := by
        conv_lhs => rw [ha]
        rw [map_add, map_smul, ContinuousLinearMap.add_apply, _root_.smul_apply,
          inner_add_right, inner_smul_right, inner_ofRealTransform, inner_ofRealTransform π im]
    _ = ∫ χ, ((re χ : ℂ) + Complex.I * (im χ : ℂ)) ∂(RealRMK.rieszMeasure Λ) := by
        rw [integral_add (hii re) ((hii im).const_mul _), integral_const_mul,
          integral_complex_ofReal, integral_complex_ofReal, hint, hint]
    _ = _ := by
        refine integral_congr_ae (.of_forall fun χ => ?_)
        change ((χ a).re : ℂ) + Complex.I * ((χ a).im : ℂ) = χ a
        rw [mul_comm]
        exact Complex.re_add_im (χ a)

end Gelfand

/-- A commuting, star-closed set of operators lies in a commutative C*-algebra. -/
theorem exists_commutative_algebra (S : Set (H →L[ℂ] H)) (hstar : ∀ x ∈ S, star x ∈ S)
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    ∃ (A : Type u) (_ : CommCStarAlgebra A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
      Function.Injective π ∧ ∀ x ∈ S, ∃ a, π a = x := by
  let C : StarSubalgebra ℂ (H →L[ℂ] H) :=
    StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H))
  have hC : (C : Set (H →L[ℂ] H)) = (S ∪ star S).centralizer.centralizer :=
    StarSubalgebra.coe_centralizer_centralizer ℂ S
  have hS : S ∪ star S = S := Set.union_eq_left.mpr fun x hx => by
    simpa using hstar _ hx
  rw [hS] at hC
  have : IsClosed (C : Set (H →L[ℂ] H)) := hC ▸ Set.isClosed_centralizer _
  have hmul : ∀ x y : C, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [← SetLike.mem_coe, hC] at hx hy
    exact Subtype.ext (Set.centralizer_centralizer_comm_of_comm
      (fun a ha b hb _ => hcomm a ha b hb) x hx y hy)
  let _ : CommCStarAlgebra C := { (inferInstance : CStarAlgebra C) with mul_comm := hmul }
  refine ⟨C, inferInstance, C.subtype, Subtype.val_injective, fun x hx => ⟨⟨x, ?_⟩, rfl⟩⟩
  rw [← SetLike.mem_coe, hC]
  exact Set.subset_centralizer_centralizer hx

/-- Commuting unitary translations `U R` and resolvents `T z`, `Im z ≠ 0`. -/
structure IsResolventFamily (U : Cell → H →L[ℂ] H) (T : ℂ → H →L[ℂ] H) : Prop where
  map_zero : U 0 = 1
  map_add : ∀ R S, U (R + S) = U R * U S
  star_translation : ∀ R, star (U R) = U (-R)
  star_resolvent : ∀ z : ℂ, z.im ≠ 0 → star (T z) = T ((starRingEnd ℂ) z)
  resolvent_sub : ∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 → T z - T w = (z - w) • (T z * T w)
  commute : ∀ (R : Cell) (z : ℂ), z.im ≠ 0 → U R * T z = T z * U R

section Characters

theorem phase_zero (k : ℝ × ℝ) : phase k 0 = 1 := by simp [phase]

theorem phase_add (k : ℝ × ℝ) (R S : Cell) : phase k (R + S) = phase k R * phase k S := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast [Prod.fst_add, Prod.snd_add]
  ring

/-- A character of `ℤ²` is determined by two values. -/
theorem character_ext {v w : Cell → ℂ} (hv0 : v 0 = 1) (hv : ∀ R S, v (R + S) = v R * v S)
    (hw0 : w 0 = 1) (hw : ∀ R S, w (R + S) = w R * w S) (h1 : v (-1, 0) = w (-1, 0))
    (h2 : v (0, -1) = w (0, -1)) (R : Cell) : v R = w R := by
  have key : ∀ e : Cell, v e = w e → ∀ n : ℤ, v (n • e) = w (n • e) := by
    intro e he n
    let hom : (x : Cell → ℂ) → x 0 = 1 → (∀ R S, x (R + S) = x R * x S) →
        (Multiplicative ℤ →* ℂ) := fun x h0 hx =>
      { toFun := fun m => x (m.toAdd • e)
        map_one' := by simp [h0]
        map_mul' := fun m m' => by rw [toAdd_mul, add_smul, hx] }
    have h : hom v hv0 hv = hom w hw0 hw := by
      refine MonoidHom.ext_mint ?_
      simp [hom, he]
    exact DFunLike.congr_fun h (Multiplicative.ofAdd n)
  have hR : R = (-R.1) • ((-1, 0) : Cell) + (-R.2) • ((0, -1) : Cell) := by
    ext <;> simp
  rw [hR, hv, hw, key _ h1, key _ h2]

/-- A number of modulus one is the phase of its argument. -/
theorem phase_arg {w₁ w₂ : ℂ} (h₁ : ‖w₁‖ = 1) (h₂ : ‖w₂‖ = 1) :
    phase (Complex.arg w₁, Complex.arg w₂) (-1, 0) = w₁ ∧
      phase (Complex.arg w₁, Complex.arg w₂) (0, -1) = w₂ := by
  have h3 := Complex.norm_mul_exp_arg_mul_I w₁
  have h4 := Complex.norm_mul_exp_arg_mul_I w₂
  rw [h₁, Complex.ofReal_one, one_mul] at h3
  rw [h₂, Complex.ofReal_one, one_mul] at h4
  constructor
  · conv_rhs => rw [← h3]
    simp [phase, mul_comm]
  · conv_rhs => rw [← h4]
    simp [phase, mul_comm]

/-- The energy of a character that does not vanish on the resolvent. -/
theorem resolvent_value {τ ρ z : ℂ} (hτ : τ ≠ 0)
    (h1 : τ - (starRingEnd ℂ) τ = (2 * Complex.I) * (τ * (starRingEnd ℂ) τ))
    (h2 : ρ - τ = (z - Complex.I) * (ρ * τ)) : ρ = (((τ⁻¹).re : ℂ) - z)⁻¹ := by
  have hτ' : (starRingEnd ℂ) τ ≠ 0 := by simpa using hτ
  have h3 : (starRingEnd ℂ) τ⁻¹ - τ⁻¹ = 2 * Complex.I := by
    rw [map_inv₀]
    field_simp
    linear_combination h1
  have h4 : (τ⁻¹).im = -1 := by
    have := congrArg Complex.im h3
    simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.re_ofNat, Complex.im_ofNat] at this
    linarith
  have h5 : τ⁻¹ = ((τ⁻¹).re : ℂ) - Complex.I := by
    apply Complex.ext <;> simp [h4]
  refine eq_inv_of_mul_eq_one_left ?_
  have h6 : ((τ⁻¹).re : ℂ) = τ⁻¹ + Complex.I := by rw [eq_sub_iff_add_eq] at h5; exact h5.symm
  rw [h6]
  field_simp
  linear_combination h2

end Characters

section Quadratic

/-- The quadratic form of a self-adjoint operator on the span of two vectors. -/
theorem inner_quadratic (B : H →L[ℂ] H) (hB : star B = B) (x y : H) (c : Bool → ℂ) :
    (⟪c false • x + c true • y, B (c false • x + c true • y)⟫_ℂ).re =
      polarForm (⟪x, B x⟫_ℂ).re (⟪y, B y⟫_ℂ).re (⟪x + y, B (x + y)⟫_ℂ).re
        (⟪x + Complex.I • y, B (x + Complex.I • y)⟫_ℂ).re c := by
  have h : ⟪y, B x⟫_ℂ = (starRingEnd ℂ) ⟪x, B y⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hB]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    h, polarForm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hxx : (⟪x, B x⟫_ℂ).im = 0 := by
    have h1 : (starRingEnd ℂ) ⟪x, B x⟫_ℂ = ⟪x, B x⟫_ℂ := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hB]
    exact Complex.conj_eq_iff_im.mp h1
  have hyy : (⟪y, B y⟫_ℂ).im = 0 := by
    have h1 : (starRingEnd ℂ) ⟪y, B y⟫_ℂ = ⟪y, B y⟫_ℂ := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hB]
    exact Complex.conj_eq_iff_im.mp h1
  simp [hxx, hyy]
  ring

end Quadratic

section Joint

variable {U : Cell → H →L[ℂ] H} {T : ℂ → H →L[ℂ] H}

/-- The characters that vanish on the resolvent have measure zero for a vector in its range. -/
theorem measure_character_eq_zero {A : Type*} [CommCStarAlgebra A]
    [MeasurableSpace (characterSpace ℂ A)] [BorelSpace (characterSpace ℂ A)]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (t : A) (η : H) {μ ν : Measure (characterSpace ℂ A)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ a : A, ⟪π t η, π a (π t η)⟫_ℂ = ∫ χ, (χ a : ℂ) ∂μ)
    (hν : ∀ a : A, ⟪η, π a η⟫_ℂ = ∫ χ, (χ a : ℂ) ∂ν) : μ {χ | χ t = 0} = 0 := by
  have hcont : Continuous fun χ : characterSpace ℂ A => χ t := (gelfandTransform ℂ A t).continuous
  have hpos : ∀ (n : ℕ) (χ : characterSpace ℂ A), 0 < 1 + (n : ℝ) * ‖χ t‖ ^ 2 := fun n χ => by
    positivity
  let f : ℕ → C(characterSpace ℂ A, ℝ) := fun n =>
    ⟨fun χ => (1 + (n : ℝ) * ‖χ t‖ ^ 2)⁻¹, by
      exact (continuous_const.add (continuous_const.mul (hcont.norm.pow 2))).inv₀
        fun χ => (hpos n χ).ne'⟩
  have hf : ∀ n χ, 0 ≤ f n χ := fun n χ => (inv_pos.mpr (hpos n χ)).le
  have hint : ∀ (n : ℕ) (m : Measure (characterSpace ℂ A)) [IsFiniteMeasure m],
      Integrable (f n) m := fun n m _ => (BoundedContinuousFunction.mkOfCompact (f n)).integrable _
  -- the integral of `f n` is at most `ν(1) / n`
  have h1 : ∀ n : ℕ, 0 < n → ∫ χ, f n χ ∂μ ≤ ν.real Set.univ / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h2 : ((∫ χ, f n χ ∂μ : ℝ) : ℂ) = ((∫ χ, ‖χ t‖ ^ 2 * f n χ ∂ν : ℝ) : ℂ) := by
      have h3 := hμ (ofRealTransform (f n))
      rw [← inner_star_eq, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
        ← map_mul, ← map_mul, hν] at h3
      simp only [apply_ofRealTransform] at h3
      rw [← integral_complex_ofReal, ← h3, ← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun χ => ?_)
      simp only [map_mul, map_star, apply_ofRealTransform]
      push_cast
      rw [← Complex.conj_mul', Complex.star_def]
      ring
    rw [Complex.ofReal_inj.mp h2]
    calc ∫ χ, ‖χ t‖ ^ 2 * f n χ ∂ν ≤ ∫ _, (1 / n : ℝ) ∂ν := by
          refine integral_mono_of_nonneg (.of_forall fun χ => mul_nonneg (sq_nonneg _) (hf n χ))
            (integrable_const _) (.of_forall fun χ => ?_)
          change ‖χ t‖ ^ 2 * (1 + (n : ℝ) * ‖χ t‖ ^ 2)⁻¹ ≤ 1 / n
          rw [← div_eq_mul_inv, div_le_div_iff₀ (hpos n χ) hn']
          linarith
      _ = ν.real Set.univ / n := by
          rw [integral_const, smul_eq_mul, mul_one_div]
  -- the integral of `f n` is at least the measure of the set
  have hmeas : MeasurableSet {χ : characterSpace ℂ A | χ t = 0} :=
    (isClosed_eq hcont continuous_const).measurableSet
  have h2 : ∀ n : ℕ, μ.real {χ | χ t = 0} ≤ ∫ χ, f n χ ∂μ := by
    intro n
    rw [← integral_indicator_one hmeas]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hmeas) (hint n μ) fun χ => ?_
    by_cases hχ : χ t = 0
    · rw [Set.indicator_of_mem (by exact hχ)]
      change (1 : ℝ) ≤ (1 + (n : ℝ) * ‖χ t‖ ^ 2)⁻¹
      simp [hχ]
    · rw [Set.indicator_of_notMem (by exact hχ)]
      exact hf n χ
  have h3 : μ.real {χ | χ t = 0} ≤ 0 :=
    ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (ν.real Set.univ))
      ((eventually_gt_atTop 0).mono fun n hn => (h2 n).trans (h1 n hn))
  have h4 : μ.real {χ | χ t = 0} = 0 := le_antisymm h3 measureReal_nonneg
  simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using h4

/-- The momentum and the energy as functions of the values of a character on the translations by
`(-1, 0)`, `(0, -1)` and on the resolvent at `i`. -/
def momentumEnergy (w : ℂ × ℂ × ℂ) : (ℝ × ℝ) × ℝ :=
  ((Complex.arg w.1, Complex.arg w.2.1), (w.2.2⁻¹).re)

theorem measurable_momentumEnergy : Measurable momentumEnergy := by
  unfold momentumEnergy
  fun_prop

theorem momentumEnergy_mem (w : ℂ × ℂ × ℂ) : momentumEnergy w ∈ brillouin ×ˢ Set.univ :=
  ⟨⟨Complex.arg_mem_Ioc _, Complex.arg_mem_Ioc _⟩, trivial⟩

/-- **The joint measures of momentum and energy.** -/
theorem IsResolventFamily.exists_joint_measures (h : IsResolventFamily U T) :
    ∃ M : H → Measure ((ℝ × ℝ) × ℝ), (∀ ψ, IsFiniteMeasure (M ψ)) ∧
      (∀ ψ, M ψ (brillouin ×ˢ Set.univ)ᶜ = 0) ∧
      (∀ (x y : H) (c : Bool → ℂ) (s : Set ((ℝ × ℝ) × ℝ)), MeasurableSet s →
        (M (c false • x + c true • y)).real s =
          polarForm ((M x).real s) ((M y).real s) ((M (x + y)).real s)
            ((M (x + Complex.I • y)).real s) c) ∧
      ∀ (η : H) (R : Cell) (z : ℂ), z.im ≠ 0 →
        ⟪T Complex.I η, U R (T z (T Complex.I η))⟫_ℂ =
          ∫ p, phase p.1 R * ((p.2 : ℂ) - z)⁻¹ ∂(M (T Complex.I η)) := by
  have hI : Complex.I.im ≠ 0 := by simp
  have hI' : ((starRingEnd ℂ) Complex.I).im ≠ 0 := by simp
  -- all operators in one commutative algebra
  have hTT : ∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 → T z * T w = T w * T z := by
    intro z w hz hw
    by_cases hzw : z = w
    · rw [hzw]
    · have h1 := h.resolvent_sub z w hz hw
      have h2 := h.resolvent_sub w z hw hz
      have h3 : (z - w) • (T z * T w) = (z - w) • (T w * T z) := by
        rw [← h1, ← neg_sub (T w), h2, ← neg_smul, neg_sub]
      exact smul_right_injective _ (sub_ne_zero.mpr hzw) h3
  obtain ⟨A, _, π, hπ, hS⟩ := exists_commutative_algebra
    (Set.range U ∪ T '' {z | z.im ≠ 0}) (by
      rintro x (⟨R, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact Or.inl ⟨-R, (h.star_translation R).symm⟩
      · exact Or.inr ⟨(starRingEnd ℂ) z, by simpa using hz, (h.star_resolvent z hz).symm⟩) (by
      rintro x (⟨R, rfl⟩ | ⟨z, hz, rfl⟩) y (⟨S, rfl⟩ | ⟨w, hw, rfl⟩)
      · rw [← h.map_add, ← h.map_add, add_comm]
      · exact h.commute R w hw
      · exact (h.commute S z hz).symm
      · exact hTT z w hz hw)
  have hu : ∀ R, ∃ a, π a = U R := fun R => hS _ (Or.inl ⟨R, rfl⟩)
  have ht : ∀ z : ℂ, ∃ a, z.im ≠ 0 → π a = T z := fun z => by
    by_cases hz : z.im ≠ 0
    · obtain ⟨a, ha⟩ := hS _ (Or.inr ⟨z, hz, rfl⟩)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose u hu using hu
  choose t ht using ht
  let _ : MeasurableSpace (characterSpace ℂ A) := borel _
  have : BorelSpace (characterSpace ℂ A) := ⟨rfl⟩
  choose μ hμfin hμ using exists_gelfand_measure (H := H) π
  have hcont : ∀ a : A, Continuous fun χ : characterSpace ℂ A => χ a := fun a =>
    (gelfandTransform ℂ A a).continuous
  let j : characterSpace ℂ A → ℂ × ℂ × ℂ := fun χ => (χ (u (-1, 0)), χ (u (0, -1)), χ (t Complex.I))
  have hj : Continuous j := (hcont _).prodMk ((hcont _).prodMk (hcont _))
  let M : H → Measure ((ℝ × ℝ) × ℝ) := fun ψ => ((μ ψ).map j).map momentumEnergy
  have hMfin : ∀ ψ, IsFiniteMeasure (M ψ) := fun ψ => inferInstance
  refine ⟨M, hMfin, fun ψ => ?_, fun x y c s hs => ?_, fun η R z hz => ?_⟩
  · -- momenta are in the Brillouin zone
    have hb : MeasurableSet (brillouin ×ˢ (Set.univ : Set ℝ))ᶜ :=
      ((measurableSet_Ioc.prod measurableSet_Ioc).prod MeasurableSet.univ).compl
    rw [Measure.map_apply measurable_momentumEnergy hb]
    convert measure_empty (μ := (μ ψ).map j)
    ext w
    simpa using momentumEnergy_mem w
  · -- the quadratic relation
    have hreal : ∀ ψ, (M ψ).real s = ((μ ψ).map j).real (momentumEnergy ⁻¹' s) := fun ψ => by
      rw [measureReal_def, Measure.map_apply measurable_momentumEnergy hs, measureReal_def]
    let v : Fin 5 → H := ![c false • x + c true • y, x, y, x + y, x + Complex.I • y]
    let ab : ℂ := (starRingEnd ℂ) (c false) * c true
    let r : Fin 5 → ℝ := ![-1, ‖c false‖ ^ 2 - ab.re - ab.im, ‖c true‖ ^ 2 - ab.re - ab.im,
      ab.re, ab.im]
    have hsum := sum_measureReal_eq_zero (fun i => (μ (v i)).map j) r (fun f => by
      have hf : ∀ ψ, ∫ w, f w ∂((μ ψ).map j) =
          (⟪ψ, π (ofRealTransform (f.toContinuousMap.comp ⟨j, hj⟩)) ψ⟫_ℂ).re := by
        intro ψ
        rw [hμ]
        simp only [apply_ofRealTransform]
        rw [integral_complex_ofReal, Complex.ofReal_re, integral_map hj.aemeasurable
          f.continuous.aestronglyMeasurable]
        rfl
      have hq := inner_quadratic (π (ofRealTransform (f.toContinuousMap.comp ⟨j, hj⟩)))
        (by rw [← map_star, star_ofRealTransform]) x y c
      simp only [hf, Fin.sum_univ_five, v, r, ab, Matrix.cons_val]
      rw [hq, polarForm]
      ring) (momentumEnergy ⁻¹' s)
    simp only [Fin.sum_univ_five, v, r, ab, Matrix.cons_val, ← hreal] at hsum
    rw [polarForm]
    linarith
  · -- the resolvent formula
    set ψ := T Complex.I η with hψ
    have hψ' : ψ = π (t Complex.I) η := by rw [ht _ hI]
    have hnull : ∀ᵐ χ ∂(μ ψ), χ (t Complex.I) ≠ 0 := by
      have h1 := measure_character_eq_zero π (t Complex.I) η (μ := μ ψ) (ν := μ η)
        (by rw [← hψ']; exact hμ ψ) (hμ η)
      rw [ae_iff]
      simpa using h1
    -- the values of a character on the translations
    have hchar : ∀ (χ : characterSpace ℂ A) (R : Cell), phase (momentumEnergy (j χ)).1 R = χ (u R) := by
      intro χ R
      have h0 : χ (u 0) = 1 := by
        rw [show u 0 = 1 from hπ (by rw [hu, h.map_zero, map_one]), map_one]
      have hadd : ∀ R S, χ (u (R + S)) = χ (u R) * χ (u S) := fun R S => by
        rw [show u (R + S) = u R * u S from hπ (by rw [hu, h.map_add, map_mul, hu, hu]), map_mul]
      have hnorm : ∀ R, ‖χ (u R)‖ = 1 := by
        intro R
        have h1 : star (χ (u R)) * χ (u R) = 1 := by
          rw [← map_star, show star (u R) = u (-R) from hπ (by
            rw [map_star, hu, hu, h.star_translation]), ← hadd, neg_add_cancel, h0]
        rw [Complex.star_def, Complex.conj_mul'] at h1
        have h2 : ‖χ (u R)‖ ^ 2 = 1 := by exact_mod_cast h1
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
      obtain ⟨h1, h2⟩ := phase_arg (hnorm (-1, 0)) (hnorm (0, -1))
      exact character_ext (w := fun R => χ (u R)) (phase_zero _) (phase_add _) h0 hadd h1 h2 R
    -- the values of a character on the resolvents
    have hres : ∀ χ : characterSpace ℂ A, χ (t Complex.I) ≠ 0 →
        (((momentumEnergy (j χ)).2 : ℂ) - z)⁻¹ = χ (t z) := by
      intro χ hχ
      have h1 : t Complex.I - star (t Complex.I) =
          (2 * Complex.I) • (t Complex.I * star (t Complex.I)) := hπ (by
        rw [map_sub, map_smul, map_mul, map_star, ht _ hI, h.star_resolvent _ hI,
          h.resolvent_sub _ _ hI hI']
        congr 1
        simp [two_mul])
      have h2 : t z - t Complex.I = (z - Complex.I) • (t z * t Complex.I) := hπ (by
        rw [map_sub, map_smul, map_mul, ht _ hI, ht _ hz, h.resolvent_sub _ _ hz hI])
      have h1' := congrArg χ h1
      have h2' := congrArg χ h2
      rw [map_sub, map_smul, map_mul, map_star, smul_eq_mul, Complex.star_def] at h1'
      rw [map_sub, map_smul, map_mul, smul_eq_mul] at h2'
      exact (resolvent_value hχ h1' h2').symm
    have hG : Measurable fun p : (ℝ × ℝ) × ℝ => phase p.1 R * ((p.2 : ℂ) - z)⁻¹ := by
      unfold phase
      fun_prop
    rw [integral_map measurable_momentumEnergy.aemeasurable hG.aestronglyMeasurable,
      integral_map (f := fun w => phase (momentumEnergy w).1 R *
        (((momentumEnergy w).2 : ℂ) - z)⁻¹) hj.aemeasurable
        (hG.comp measurable_momentumEnergy).aestronglyMeasurable]
    have h1 : U R (T z ψ) = π (u R * t z) ψ := by
      rw [map_mul, hu, ht _ hz, mul_apply_eq_comp]
    rw [h1, hμ]
    refine integral_congr_ae ?_
    filter_upwards [hnull] with χ hχ
    rw [hchar, hres χ hχ, map_mul]

end Joint

end HoneycombXXZ
