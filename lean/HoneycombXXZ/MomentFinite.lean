-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Finitely many moments of a symmetric nonnegative operator

A symmetric nonnegative operator, compressed to the span of the first powers applied to a vector, is
a nonnegative Hermitian matrix. Its spectral decomposition gives a measure with finitely many atoms.
-/

@[expose] public section

open scoped InnerProductSpace
open MeasureTheory

noncomputable section

namespace HoneycombXXZ

/-- A finite collection of nonnegative atoms and weights gives a finite measure on the
half-line, with its mass and all of its moments given by the corresponding finite sums. -/
private lemma exists_finite_atomic_moment_measure
    {κ : Type*} (s : Finset κ) (a w : κ → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      μ Set.univ = ENNReal.ofReal (∑ i ∈ s, w i) ∧
      μ (Set.Iio 0) = 0 ∧
      ∀ n : ℕ, Integrable (fun E : ℝ => E ^ n) μ ∧
        (∫ E, E ^ n ∂μ : ℝ) = ∑ i ∈ s, w i * a i ^ n := by
  classical
  revert ha hw
  induction s using Finset.induction_on with
  | empty =>
      intro ha hw
      refine ⟨0, inferInstance, by simp, by simp, ?_⟩
      intro n
      constructor <;> simp
  | @insert i s hi ih =>
      intro ha hw
      have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
      have hwi : 0 ≤ w i := hw i (Finset.mem_insert_self i s)
      have has : ∀ j ∈ s, 0 ≤ a j := by
        intro j hj
        exact ha j (Finset.mem_insert_of_mem hj)
      have hws : ∀ j ∈ s, 0 ≤ w j := by
        intro j hj
        exact hw j (Finset.mem_insert_of_mem hj)
      obtain ⟨μ, hμfinite, hμmass, hμsupport, hμmom⟩ := ih has hws
      let ν : Measure ℝ := ENNReal.ofReal (w i) • Measure.dirac (a i)
      have hνfinite : IsFiniteMeasure ν := by
        constructor
        simp [ν, Measure.smul_apply]
      have hνmass : ν Set.univ = ENNReal.ofReal (w i) := by
        simp [ν, Measure.smul_apply]
      have hνsupport : ν (Set.Iio 0) = 0 := by
        have hnot : ¬ a i < 0 := not_lt_of_ge hai
        simp [ν, Measure.smul_apply, hnot]
      have hνint (n : ℕ) : Integrable (fun E : ℝ => E ^ n) ν := by
        have hatom :
            Integrable (fun E : ℝ => E ^ n) (Measure.dirac (a i)) :=
          integrable_dirac (by simp)
        exact hatom.smul_measure ENNReal.ofReal_ne_top
      have hνmom (n : ℕ) :
          (∫ E, E ^ n ∂ν : ℝ) = w i * a i ^ n := by
        change
          (∫ E, E ^ n ∂(ENNReal.ofReal (w i) • Measure.dirac (a i)) : ℝ) =
            w i * a i ^ n
        rw [integral_smul_measure, ENNReal.toReal_ofReal hwi]
        simp
      letI : IsFiniteMeasure μ := hμfinite
      letI : IsFiniteMeasure ν := hνfinite
      refine ⟨ν + μ, inferInstance, ?_, ?_, ?_⟩
      · have hsum : 0 ≤ ∑ j ∈ s, w j := Finset.sum_nonneg hws
        rw [Measure.add_apply, hνmass, hμmass, Finset.sum_insert hi,
          ENNReal.ofReal_add hwi hsum]
      · simp only [Measure.add_apply, hνsupport, hμsupport, add_zero]
      · intro n
        obtain ⟨hint, hmoment⟩ := hμmom n
        constructor
        · rw [integrable_add_measure]
          exact ⟨hνint n, hint⟩
        · rw [integral_add_measure (hνint n) hint, hνmom n, hmoment,
            Finset.sum_insert hi]

/-- The finite atomic construction is a probability measure when its weights sum to one. -/
private lemma exists_probability_finite_atomic_moment_measure
    {κ : Type*} (s : Finset κ) (a w : κ → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hunit : ∑ i ∈ s, w i = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      ∀ n : ℕ, Integrable (fun E : ℝ => E ^ n) μ ∧
        (∫ E, E ^ n ∂μ : ℝ) = ∑ i ∈ s, w i * a i ^ n := by
  obtain ⟨μ, hfinite, hmass, hsupport, hmom⟩ :=
    exists_finite_atomic_moment_measure s a w ha hw
  refine ⟨μ, ?_, hsupport, hmom⟩
  constructor
  simpa only [hunit, ENNReal.ofReal_one] using hmass

/-- For every `N` there is a probability measure on `[0, ∞)` with the moments
`⟨ι A, ι (Lⁿ A)⟩` for all `n ≤ N`. -/
theorem exists_finite_moment_measure {H 𝓥 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup 𝓥] [Module ℂ 𝓥] (ι : 𝓥 →ₗ[ℂ] H) (L : 𝓥 →ₗ[ℂ] 𝓥)
    (hsymm : ∀ A B, ⟪ι (L A), ι B⟫_ℂ = ⟪ι A, ι (L B)⟫_ℂ)
    (hnonneg : ∀ A, 0 ≤ (⟪ι A, ι (L A)⟫_ℂ).re) {A : 𝓥} (hA : ‖ι A‖ = 1) (N : ℕ) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      ∀ n ≤ N, Integrable (fun E : ℝ => E ^ n) μ ∧
        ((∫ E, E ^ n ∂μ : ℝ) : ℂ) = ⟪ι A, ι ((L ^ n) A)⟫_ℂ := by
  let S : Set H := Set.range fun j : Fin (N + 1) => ι ((L ^ (j : ℕ)) A)
  let K : Submodule ℂ H := Submodule.span ℂ S
  haveI : FiniteDimensional ℂ K :=
    FiniteDimensional.span_of_finite ℂ
      (Set.finite_range (fun j : Fin (N + 1) => ι ((L ^ (j : ℕ)) A)))
  have hmemK : ∀ j ≤ N, ι ((L ^ j) A) ∈ K := by
    intro j hj
    exact Submodule.subset_span (⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩ : ι ((L ^ j) A) ∈ S)
  have hK_le_range : K ≤ LinearMap.range ι := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_range.mpr ⟨(L ^ (j : ℕ)) A, rfl⟩
  have hlift : ∀ v : K, ∃ V : 𝓥, ι V = (v : H) := fun v =>
    LinearMap.mem_range.mp (hK_le_range v.property)
  let d : ℕ := Module.finrank ℂ K
  have hd : Module.finrank ℂ K = d := rfl
  let e : OrthonormalBasis (Fin d) ℂ K := stdOrthonormalBasis ℂ K
  let B : Fin d → 𝓥 := fun a => Classical.choose (hlift (e a))
  have hB : ∀ a : Fin d, ι (B a) = (e a : H) := fun a => Classical.choose_spec (hlift (e a))
  have hsum_repr : ∀ (f : OrthonormalBasis (Fin d) ℂ K) (v : K),
      ∑ i, ⟪f i, v⟫_ℂ • f i = v := by
    intro f v
    simpa [OrthonormalBasis.repr_apply_apply] using f.sum_repr v
  let T : K →ₗ[ℂ] K :=
    { toFun := fun v => ∑ a : Fin d, ⟪ι (L (B a)), (v : H)⟫_ℂ • e a
      map_add' := fun v w => by
        simp [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp [inner_smul_right, Finset.smul_sum, smul_smul] }
  have hT_inner : ∀ (v₁ v₂ : K) (V₁ V₂ : 𝓥), ι V₁ = (v₁ : H) → ι V₂ = (v₂ : H) →
      ⟪v₁, T v₂⟫_ℂ = ⟪ι V₁, ι (L V₂)⟫_ℂ := by
    intro v₁ v₂ V₁ V₂ hV₁ hV₂
    have hTv₂ : T v₂ = ∑ a : Fin d, ⟪(e a : H), ι (L V₂)⟫_ℂ • e a := by
      change ∑ a : Fin d, ⟪ι (L (B a)), (v₂ : H)⟫_ℂ • e a = _
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hV₂, hsymm, hB a]
    rw [hTv₂, inner_sum]
    have hv₁_coe : (v₁ : H) = ∑ a : Fin d, ⟪e a, v₁⟫_ℂ • (e a : H) := by
      have hv := (hsum_repr e v₁).symm
      simpa using congrArg (fun z : K => (z : H)) hv
    calc
      ∑ a : Fin d, ⟪v₁, ⟪(e a : H), ι (L V₂)⟫_ℂ • e a⟫_ℂ
          = ∑ a : Fin d, ⟪(e a : H), ι (L V₂)⟫_ℂ * ⟪v₁, e a⟫_ℂ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [inner_smul_right]
      _ = ∑ a : Fin d, (starRingEnd ℂ) ⟪e a, v₁⟫_ℂ * ⟪(e a : H), ι (L V₂)⟫_ℂ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [inner_conj_symm, mul_comm]
      _ = ∑ a : Fin d, ⟪⟪e a, v₁⟫_ℂ • (e a : H), ι (L V₂)⟫_ℂ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [inner_smul_left]
      _ = ⟪∑ a : Fin d, ⟪e a, v₁⟫_ℂ • (e a : H), ι (L V₂)⟫_ℂ := by
            rw [sum_inner]
      _ = ⟪(v₁ : H), ι (L V₂)⟫_ℂ := by
            rw [← hv₁_coe]
      _ = ⟪ι V₁, ι (L V₂)⟫_ℂ := by
            rw [hV₁]
  have hT_symm : T.IsSymmetric := by
    intro v₁ v₂
    obtain ⟨V₁, hV₁⟩ := hlift v₁
    obtain ⟨V₂, hV₂⟩ := hlift v₂
    rw [← inner_conj_symm, hT_inner v₂ v₁ V₂ V₁ hV₂ hV₁, inner_conj_symm, hsymm,
      hT_inner v₁ v₂ V₁ V₂ hV₁ hV₂]
  have hT_nonneg : ∀ v : K, 0 ≤ (⟪v, T v⟫_ℂ).re := by
    intro v
    obtain ⟨V, hV⟩ := hlift v
    rw [hT_inner v v V V hV hV]
    exact hnonneg V
  let u : ∀ j ≤ N, K := fun j hj => ⟨ι ((L ^ j) A), hmemK j hj⟩
  let u₀ : K := u 0 (Nat.zero_le N)
  have hT_pow_u : ∀ n (hn : n ≤ N), (T ^ n) u₀ = u n hn := by
    intro n
    induction n with
    | zero =>
      intro hn
      simp [u₀]
    | succ n ih =>
      intro hn
      have hn' : n ≤ N := Nat.le_of_succ_le hn
      rw [pow_succ', Module.End.mul_apply, ih hn']
      apply ext_inner_left ℂ
      intro w
      obtain ⟨W, hW⟩ := hlift w
      rw [hT_inner w (u n hn') W ((L ^ n) A) hW rfl]
      change ⟪ι W, ι (L ((L ^ n) A))⟫_ℂ = ⟪(w : H), ι ((L ^ (n + 1)) A)⟫_ℂ
      rw [← hW, pow_succ', Module.End.mul_apply]
  let b : OrthonormalBasis (Fin d) ℂ K := hT_symm.eigenvectorBasis hd
  let lam : Fin d → ℝ := hT_symm.eigenvalues hd
  have hTeig : ∀ i : Fin d, T (b i) = (lam i : ℂ) • b i := fun i => by
    simpa [b, lam] using hT_symm.apply_eigenvectorBasis hd i
  have hlam_nonneg : ∀ i : Fin d, 0 ≤ lam i := by
    intro i
    have h1 : 0 ≤ (⟪b i, T (b i)⟫_ℂ).re := hT_nonneg (b i)
    have h2 : (⟪b i, T (b i)⟫_ℂ).re = lam i * (⟪b i, b i⟫_ℂ).re := by
      rw [hTeig i, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h3 : ‖b i‖ ^ 2 = (⟪b i, b i⟫_ℂ).re :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (b i)
    rw [b.orthonormal.1 i] at h3
    rw [h2, ← h3] at h1
    simpa using h1
  have hTpow_b : ∀ (n : ℕ) (i : Fin d), (T ^ n) (b i) = ((lam i : ℂ) ^ n) • b i := by
    intro n i
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hTeig i, smul_smul, ← pow_succ]
  let w : Fin d → ℝ := fun i => Complex.normSq ⟪b i, u₀⟫_ℂ
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w i := fun i _ =>
    Complex.normSq_nonneg _
  have hlam_nonneg' : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ lam i := fun i _ =>
    hlam_nonneg i
  have hmoment : ∀ n ≤ N,
      ((∑ i : Fin d, w i * lam i ^ n : ℝ) : ℂ) = ⟪ι A, ι ((L ^ n) A)⟫_ℂ := by
    intro n hn
    have h1 : ⟪u₀, (T ^ n) u₀⟫_ℂ = ⟪ι A, ι ((L ^ n) A)⟫_ℂ := by
      rw [hT_pow_u n hn]
      change ⟪ι ((L ^ 0) A), ι ((L ^ n) A)⟫_ℂ = ⟪ι A, ι ((L ^ n) A)⟫_ℂ
      simp
    rw [← h1]
    have hTn_u₀ : (T ^ n) u₀ = ∑ i : Fin d, (⟪b i, u₀⟫_ℂ * (lam i : ℂ) ^ n) • b i := by
      calc
        (T ^ n) u₀
            = (T ^ n) (∑ i : Fin d, ⟪b i, u₀⟫_ℂ • b i) := by rw [hsum_repr b u₀]
        _ = ∑ i : Fin d, ⟪b i, u₀⟫_ℂ • (T ^ n) (b i) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul]
        _ = ∑ i : Fin d, (⟪b i, u₀⟫_ℂ * (lam i : ℂ) ^ n) • b i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hTpow_b n i, smul_smul]
    rw [hTn_u₀, inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right]
    have hwi : (w i : ℂ) = ⟪b i, u₀⟫_ℂ * ⟪u₀, b i⟫_ℂ := by
      dsimp only [w]
      rw [← Complex.mul_conj ⟪b i, u₀⟫_ℂ, inner_conj_symm]
    rw [hwi]
    ring
  have hunit : ∑ i ∈ (Finset.univ : Finset (Fin d)), w i = 1 := by
    have h0 := hmoment 0 (Nat.zero_le N)
    simp only [pow_zero, mul_one, Module.End.one_apply] at h0
    have hre : ∑ i : Fin d, w i = (⟪ι A, ι A⟫_ℂ).re := by
      simpa using congrArg Complex.re h0
    have hnorm : ‖ι A‖ ^ 2 = (⟪ι A, ι A⟫_ℂ).re :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ι A)
    rw [hre, ← hnorm, hA]
    norm_num
  obtain ⟨μ, hprob, hsupp, hmom⟩ :=
    exists_probability_finite_atomic_moment_measure
      (Finset.univ : Finset (Fin d)) lam w hlam_nonneg' hw_nonneg hunit
  refine ⟨μ, hprob, hsupp, fun n hn => ?_⟩
  obtain ⟨hint, hint_eq⟩ := hmom n
  refine ⟨hint, ?_⟩
  rw [hint_eq]
  exact hmoment n hn

end HoneycombXXZ
