-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.InfraredState
public import HoneycombXXZ.JointMeasureAuxCalc

/-!
# Resolvents, translations and complex conjugation on the GNS space

* A closed symmetric operator with dense ranges `T - z` has bounded resolvents.
* A symmetry of the local observables that commutes with the commutator with the Hamiltonian and
  preserves the state gives a (semi)linear isometry that commutes with the GNS Hamiltonian.
* The joint spectral measure of the staggered spins.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

section Resolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- `|Im z| ‖x‖ ≤ ‖(T - z) x‖` for a symmetric operator. -/
theorem norm_le_of_symmetric (T : H →ₗ.[ℂ] H)
    (hsymm : ∀ x y : T.domain, ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ) (z : ℂ) (x : T.domain) :
    |z.im| * ‖(x : H)‖ ≤ ‖T x - z • (x : H)‖ := by
  have h1 : (⟪(x : H), T x⟫_ℂ).im = 0 := by
    have h : (starRingEnd ℂ) ⟪(x : H), T x⟫_ℂ = ⟪(x : H), T x⟫_ℂ := by
      rw [inner_conj_symm, hsymm]
    exact Complex.conj_eq_iff_im.mp h
  have h2 : (⟪(x : H), T x - z • (x : H)⟫_ℂ).im = -(z.im * ‖(x : H)‖ ^ 2) := by
    have h : ⟪(x : H), (x : H)⟫_ℂ = ((‖(x : H)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [inner_sub_right, inner_smul_right, h, Complex.sub_im, h1, Complex.im_mul_ofReal, zero_sub]
  have h3 : |z.im| * ‖(x : H)‖ ^ 2 ≤ ‖(x : H)‖ * ‖T x - z • (x : H)‖ := by
    calc |z.im| * ‖(x : H)‖ ^ 2 = |(⟪(x : H), T x - z • (x : H)⟫_ℂ).im| := by
          rw [h2, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖(x : H)‖)]
      _ ≤ ‖⟪(x : H), T x - z • (x : H)⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ _ := norm_inner_le_norm _ _
  by_cases hx : ‖(x : H)‖ = 0
  · rw [hx, mul_zero]; exact norm_nonneg _
  · have hx' : 0 < ‖(x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith

/-- The bounded resolvent of a closed symmetric operator. -/
theorem exists_resolvent (T : H →ₗ.[ℂ] H)
    (hsymm : ∀ x y : T.domain, ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ) (hclosed : T.IsClosed)
    {z : ℂ} (hz : z.im ≠ 0) (hdense : Dense (Set.range fun x : T.domain => T x - z • (x : H))) :
    ∃ S : H →L[ℂ] H, ∀ x, ∃ φ : T.domain, (φ : H) = S x ∧ T φ - z • (φ : H) = x := by
  have hclosed' : IsClosed (T.graph : Set (H × H)) := hclosed
  have : CompleteSpace T.graph := hclosed'.completeSpace_coe
  -- the operator `T - z` on the graph
  let L : T.graph →L[ℂ] H :=
    (ContinuousLinearMap.snd ℂ H H - z • ContinuousLinearMap.fst ℂ H H).comp T.graph.subtypeL
  have hL : ∀ x : T.domain, L ⟨((x : H), T x), T.mem_graph x⟩ = T x - z • (x : H) := fun x => rfl
  have hsurj : ∀ g : T.graph, ∃ x : T.domain, g = ⟨((x : H), T x), T.mem_graph x⟩ := by
    rintro ⟨g, hg⟩
    obtain ⟨x, h1, h2⟩ := T.mem_graph_iff.mp hg
    exact ⟨x, Subtype.ext (Prod.ext h1.symm h2.symm)⟩
  have him : 0 < |z.im| := abs_pos.mpr hz
  have hbound : ∀ g : T.graph, ‖g‖ ≤ (⟨1 + (1 + ‖z‖) / |z.im|, by positivity⟩ : NNReal) * ‖L g‖ := by
    intro g
    obtain ⟨x, rfl⟩ := hsurj g
    rw [hL]
    have h1 := norm_le_of_symmetric T hsymm z x
    have h2 : ‖(x : H)‖ ≤ ‖T x - z • (x : H)‖ / |z.im| := by
      rw [le_div_iff₀ him, mul_comm]; exact h1
    have h3 : ‖T x‖ ≤ ‖T x - z • (x : H)‖ + ‖z‖ * ‖(x : H)‖ := by
      calc ‖T x‖ = ‖(T x - z • (x : H)) + z • (x : H)‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [norm_smul])
    set n := ‖T x - z • (x : H)‖
    have hn : 0 ≤ n := norm_nonneg _
    have h4 : (1 + (1 + ‖z‖) / |z.im|) * n = n + n / |z.im| + ‖z‖ * (n / |z.im|) := by
      field_simp
      ring
    have h5 : ‖z‖ * ‖(x : H)‖ ≤ ‖z‖ * (n / |z.im|) := mul_le_mul_of_nonneg_left h2 (norm_nonneg z)
    have h6 : 0 ≤ n / |z.im| := by positivity
    have h7 : 0 ≤ ‖z‖ * (n / |z.im|) := by positivity
    change max ‖(x : H)‖ ‖T x‖ ≤ (1 + (1 + ‖z‖) / |z.im|) * n
    rw [h4]
    exact max_le (by linarith) (by linarith)
  have hanti := L.antilipschitz_of_bound hbound
  have hrange : L.range = ⊤ := by
    have h1 : IsClosed (Set.range L) := hanti.isClosed_range L.uniformContinuous
    have h2 : Dense (Set.range L) := hdense.mono (by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, hL x⟩)
    rw [← SetLike.coe_set_eq]
    exact (h1.closure_eq.symm.trans h2.closure_eq)
  have hker : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hanti.injective
  let e := ContinuousLinearEquiv.ofBijective L hker hrange
  refine ⟨((ContinuousLinearMap.fst ℂ H H).comp T.graph.subtypeL).comp
    (e.symm : H →L[ℂ] T.graph), fun x => ?_⟩
  obtain ⟨φ, hφ⟩ := hsurj (e.symm x)
  refine ⟨φ, ?_, ?_⟩
  · change (φ : H) = ((e.symm x : T.graph) : H × H).1
    rw [hφ]
  · rw [← hL, ← hφ]
    exact e.apply_symm_apply x

end Resolvent

variable {Δ : ℝ} {a : Comp} {ω : State}

namespace IsInfraredState

/-- The GNS Hamiltonian is symmetric. -/
theorem symmetric (hω : IsInfraredState Δ a ω) (x y : (gnsHamiltonian ω Δ).domain) :
    ⟪gnsHamiltonian ω Δ x, (y : GNS ω)⟫_ℂ = ⟪(x : GNS ω), gnsHamiltonian ω Δ y⟫_ℂ := by
  have h := hω.isSelfAdjoint
  have h1 := LinearPMap.adjoint_isFormalAdjoint h.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp h] at h1
  exact h1 x y

theorem eq_of_resolvent (hω : IsInfraredState Δ a ω) {z : ℂ} (hz : z.im ≠ 0)
    {x y : (gnsHamiltonian ω Δ).domain} (hxy : gnsHamiltonian ω Δ x - z • (x : GNS ω) =
      gnsHamiltonian ω Δ y - z • (y : GNS ω)) : x = y :=
  resolvent_unique _ hω.symmetric hz hxy

/-- The resolvents of the GNS Hamiltonian. -/
theorem exists_gnsResolvent (hω : IsInfraredState Δ a ω) :
    ∃ S : ℂ → (GNS ω →L[ℂ] GNS ω), ∀ z : ℂ, z.im ≠ 0 → ∀ x, ∃ φ : (gnsHamiltonian ω Δ).domain,
      (φ : GNS ω) = S z x ∧ gnsHamiltonian ω Δ φ - z • (φ : GNS ω) = x := by
  have h : ∀ z : ℂ, ∃ S : GNS ω →L[ℂ] GNS ω, z.im ≠ 0 → ∀ x, ∃ φ : (gnsHamiltonian ω Δ).domain,
      (φ : GNS ω) = S x ∧ gnsHamiltonian ω Δ φ - z • (φ : GNS ω) = x := by
    intro z
    by_cases hz : z.im ≠ 0
    · obtain ⟨S, hS⟩ := exists_resolvent (gnsHamiltonian ω Δ) hω.symmetric hω.isSelfAdjoint.isClosed
        hz ((denseRange_gnsVector ω).mono (by
          rintro _ ⟨A, rfl⟩
          obtain ⟨μ, hμ, -⟩ := hω.exists_spectralMeasure A
          obtain ⟨φ, hφ, -⟩ := hμ.2 z hz
          exact ⟨φ, hφ⟩))
      exact ⟨S, fun _ => hS⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose S hS using h
  exact ⟨S, hS⟩

/-- A symmetry of the local observables that commutes with the commutator with the Hamiltonian and
preserves the norms gives an isometry of the GNS space that commutes with the GNS Hamiltonian. -/
theorem exists_isometry (hω : IsInfraredState Δ a ω) {σ : ℂ →+* ℂ} [RingHomIsometric σ]
    (S : LocalAlgebra →ₛₗ[σ] LocalAlgebra)
    (hcomm : ∀ A, S (commutatorH Δ A) = commutatorH Δ (S A))
    (hnorm : ∀ A, ‖gnsVector ω (S A)‖ = ‖gnsVector ω A‖) :
    ∃ V : GNS ω →ₛₗᵢ[σ] GNS ω, (∀ A, V (gnsVector ω A) = gnsVector ω (S A)) ∧
      ∀ φ : (gnsHamiltonian ω Δ).domain, ∃ φ' : (gnsHamiltonian ω Δ).domain,
        (φ' : GNS ω) = V φ ∧ gnsHamiltonian ω Δ φ' = V (gnsHamiltonian ω Δ φ) := by
  let V : GNS ω →ₛₗᵢ[σ] GNS ω := LinearMap.extendOfIsometry ((gnsVector ω).comp S)
    (e := gnsVector ω) (denseRange_gnsVector ω) hnorm
  have hV : ∀ A, V (gnsVector ω A) = gnsVector ω (S A) := fun A =>
    LinearMap.extendOfIsometry_eq _ (denseRange_gnsVector ω) hnorm A
  refine ⟨V, hV, fun φ => ?_⟩
  -- the pairs that are mapped into the graph form a closed subspace
  let Q : Submodule ℂ (GNS ω × GNS ω) :=
    { carrier := {p | (V p.1, V p.2) ∈ (gnsHamiltonian ω Δ).graph}
      add_mem' := fun {p q} hp hq => by
        simpa [map_add] using (gnsHamiltonian ω Δ).graph.add_mem hp hq
      zero_mem' := by
        change (V 0, V 0) ∈ (gnsHamiltonian ω Δ).graph
        rw [map_zero]
        exact (gnsHamiltonian ω Δ).graph.zero_mem
      smul_mem' := fun c p hp => by
        simpa [map_smulₛₗ] using (gnsHamiltonian ω Δ).graph.smul_mem (σ c) hp }
  have hclosed : IsClosed (Q : Set (GNS ω × GNS ω)) := by
    have h1 : IsClosed ((gnsHamiltonian ω Δ).graph : Set (GNS ω × GNS ω)) :=
      hω.isSelfAdjoint.isClosed
    exact h1.preimage ((V.continuous.comp continuous_fst).prodMk (V.continuous.comp continuous_snd))
  have hle : (gnsHamiltonian ω Δ).graph ≤ Q := by
    conv_lhs => rw [hω.graph_eq]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hclosed
    rintro _ ⟨A, rfl⟩
    change (V (gnsVector ω A), V (gnsVector ω (commutatorH Δ A))) ∈ (gnsHamiltonian ω Δ).graph
    rw [hV, hV, hcomm, hω.graph_eq]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨S A, rfl⟩)
  obtain ⟨φ', h1, h2⟩ := (gnsHamiltonian ω Δ).mem_graph_iff.mp
    (hle ((gnsHamiltonian ω Δ).mem_graph φ))
  exact ⟨φ', h1, h2⟩

/-- The translation of the GNS space. -/
theorem exists_translation (hω : IsInfraredState Δ a ω) (R : Cell) :
    ∃ V : GNS ω →ₗᵢ[ℂ] GNS ω, (∀ A, V (gnsVector ω A) = gnsVector ω (LocalAlgebra.translate R A)) ∧
      ∀ φ : (gnsHamiltonian ω Δ).domain, ∃ φ' : (gnsHamiltonian ω Δ).domain,
        (φ' : GNS ω) = V φ ∧ gnsHamiltonian ω Δ φ' = V (gnsHamiltonian ω Δ φ) := by
  refine hω.exists_isometry (LocalAlgebra.translate R).toAlgHom.toLinearMap
    (fun A => translate_commutatorH Δ R A) fun A => ?_
  have h : ‖gnsVector ω (LocalAlgebra.translate R A)‖ ^ 2 = ‖gnsVector ω A‖ ^ 2 := by
    rw [norm_gnsVector_sq, norm_gnsVector_sq, ← map_star, ← map_mul, hω.translate]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The complex conjugation of the GNS space. -/
theorem exists_conjugation (hω : IsInfraredState Δ a ω) :
    ∃ V : GNS ω →ₛₗᵢ[starRingEnd ℂ] GNS ω,
      (∀ A, V (gnsVector ω A) = gnsVector ω (LocalAlgebra.conjugate A)) ∧
      ∀ φ : (gnsHamiltonian ω Δ).domain, ∃ φ' : (gnsHamiltonian ω Δ).domain,
        (φ' : GNS ω) = V φ ∧ gnsHamiltonian ω Δ φ' = V (gnsHamiltonian ω Δ φ) := by
  let S : LocalAlgebra →ₛₗ[starRingEnd ℂ] LocalAlgebra :=
    { toFun := LocalAlgebra.conjugate
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => conjugate_smul c A }
  refine hω.exists_isometry S (fun A => conjugate_commutatorH Δ A) fun A => ?_
  have h : ‖gnsVector ω (LocalAlgebra.conjugate A)‖ ^ 2 = ‖gnsVector ω A‖ ^ 2 := by
    rw [norm_gnsVector_sq, norm_gnsVector_sq, ← conjugate_star, ← map_mul, hω.conjugate,
      Complex.conj_re]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- **Translations and resolvents of the GNS Hamiltonian** form a commuting family. -/
theorem exists_resolventFamily (hω : IsInfraredState Δ a ω) :
    ∃ (U : Cell → GNS ω →L[ℂ] GNS ω) (S : ℂ → GNS ω →L[ℂ] GNS ω), IsResolventFamily U S ∧
      (∀ R A, U R (gnsVector ω A) = gnsVector ω (LocalAlgebra.translate R A)) ∧
      ∀ z : ℂ, z.im ≠ 0 → ∀ x, ∃ φ : (gnsHamiltonian ω Δ).domain,
        (φ : GNS ω) = S z x ∧ gnsHamiltonian ω Δ φ - z • (φ : GNS ω) = x := by
  obtain ⟨S, hS⟩ := hω.exists_gnsResolvent
  choose V hV hVT using hω.exists_translation
  have hdense := denseRange_gnsVector ω
  -- equality of bounded operators on the dense set of vectors `A Ω`
  have hext : ∀ B C : GNS ω →L[ℂ] GNS ω, (∀ A, B (gnsVector ω A) = C (gnsVector ω A)) → B = C :=
    fun B C h => ContinuousLinearMap.ext fun x =>
      congrFun (hdense.equalizer B.continuous C.continuous (funext h)) x
  -- a solution of the resolvent equation is the value of the resolvent
  have huniq : ∀ (z : ℂ), z.im ≠ 0 → ∀ (φ : (gnsHamiltonian ω Δ).domain) x,
      gnsHamiltonian ω Δ φ - z • (φ : GNS ω) = x → (φ : GNS ω) = S z x := by
    intro z hz φ x hφ
    obtain ⟨φ', h1, h2⟩ := hS z hz x
    rw [← h1, hω.eq_of_resolvent hz (hφ.trans h2.symm)]
  refine ⟨fun R => (V R).toContinuousLinearMap, S, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hV, hS⟩
  · refine hext _ _ fun A => ?_
    change V 0 (gnsVector ω A) = gnsVector ω A
    rw [hV, translate_zero]
  · intro R R'
    refine hext _ _ fun A => ?_
    change V (R + R') (gnsVector ω A) = V R (V R' (gnsVector ω A))
    rw [hV, hV, hV, translate_translate, add_comm]
  · intro R
    refine hext _ _ fun A => ?_
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h : gnsVector ω A = V R (V (-R) (gnsVector ω A)) := by
      rw [hV, hV, translate_translate, neg_add_cancel, translate_zero]
    conv_lhs => rw [h]
    exact (V R).inner_map_map x _
  · intro z hz
    have hz' : ((starRingEnd ℂ) z).im ≠ 0 := by simpa using hz
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    obtain ⟨φ, h1, h2⟩ := hS _ hz' x
    obtain ⟨φ', h3, h4⟩ := hS z hz y
    rw [← h1, ← h3]
    conv_lhs => rw [← h4]
    conv_rhs => rw [← h2]
    rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, Complex.conj_conj,
      hω.symmetric]
  · intro z w hz hw
    ext x
    obtain ⟨φ, h1, h2⟩ := hS z hz x
    obtain ⟨φ', h3, h4⟩ := hS w hw x
    have h5 : gnsHamiltonian ω Δ (φ - φ') - z • ((φ - φ' : (gnsHamiltonian ω Δ).domain) : GNS ω) =
        (z - w) • S w x := by
      rw [LinearPMap.map_sub, Submodule.coe_sub, ← h3]
      have h6 : gnsHamiltonian ω Δ φ = x + z • (φ : GNS ω) := by rw [← h2]; abel
      have h7 : gnsHamiltonian ω Δ φ' = x + w • (φ' : GNS ω) := by rw [← h4]; abel
      rw [h6, h7]
      module
    have h8 := huniq z hz _ _ h5
    rw [Submodule.coe_sub, h1, h3, map_smul] at h8
    exact h8
  · intro R z hz
    ext x
    obtain ⟨φ, h1, h2⟩ := hS z hz x
    obtain ⟨φ', h3, h4⟩ := hVT R φ
    change V R (S z x) = S z (V R x)
    rw [← h1, ← h3]
    refine huniq z hz _ _ ?_
    rw [h4, h3, ← map_smul, ← map_sub, h2]

/-- A vector `A Ω` is in the range of the resolvent. -/
theorem exists_eq_resolvent (hω : IsInfraredState Δ a ω) {S : ℂ → GNS ω →L[ℂ] GNS ω}
    (hS : ∀ z : ℂ, z.im ≠ 0 → ∀ x, ∃ φ : (gnsHamiltonian ω Δ).domain,
      (φ : GNS ω) = S z x ∧ gnsHamiltonian ω Δ φ - z • (φ : GNS ω) = x) {z : ℂ} (hz : z.im ≠ 0)
    (A : LocalAlgebra) : ∃ η, S z η = gnsVector ω A := by
  have h : (gnsVector ω A, gnsVector ω (commutatorH Δ A)) ∈ (gnsHamiltonian ω Δ).graph := by
    rw [hω.graph_eq]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨A, rfl⟩)
  obtain ⟨φ, h1, -⟩ := (gnsHamiltonian ω Δ).mem_graph_iff.mp h
  obtain ⟨φ', h2, h3⟩ := hS z hz (gnsHamiltonian ω Δ φ - z • (φ : GNS ω))
  exact ⟨_, by rw [← h2, hω.eq_of_resolvent hz h3]; exact h1⟩

end IsInfraredState

theorem translate_staggeredAt (a : Comp) (R : Cell) (α : Bool) :
    LocalAlgebra.translate R (staggeredAt a ((0, 0), α)) = staggeredAt a (R, α) := by
  rw [staggeredAt, map_smul, translate_spinAt, staggeredAt, show ((0, 0) : Cell) + R = R from
    zero_add R]

theorem norm_phase (k : ℝ × ℝ) (R : Cell) : ‖phase k R‖ = 1 := by
  rw [phase, neg_mul, mul_comm, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem measurable_phase (R : Cell) : Measurable fun k : ℝ × ℝ => phase k R := by
  unfold phase
  fun_prop

theorem norm_resolvent_le (E : ℝ) {z : ℂ} (hz : z.im ≠ 0) : ‖((E : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.mpr hz) ?_
  have h := Complex.abs_im_le_norm ((E : ℂ) - z)
  simpa using h

theorem measurable_phase_resolvent (R : Cell) (z : ℂ) :
    Measurable fun p : (ℝ × ℝ) × ℝ => phase p.1 R * ((p.2 : ℂ) - z)⁻¹ := by
  unfold phase
  fun_prop

theorem integrable_phase_resolvent (μ : Measure ((ℝ × ℝ) × ℝ)) [IsFiniteMeasure μ] (R : Cell)
    {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun p : (ℝ × ℝ) × ℝ => phase p.1 R * ((p.2 : ℂ) - z)⁻¹) μ := by
  refine Integrable.of_bound (measurable_phase_resolvent R z).aestronglyMeasurable |z.im|⁻¹
    (.of_forall fun p => ?_)
  rw [norm_mul, norm_phase, one_mul]
  exact norm_resolvent_le _ hz

namespace IsInfraredState

/-- **Existence of the joint momentum-energy spectral measure.** -/
theorem exists_jointMeasure (hω : IsInfraredState Δ a ω) :
    ∃ ν D, IsJointSpectralMeasure ω Δ a ν D := by
  obtain ⟨U, S, hUS, hU, hS⟩ := hω.exists_resolventFamily
  obtain ⟨M, hfin, hbz, hquad, hform⟩ := hUS.exists_joint_measures
  have hI : Complex.I.im ≠ 0 := by simp
  -- the formula for all vectors `A Ω`
  have hform' : ∀ (A : LocalAlgebra) (R : Cell) (z : ℂ), z.im ≠ 0 →
      ⟪gnsVector ω A, U R (S z (gnsVector ω A))⟫_ℂ =
        ∫ p, phase p.1 R * ((p.2 : ℂ) - z)⁻¹ ∂(M (gnsVector ω A)) := by
    intro A R z hz
    obtain ⟨η, hη⟩ := hω.exists_eq_resolvent hS hI A
    rw [← hη]
    exact hform η R z hz
  -- the energies are not negative
  have hE : ∀ A : LocalAlgebra, M (gnsVector ω A) (Prod.snd ⁻¹' Set.Iio 0) = 0 := by
    intro A
    obtain ⟨μ, -, huniq, hsupp, -⟩ := hω.exists_spectralMeasure A
    have h1 : IsSpectralMeasure (gnsHamiltonian ω Δ) (gnsVector ω A)
        ((M (gnsVector ω A)).map Prod.snd) := by
      refine ⟨inferInstance, fun z hz => ?_⟩
      obtain ⟨φ, h2, h3⟩ := hS z hz (gnsVector ω A)
      refine ⟨φ, h3, ?_⟩
      have h4 := hform' A 0 z hz
      rw [hUS.map_zero, one_apply_eq_self, ← h2] at h4
      rw [h4, integral_map measurable_snd.aemeasurable (by fun_prop)]
      simp [phase_zero]
    rw [← Measure.map_apply measurable_snd measurableSet_Iio, huniq _ h1, hsupp]
  set A₀ : LocalAlgebra := staggeredAt a ((0, 0), false) with hA₀
  set B₀ : LocalAlgebra := staggeredAt a ((0, 0), true) with hB₀
  set x := gnsVector ω A₀ with hx
  set y := gnsVector ω B₀ with hy
  have hxy : x + y = gnsVector ω (A₀ + B₀) := (map_add _ _ _).symm
  have hxiy : x + Complex.I • y = gnsVector ω (A₀ + Complex.I • B₀) := by rw [map_add, map_smul]
  obtain ⟨D, hpsd, hint, hD⟩ := exists_matrix_density (M x) (M y) (M (x + y))
    (M (x + Complex.I • y)) fun s hs c => by
      rw [← hquad x y c s hs]
      exact measureReal_nonneg
  refine ⟨M x + M y, D, inferInstance, ?_, hint, hpsd, fun z hz R α β => ?_⟩
  · -- the support
    have hsub : (brillouin ×ˢ Set.Ici (0 : ℝ))ᶜ ⊆
        (brillouin ×ˢ (Set.univ : Set ℝ))ᶜ ∪ Prod.snd ⁻¹' Set.Iio 0 := by
      intro p hp
      by_cases h1 : p.1 ∈ brillouin
      · right
        by_contra h2
        exact hp ⟨h1, Set.mem_Ici.mpr (not_lt.mp h2)⟩
      · left
        exact fun h2 => h1 h2.1
    have h0 : ∀ A : LocalAlgebra, M (gnsVector ω A) (brillouin ×ˢ Set.Ici (0 : ℝ))ᶜ = 0 := fun A =>
      measure_mono_null hsub (measure_union_null (hbz _) (hE A))
    rw [Measure.add_apply, hx, hy, h0, h0, add_zero]
  · -- the resolvent formula, by polarization
    obtain ⟨φ, h1, h2⟩ := hS z hz (gnsVector ω (staggeredAt a (R, β)))
    refine ⟨φ, h2, ?_⟩
    have h3 : (φ : GNS ω) = U R (S z (gnsVector ω (staggeredAt a ((0, 0), β)))) := by
      rw [h1, ← translate_staggeredAt, ← hU]
      exact (congrArg (fun B => B (gnsVector ω (staggeredAt a ((0, 0), β))))
        (hUS.commute R z hz)).symm
    rw [h3]
    obtain ⟨d1, d2, d3, d4⟩ := hD (fun p => phase p.1 R * ((p.2 : ℂ) - z)⁻¹)
      (integrable_phase_resolvent _ R hz) (integrable_phase_resolvent _ R hz)
      (integrable_phase_resolvent _ R hz) (integrable_phase_resolvent _ R hz)
    have e1 := hform' A₀ R z hz
    have e2 := hform' B₀ R z hz
    have e3 := hform' (A₀ + B₀) R z hz
    have e4 := hform' (A₀ + Complex.I • B₀) R z hz
    rw [← hx] at e1
    rw [← hy] at e2
    rw [← hxy] at e3
    rw [← hxiy] at e4
    rw [← e1, ← e2, ← e3, ← e4] at d3 d4
    rw [← e1] at d1
    rw [← e2] at d2
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_I] at d3 d4
    cases α <;> cases β
    · exact d1.symm
    · rw [d3, ← hx, ← hy]
      linear_combination (1 / 2 : ℂ) * (⟪x, U R (S z y)⟫_ℂ - ⟪y, U R (S z x)⟫_ℂ
        - Complex.I * ⟪y, U R (S z y)⟫_ℂ) * Complex.I_sq
    · rw [d4, ← hx, ← hy]
      linear_combination (1 / 2 : ℂ) * (⟪y, U R (S z x)⟫_ℂ - ⟪x, U R (S z y)⟫_ℂ
        + Complex.I * ⟪y, U R (S z y)⟫_ℂ) * Complex.I_sq
    · exact d2.symm

end IsInfraredState

end HoneycombXXZ
