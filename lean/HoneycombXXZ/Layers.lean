-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.LocalFacts

/-!
# Layers of disjoint gates as homomorphisms of the local observables
-/

@[expose] public section

open scoped Matrix ComplexOrder

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- The product of finitely many gates of a layer. The gates commute, so the order is irrelevant. -/
def layerProduct {ι : Type*} (supp : ι → Finset Site) (gate : ∀ i, Op (supp i)) (I : Finset ι) :
    LocalAlgebra :=
  (I.toList.map fun i => ofLocal (supp i) (gate i)).prod

private lemma embed_commute_of_disjoint {U V W : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {f : W → V} {g : U → V} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ w u, f w ≠ g u) (A : Op W) (B : Op U) :
    embed f A * embed g B = embed g B * embed f A := by
  refine op_induction (p := fun A => embed f A * embed g B = embed g B * embed f A) ?_ ?_ ?_ ?_ A
  · intro a w
    rw [embed_spin hf a w]
    exact spin_commute_embed hg a (fun u => (hfg w u).symm) B
  · intro c
    rw [Algebra.algebraMap_eq_smul_one, embed_smul, embed_one]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  · intro A₁ A₂ h₁ h₂
    rw [embed_add, add_mul, mul_add, h₁, h₂]
  · intro A₁ A₂ h₁ h₂
    rw [embed_mul hf, mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]

private lemma ofLocal_commute_of_disjoint {X Y : Finset Site} (hXY : Disjoint X Y)
    (A : Op X) (B : Op Y) :
    ofLocal X A * ofLocal Y B = ofLocal Y B * ofLocal X A := by
  have hX : X ≤ X ∪ Y := Finset.subset_union_left
  have hY : Y ≤ X ∪ Y := Finset.subset_union_right
  rw [← ofLocal_inclusion hX A, ← ofLocal_inclusion hY B, ← map_mul, ← map_mul]
  congr 1
  simp only [inclusion, embedHom_apply]
  refine embed_commute_of_disjoint (includeSites hX).injective (includeSites hY).injective ?_ A B
  intro x y hxy
  have hval : (x : Site) = (y : Site) := congrArg Subtype.val hxy
  have hxY : (x : Site) ∈ Y := by rw [hval]; exact y.2
  exact Finset.disjoint_left.mp hXY x.2 hxY

private lemma star_prod_mul_prod (l : List LocalAlgebra)
    (hl : ∀ x ∈ l, star x * x = 1) : star l.prod * l.prod = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, star_mul]
    have ha : star a * a = 1 := hl a (by simp)
    have ht : star t.prod * t.prod = 1 := ih (fun x hx => hl x (by simp [hx]))
    calc star t.prod * star a * (a * t.prod)
        = star t.prod * (star a * a) * t.prod := by simp only [mul_assoc]
      _ = star t.prod * 1 * t.prod := by rw [ha]
      _ = star t.prod * t.prod := by rw [mul_one]
      _ = 1 := ht

private lemma prod_mul_star_prod (l : List LocalAlgebra)
    (hl : ∀ x ∈ l, x * star x = 1) : l.prod * star l.prod = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, star_mul]
    have ha : a * star a = 1 := hl a (by simp)
    have ht : t.prod * star t.prod = 1 := ih (fun x hx => hl x (by simp [hx]))
    calc a * t.prod * (star t.prod * star a)
        = a * (t.prod * star t.prod) * star a := by simp only [mul_assoc]
      _ = a * 1 * star a := by rw [ht]
      _ = a * star a := by rw [mul_one]
      _ = 1 := ha

private lemma list_prod_perm_eq {l₁ l₂ : List LocalAlgebra} (hperm : l₁.Perm l₂) :
    (∀ a ∈ l₁, ∀ b ∈ l₁, a * b = b * a) → l₁.prod = l₂.prod := by
  induction hperm with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hcomm
    simp only [List.prod_cons]
    rw [ih (fun a ha b hb => hcomm a (by simp [ha]) b (by simp [hb]))]
  | swap x y l =>
    intro hcomm
    simp only [List.prod_cons, ← mul_assoc]
    rw [hcomm y (by simp) x (by simp)]
  | trans h₁ _ ih₁ ih₂ =>
    intro hcomm
    exact (ih₁ hcomm).trans (ih₂ fun a ha b hb =>
      hcomm a (h₁.mem_iff.mpr ha) b (h₁.mem_iff.mpr hb))

private lemma list_prod_commute (l : List LocalAlgebra) (B : LocalAlgebra)
    (hl : ∀ x ∈ l, x * B = B * x) : l.prod * B = B * l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons]
    rw [mul_assoc, ih (fun x hx => hl x (by simp [hx])), ← mul_assoc, hl a (by simp), mul_assoc]

/-- **Layers of gates.** Unitary gates with disjoint finite supports define a homomorphism of the
local observables: conjugation with the finitely many gates that meet the support. -/
theorem exists_layer {ι : Type*} (supp : ι → Finset Site)
    (hdisj : Pairwise fun i j => Disjoint (supp i) (supp j)) (gate : ∀ i, Op (supp i))
    (hgate : ∀ i, (gate i)ᴴ * gate i = 1) :
    ∃ T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra, ∀ (I : Finset ι) (X : Finset Site) (A : Op X),
      (∀ i, ¬ Disjoint (supp i) X → i ∈ I) →
      T (ofLocal X A) = star (layerProduct supp gate I) * ofLocal X A * layerProduct supp gate I := by
  classical
  let g : ι → LocalAlgebra := fun i => ofLocal (supp i) (gate i)
  have hgate_right : ∀ i, gate i * (gate i)ᴴ = 1 := by
    intro i
    have hdet : (gate i)ᴴ.det * (gate i).det = 1 := by
      rw [← Matrix.det_mul, hgate i, Matrix.det_one]
    have hinv : gate i * ((gate i)ᴴ.det • Matrix.adjugate (gate i)) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hdet, one_smul]
    calc gate i * (gate i)ᴴ
        = gate i * (gate i)ᴴ * (gate i * ((gate i)ᴴ.det • Matrix.adjugate (gate i))) := by
            rw [hinv, mul_one]
      _ = gate i * ((gate i)ᴴ * gate i) * ((gate i)ᴴ.det • Matrix.adjugate (gate i)) := by
            simp only [mul_assoc]
      _ = gate i * ((gate i)ᴴ.det • Matrix.adjugate (gate i)) := by
            rw [hgate i, mul_one]
      _ = 1 := hinv
  have hg_left : ∀ i, star (g i) * g i = 1 := by
    intro i
    change star (ofLocal (supp i) (gate i)) * ofLocal (supp i) (gate i) = 1
    rw [← map_star, ← map_mul]
    change ofLocal (supp i) ((gate i)ᴴ * gate i) = 1
    rw [hgate i, map_one]
  have hg_right : ∀ i, g i * star (g i) = 1 := by
    intro i
    change ofLocal (supp i) (gate i) * star (ofLocal (supp i) (gate i)) = 1
    rw [← map_star, ← map_mul]
    change ofLocal (supp i) (gate i * (gate i)ᴴ) = 1
    rw [hgate_right i, map_one]
  have hg_comm : ∀ i j, g i * g j = g j * g i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · exact ofLocal_commute_of_disjoint (hdisj hij) (gate i) (gate j)
  have hU_left : ∀ I : Finset ι,
      star (layerProduct supp gate I) * layerProduct supp gate I = 1 := by
    intro I
    exact star_prod_mul_prod (I.toList.map g) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact hg_left i)
  have hU_right : ∀ I : Finset ι,
      layerProduct supp gate I * star (layerProduct supp gate I) = 1 := by
    intro I
    exact prod_mul_star_prod (I.toList.map g) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact hg_right i)
  have hU_split : ∀ {I J : Finset ι}, I ⊆ J →
      layerProduct supp gate J = layerProduct supp gate (J \ I) * layerProduct supp gate I := by
    intro I J hIJ
    have hperm : J.toList.Perm ((J \ I).toList ++ I.toList) := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList J)]
      · intro i
        simp only [List.mem_append, Finset.mem_toList, Finset.mem_sdiff]
        constructor
        · intro hi
          by_cases hI : i ∈ I
          · exact Or.inr hI
          · exact Or.inl ⟨hi, hI⟩
        · rintro (⟨hi, _⟩ | hi)
          · exact hi
          · exact hIJ hi
      · exact List.pairwise_append.mpr ⟨Finset.nodup_toList (J \ I), Finset.nodup_toList I, by
          intro a ha b hb hab
          subst hab
          rw [Finset.mem_toList] at ha hb
          exact (Finset.mem_sdiff.mp ha).2 hb⟩
    have hperm_map : (J.toList.map g).Perm (((J \ I).toList ++ I.toList).map g) :=
      hperm.map g
    have hprod_eq : (J.toList.map g).prod = (((J \ I).toList ++ I.toList).map g).prod :=
      list_prod_perm_eq hperm_map (by
        intro a ha b hb
        rw [List.mem_map] at ha hb
        obtain ⟨i, -, rfl⟩ := ha
        obtain ⟨j, -, rfl⟩ := hb
        exact hg_comm i j)
    simpa [layerProduct, List.map_append, List.prod_append] using hprod_eq
  have hconj_mono : ∀ {I J : Finset ι}, I ⊆ J → ∀ (X : Finset Site) (A : Op X),
      (∀ i, ¬ Disjoint (supp i) X → i ∈ I) →
      star (layerProduct supp gate J) * ofLocal X A * layerProduct supp gate J =
        star (layerProduct supp gate I) * ofLocal X A * layerProduct supp gate I := by
    intro I J hIJ X A hI
    have hcomm_K : layerProduct supp gate (J \ I) * ofLocal X A =
        ofLocal X A * layerProduct supp gate (J \ I) := by
      refine list_prod_commute ((J \ I).toList.map g) (ofLocal X A) ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_toList, Finset.mem_sdiff] at hi
      have hdisj_iX : Disjoint (supp i) X := by
        by_contra hnd
        exact hi.2 (hI i hnd)
      exact ofLocal_commute_of_disjoint hdisj_iX (gate i) A
    rw [hU_split hIJ]
    calc star (layerProduct supp gate (J \ I) * layerProduct supp gate I) * ofLocal X A *
            (layerProduct supp gate (J \ I) * layerProduct supp gate I)
        = star (layerProduct supp gate I) *
            (star (layerProduct supp gate (J \ I)) *
              (ofLocal X A * layerProduct supp gate (J \ I))) *
            layerProduct supp gate I := by
              rw [star_mul]; simp only [mul_assoc]
      _ = star (layerProduct supp gate I) *
            (star (layerProduct supp gate (J \ I)) *
              (layerProduct supp gate (J \ I) * ofLocal X A)) *
            layerProduct supp gate I := by
              rw [← hcomm_K]
      _ = star (layerProduct supp gate I) *
            ((star (layerProduct supp gate (J \ I)) * layerProduct supp gate (J \ I)) *
              ofLocal X A) *
            layerProduct supp gate I := by
              simp only [mul_assoc]
      _ = star (layerProduct supp gate I) * ofLocal X A * layerProduct supp gate I := by
              rw [hU_left (J \ I), one_mul]
  have hfin : ∀ X : Finset Site, ({i : ι | ¬ Disjoint (supp i) X}).Finite := by
    intro X
    let S : Set ι := {i : ι | ¬ Disjoint (supp i) X}
    have hex : ∀ i : S, ∃ x ∈ X, x ∈ supp i.1 := by
      intro i
      by_contra h
      push_neg at h
      exact i.2 (Finset.disjoint_right.mpr h)
    let f : S → X := fun i => ⟨(hex i).choose, (hex i).choose_spec.1⟩
    have hf : Function.Injective f := by
      intro i j hij
      apply Subtype.ext
      by_contra hne
      have hx1 : (f i : Site) ∈ supp i.1 := (hex i).choose_spec.2
      have hx2 : (f j : Site) ∈ supp j.1 := (hex j).choose_spec.2
      have hval : (f i : Site) = (f j : Site) := congrArg Subtype.val hij
      rw [← hval] at hx2
      exact Finset.disjoint_left.mp (hdisj hne) hx1 hx2
    haveI : Finite S := Finite.of_injective f hf
    exact Set.toFinite S
  let suppIdx : Finset Site → Finset ι := fun X => (hfin X).toFinset
  have hsuppIdx : ∀ (X : Finset Site) (i : ι), ¬ Disjoint (supp i) X → i ∈ suppIdx X := by
    intro X i hi
    exact (hfin X).mem_toFinset.mpr hi
  let Tfun : LocalAlgebra → LocalAlgebra := fun A =>
    let I := suppIdx (exists_ofLocal A).choose
    star (layerProduct supp gate I) * A * layerProduct supp gate I
  have hTfun : ∀ (I : Finset ι) (X : Finset Site) (A : Op X),
      (∀ i, ¬ Disjoint (supp i) X → i ∈ I) →
      Tfun (ofLocal X A) =
        star (layerProduct supp gate I) * ofLocal X A * layerProduct supp gate I := by
    intro I X A hI
    set Y := (exists_ofLocal (ofLocal X A)).choose
    set N := (exists_ofLocal (ofLocal X A)).choose_spec.choose
    have hYN : ofLocal X A = ofLocal Y N := (exists_ofLocal (ofLocal X A)).choose_spec.choose_spec
    change star (layerProduct supp gate (suppIdx Y)) * ofLocal X A *
        layerProduct supp gate (suppIdx Y) =
      star (layerProduct supp gate I) * ofLocal X A * layerProduct supp gate I
    have hsub1 : suppIdx Y ⊆ I ∪ suppIdx Y := Finset.subset_union_right
    have hsub2 : I ⊆ I ∪ suppIdx Y := Finset.subset_union_left
    have h1 := hconj_mono hsub1 Y N (hsuppIdx Y)
    have h2 := hconj_mono hsub2 X A hI
    rw [hYN, ← h1, ← hYN, h2]
  have hT_empty : ∀ (M : Op (∅ : Finset Site)),
      Tfun (ofLocal ∅ M) = ofLocal ∅ M := by
    intro M
    have h := hTfun ∅ ∅ M (fun i hi => absurd (Finset.disjoint_empty_right (supp i)) hi)
    simpa [layerProduct] using h
  refine ⟨{
    toFun := Tfun
    map_one' := by
      rw [← map_one (ofLocal ∅)]
      exact hT_empty 1
    map_zero' := by
      rw [← map_zero (ofLocal ∅)]
      exact hT_empty 0
    map_add' := by
      intro A B
      obtain ⟨X, M, N, rfl, rfl⟩ := exists_ofLocal₂ A B
      rw [← map_add, hTfun (suppIdx X) X (M + N) (hsuppIdx X),
        hTfun (suppIdx X) X M (hsuppIdx X), hTfun (suppIdx X) X N (hsuppIdx X), map_add]
      rw [mul_add, add_mul]
    map_mul' := by
      intro A B
      obtain ⟨X, M, N, rfl, rfl⟩ := exists_ofLocal₂ A B
      rw [← map_mul, hTfun (suppIdx X) X (M * N) (hsuppIdx X),
        hTfun (suppIdx X) X M (hsuppIdx X), hTfun (suppIdx X) X N (hsuppIdx X), map_mul]
      set U := layerProduct supp gate (suppIdx X)
      have hU : U * star U = 1 := hU_right (suppIdx X)
      calc star U * (ofLocal X M * ofLocal X N) * U
          = star U * ofLocal X M * 1 * ofLocal X N * U := by simp only [mul_one, mul_assoc]
        _ = star U * ofLocal X M * (U * star U) * ofLocal X N * U := by rw [← hU]
        _ = (star U * ofLocal X M * U) * (star U * ofLocal X N * U) := by simp only [mul_assoc]
    commutes' := by
      intro c
      rw [Algebra.algebraMap_eq_smul_one, ← map_one (ofLocal ∅), ← map_smul]
      exact hT_empty (c • 1)
    map_star' := by
      intro A
      obtain ⟨X, M, rfl⟩ := exists_ofLocal A
      rw [← map_star, hTfun (suppIdx X) X (star M) (hsuppIdx X),
        hTfun (suppIdx X) X M (hsuppIdx X), map_star]
      set U := layerProduct supp gate (suppIdx X)
      simp only [star_mul, star_star, mul_assoc]
  }, hTfun⟩

private def invSqrtTwo : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

private lemma invSqrtTwo_conj : (starRingEnd ℂ) invSqrtTwo = invSqrtTwo := by
  rw [invSqrtTwo, Complex.conj_ofReal]

private lemma invSqrtTwo_sq : invSqrtTwo ^ 2 = 1 / 2 := by
  have h : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  calc invSqrtTwo ^ 2
      = ((((Real.sqrt 2)⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) := by
          simp only [invSqrtTwo]; norm_cast
    _ = ((1 / 2 : ℝ) : ℂ) := by rw [h]
    _ = 1 / 2 := by push_cast; rfl

private lemma mul2_apply (A B : Matrix Bool Bool ℂ) (s t : Bool) :
    (A * B) s t = A s false * B false t + A s true * B true t := by
  rw [Matrix.mul_apply, Fintype.sum_bool]
  ring

private lemma mul3_apply (A B C : Matrix Bool Bool ℂ) (s t : Bool) :
    (A * B * C) s t =
      (A s false * B false false + A s true * B true false) * C false t +
      (A s false * B false true + A s true * B true true) * C true t := by
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_bool, Fintype.sum_bool]
  ring

private def rotXY : Matrix Bool Bool ℂ :=
  fun s t => if s = t then (if s then Complex.I else 1) else 0

private lemma rotXY_unitary : rotXYᴴ * rotXY = 1 := by
  ext s t
  cases s <;> cases t <;>
    simp [rotXY, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_I, Complex.I_mul_I] <;>
    ring_nf <;> simp [Complex.I_sq, Complex.I_mul_I] <;> ring

private lemma rotXY_spin (a : Axis) :
    rotXYᴴ * spinMatrix a * rotXY =
      (if a = .X then (-1 : ℂ) else 1) • spinMatrix (Equiv.swap .X .Y a) := by
  cases a <;> ext s t <;>
    rw [mul3_apply, Matrix.smul_apply, smul_eq_mul] <;>
    cases s <;> cases t <;>
    simp [rotXY, spinMatrix, Matrix.conjTranspose_apply, Equiv.swap_apply_def,
      Complex.star_def, Complex.conj_I] <;>
    ring_nf <;>
    (try rw [Complex.I_sq]) <;>
    ring

private def rotXZ : Matrix Bool Bool ℂ :=
  fun s t => invSqrtTwo * if s && t then -1 else 1

private lemma rotXZ_unitary : rotXZᴴ * rotXZ = 1 := by
  ext s t
  rw [mul2_apply]
  cases s <;> cases t <;>
    simp [rotXZ, Matrix.conjTranspose_apply, Complex.star_def, invSqrtTwo_conj] <;>
    ring_nf <;>
    (try rw [invSqrtTwo_sq]) <;>
    ring

private lemma rotXZ_spin (a : Axis) :
    rotXZᴴ * spinMatrix a * rotXZ =
      (if a = .Y then (-1 : ℂ) else 1) • spinMatrix (Equiv.swap .X .Z a) := by
  cases a <;> ext s t <;>
    rw [mul3_apply, Matrix.smul_apply, smul_eq_mul] <;>
    cases s <;> cases t <;>
    simp [rotXZ, spinMatrix, Matrix.conjTranspose_apply, Equiv.swap_apply_def,
      Complex.star_def, invSqrtTwo_conj] <;>
    ring_nf <;>
    (try rw [invSqrtTwo_sq]) <;>
    ring

private lemma axisRotation_comp {π₁ π₂ : Equiv.Perm Axis}
    (h₁ : ∃ (V : Matrix Bool Bool ℂ) (ε : Axis → ℂ), Vᴴ * V = 1 ∧ (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ a, Vᴴ * spinMatrix a * V = ε a • spinMatrix (π₁ a))
    (h₂ : ∃ (V : Matrix Bool Bool ℂ) (ε : Axis → ℂ), Vᴴ * V = 1 ∧ (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ a, Vᴴ * spinMatrix a * V = ε a • spinMatrix (π₂ a)) :
    ∃ (V : Matrix Bool Bool ℂ) (ε : Axis → ℂ), Vᴴ * V = 1 ∧ (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ a, Vᴴ * spinMatrix a * V = ε a • spinMatrix ((π₁.trans π₂) a) := by
  obtain ⟨V₁, ε₁, hV₁, hε₁, hS₁⟩ := h₁
  obtain ⟨V₂, ε₂, hV₂, hε₂, hS₂⟩ := h₂
  refine ⟨V₁ * V₂, fun a => ε₁ a * ε₂ (π₁ a), ?_, ?_, ?_⟩
  · calc (V₁ * V₂)ᴴ * (V₁ * V₂)
        = V₂ᴴ * (V₁ᴴ * V₁) * V₂ := by rw [Matrix.conjTranspose_mul]; simp only [mul_assoc]
      _ = V₂ᴴ * 1 * V₂ := by rw [hV₁]
      _ = 1 := by rw [mul_one, hV₂]
  · intro a
    rcases hε₁ a with h1 | h1 <;> rcases hε₂ (π₁ a) with h2 | h2 <;> simp [h1, h2]
  · intro a
    calc (V₁ * V₂)ᴴ * spinMatrix a * (V₁ * V₂)
        = V₂ᴴ * (V₁ᴴ * spinMatrix a * V₁) * V₂ := by
            rw [Matrix.conjTranspose_mul]; simp only [mul_assoc]
      _ = V₂ᴴ * (ε₁ a • spinMatrix (π₁ a)) * V₂ := by rw [hS₁ a]
      _ = ε₁ a • (V₂ᴴ * spinMatrix (π₁ a) * V₂) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = ε₁ a • (ε₂ (π₁ a) • spinMatrix (π₂ (π₁ a))) := by rw [hS₂ (π₁ a)]
      _ = (ε₁ a * ε₂ (π₁ a)) • spinMatrix ((π₁.trans π₂) a) := by
            rw [smul_smul]; rfl

/-- Every permutation of the three spin axes is, up to signs, a rotation of the spin. -/
theorem exists_axisRotation (π : Equiv.Perm Axis) :
    ∃ (V : Matrix Bool Bool ℂ) (ε : Axis → ℂ), Vᴴ * V = 1 ∧ (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ a, Vᴴ * spinMatrix a * V = ε a • spinMatrix (π a) := by
  let sXY : Equiv.Perm Axis := Equiv.swap .X .Y
  let sXZ : Equiv.Perm Axis := Equiv.swap .X .Z
  have hId : ∃ (V : Matrix Bool Bool ℂ) (ε : Axis → ℂ), Vᴴ * V = 1 ∧
      (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ a, Vᴴ * spinMatrix a * V = ε a • spinMatrix ((Equiv.refl Axis) a) :=
    ⟨1, fun _ => 1, by simp, fun _ => Or.inl rfl, fun _ => by simp⟩
  have hXY : ∃ (V : Matrix Bool Bool ℂ) (ε : Axis → ℂ), Vᴴ * V = 1 ∧
      (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ a, Vᴴ * spinMatrix a * V = ε a • spinMatrix (sXY a) :=
    ⟨rotXY, fun a => if a = .X then -1 else 1, rotXY_unitary,
      fun a => by by_cases ha : a = .X <;> simp [ha], rotXY_spin⟩
  have hXZ : ∃ (V : Matrix Bool Bool ℂ) (ε : Axis → ℂ), Vᴴ * V = 1 ∧
      (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ a, Vᴴ * spinMatrix a * V = ε a • spinMatrix (sXZ a) :=
    ⟨rotXZ, fun a => if a = .Y then -1 else 1, rotXZ_unitary,
      fun a => by by_cases ha : a = .Y <;> simp [ha], rotXZ_spin⟩
  have hcases :
      π = Equiv.refl Axis ∨
      π = (sXY.trans sXZ).trans sXY ∨
      π = sXY ∨
      π = sXY.trans sXZ ∨
      π = sXZ.trans sXY ∨
      π = sXZ := by
    have hneXY : π .X ≠ π .Y := fun h => by cases π.injective h
    have hneXZ : π .X ≠ π .Z := fun h => by cases π.injective h
    have hneYZ : π .Y ≠ π .Z := fun h => by cases π.injective h
    have heq : ∀ σ : Equiv.Perm Axis, π .X = σ .X → π .Y = σ .Y → π .Z = σ .Z → π = σ := by
      intro σ hx hy hz; ext a; cases a <;> assumption
    match hx : π .X, hy : π .Y, hz : π .Z with
    | .X, .Y, .Z => exact Or.inl (heq _ hx hy hz)
    | .X, .Z, .Y => exact Or.inr (Or.inl (heq _
        (by simp [sXY, sXZ, Equiv.swap_apply_def, hx])
        (by simp [sXY, sXZ, Equiv.swap_apply_def, hy])
        (by simp [sXY, sXZ, Equiv.swap_apply_def, hz])))
    | .Y, .X, .Z => exact Or.inr (Or.inr (Or.inl (heq _
        (by simp [sXY, Equiv.swap_apply_def, hx])
        (by simp [sXY, Equiv.swap_apply_def, hy])
        (by simp [sXY, Equiv.swap_apply_def, hz]))))
    | .Y, .Z, .X => exact Or.inr (Or.inr (Or.inr (Or.inl (heq _
        (by simp [sXY, sXZ, Equiv.swap_apply_def, hx])
        (by simp [sXY, sXZ, Equiv.swap_apply_def, hy])
        (by simp [sXY, sXZ, Equiv.swap_apply_def, hz])))))
    | .Z, .X, .Y => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq _
        (by simp [sXY, sXZ, Equiv.swap_apply_def, hx])
        (by simp [sXY, sXZ, Equiv.swap_apply_def, hy])
        (by simp [sXY, sXZ, Equiv.swap_apply_def, hz]))))))
    | .Z, .Y, .X => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (heq _
        (by simp [sXZ, Equiv.swap_apply_def, hx])
        (by simp [sXZ, Equiv.swap_apply_def, hy])
        (by simp [sXZ, Equiv.swap_apply_def, hz]))))))
    | .X, .X, _ => exact absurd (hx.trans hy.symm) hneXY
    | .Y, .Y, _ => exact absurd (hx.trans hy.symm) hneXY
    | .Z, .Z, _ => exact absurd (hx.trans hy.symm) hneXY
    | .X, _, .X => exact absurd (hx.trans hz.symm) hneXZ
    | .Y, _, .Y => exact absurd (hx.trans hz.symm) hneXZ
    | .Z, _, .Z => exact absurd (hx.trans hz.symm) hneXZ
    | _, .X, .X => exact absurd (hy.trans hz.symm) hneYZ
    | _, .Y, .Y => exact absurd (hy.trans hz.symm) hneYZ
    | _, .Z, .Z => exact absurd (hy.trans hz.symm) hneYZ
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hId
  · exact axisRotation_comp (axisRotation_comp hXY hXZ) hXY
  · exact hXY
  · exact axisRotation_comp hXY hXZ
  · exact axisRotation_comp hXZ hXY
  · exact hXZ

private def singletonConfigEquiv (u : Site) : (({u} : Finset Site) → Bool) ≃ Bool where
  toFun s := s ⟨u, Finset.mem_singleton_self u⟩
  invFun b _ := b
  left_inv s := by
    ext x
    have hx : x = ⟨u, Finset.mem_singleton_self u⟩ :=
      Subtype.ext (Finset.mem_singleton.mp x.2)
    rw [hx]
  right_inv _ := rfl

private lemma submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M N : Matrix β β ℂ) :
    M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e (fun k => M (e s) (e k) * N (e k) (e t))
    (fun k => M (e s) k * N k (e t)) (fun _ => rfl)

private lemma submatrix_conjTranspose_equiv {α β : Type*} (e : α ≃ β) (M : Matrix β β ℂ) :
    (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := by
  ext s t
  rfl

private lemma submatrix_one_equiv {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix e e = 1 := by
  ext s t
  by_cases h : s = t
  · subst h
    simp [Matrix.submatrix_apply, Matrix.one_apply_eq]
  · have he : e s ≠ e t := fun h' => h (e.injective h')
    simp [Matrix.submatrix_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne he]

private lemma submatrix_smul_equiv {α β : Type*} (e : α ≃ β) (c : ℂ) (M : Matrix β β ℂ) :
    (c • M).submatrix e e = c • M.submatrix e e := by
  ext s t
  rfl

/-- **Rotations of the spins.** A rotation of the spins on each of the two sublattices that maps the
axes to each other up to signs acts on all local observables. -/
theorem exists_siteRotation (π : Equiv.Perm Axis) (ε : Bool → Axis → ℂ)
    (V : Bool → Matrix Bool Bool ℂ) (hV : ∀ s, (V s)ᴴ * V s = 1)
    (h : ∀ s a, (V s)ᴴ * spinMatrix a * V s = ε s a • spinMatrix (π a)) :
    ∃ T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra, ∀ a u, T (spinAt a u) = ε u.2 a • spinAt (π a) u := by
  let supp : Site → Finset Site := fun u => {u}
  have hdisj : Pairwise fun u v : Site => Disjoint (supp u) (supp v) :=
    fun _ _ huv => Finset.disjoint_singleton.mpr huv
  let gate : ∀ u : Site, Op (supp u) :=
    fun u => (V u.2).submatrix (singletonConfigEquiv u) (singletonConfigEquiv u)
  have hgate : ∀ u : Site, (gate u)ᴴ * gate u = 1 := by
    intro u
    dsimp only [gate]
    rw [submatrix_conjTranspose_equiv, submatrix_mul_equiv, hV u.2, submatrix_one_equiv]
  obtain ⟨T, hT⟩ := exists_layer supp hdisj gate hgate
  refine ⟨T, ?_⟩
  intro a u
  have hmem : ∀ v : Site, ¬ Disjoint (supp v) {u} → v ∈ ({u} : Finset Site) := by
    intro v hv
    rw [Finset.mem_singleton]
    by_contra hvu
    exact hv (Finset.disjoint_singleton.mpr hvu)
  have hlayer : layerProduct supp gate {u} = ofLocal (supp u) (gate u) := by
    simp [layerProduct]
  have hTu : T (spinAt a u) =
      ofLocal {u} ((gate u)ᴴ * spin a ⟨u, Finset.mem_singleton_self u⟩ * gate u) := by
    change T (ofLocal {u} (spin a ⟨u, Finset.mem_singleton_self u⟩)) = _
    rw [hT {u} {u} (spin a ⟨u, Finset.mem_singleton_self u⟩) hmem, hlayer]
    change star (ofLocal {u} (gate u)) * ofLocal {u} (spin a ⟨u, Finset.mem_singleton_self u⟩) *
        ofLocal {u} (gate u) = _
    rw [← map_star, ← map_mul, ← map_mul]
    rfl
  have hspin_eq : ∀ b : Axis,
      spin b ⟨u, Finset.mem_singleton_self u⟩ =
        (spinMatrix b).submatrix (singletonConfigEquiv u) (singletonConfigEquiv u) := by
    intro b
    ext s t
    refine embed_apply_of (fun _ : Unit => (⟨u, Finset.mem_singleton_self u⟩ : ({u} : Finset Site))) _ ?_
    intro v hv
    exfalso
    apply hv
    exact ⟨(), Subtype.ext (Finset.mem_singleton.mp v.2).symm⟩
  have hconj : (gate u)ᴴ * spin a ⟨u, Finset.mem_singleton_self u⟩ * gate u =
      ε u.2 a • spin (π a) ⟨u, Finset.mem_singleton_self u⟩ := by
    rw [hspin_eq a, hspin_eq (π a)]
    dsimp only [gate]
    rw [submatrix_conjTranspose_equiv, submatrix_mul_equiv, submatrix_mul_equiv, h u.2 a,
      submatrix_smul_equiv]
  rw [hTu, hconj, map_smul]
  rfl

end HoneycombXXZ
