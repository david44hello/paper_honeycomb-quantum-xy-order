-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SymmetricState
public import HoneycombXXZ.ClusterData
public import HoneycombXXZ.ClusterSpinAux

/-!
# Finite operators on the lattice and the symmetries of a symmetric state

* `siteHom f`: the operators of a finite system as local observables, with the sites placed by `f`.
* `relabel_siteHom`: a map of the lattice moves the placement.
* `siteHom_op_congr`: the local observable of a term depends only on the images of its sites.
* `IsSymmetricState.act`: a symmetric state is invariant under every `LatticeSymmetry`.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

section SiteHom

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The set of the images of the sites. -/
def siteRange (f : V ↪ Site) : Finset Site := Finset.univ.map f

/-- The placement as a map to the set of the images. -/
def toSiteRange (f : V ↪ Site) : V ↪ siteRange f where
  toFun v := ⟨f v, Finset.mem_map_of_mem f (Finset.mem_univ v)⟩
  inj' _ _ h := f.injective (congrArg Subtype.val h)

/-- The operators of a finite system as local observables, with the sites placed by `f`. -/
def siteHom (f : V ↪ Site) : Op V →⋆ₐ[ℂ] LocalAlgebra :=
  (ofLocal (siteRange f)).comp (embedHom (toSiteRange f))

theorem siteHom_eq_ofLocal (f : V ↪ Site) (A : Op V) :
    siteHom f A = ofLocal (siteRange f) (embed (toSiteRange f) A) := rfl

theorem siteHom_spin (f : V ↪ Site) (a : Axis) (v : V) :
    siteHom f (spin a v) = spinAt a (f v) := by
  rw [siteHom_eq_ofLocal, embed_spin (toSiteRange f).injective]
  exact ofLocal_spin _ a (toSiteRange f v)

/-- A homomorphism with the same values on the spin operators is the placement. -/
theorem siteHom_unique (T : Op V →⋆ₐ[ℂ] LocalAlgebra) (f : V ↪ Site)
    (h : ∀ a v, T (spin a v) = spinAt a (f v)) (A : Op V) : T A = siteHom f A := by
  induction A using op_induction with
  | hspin a v => rw [h, siteHom_spin]
  | hone c => rw [AlgHomClass.commutes, AlgHomClass.commutes]
  | hadd A B hA hB => rw [map_add, map_add, hA, hB]
  | hmul A B hA hB => rw [map_mul, map_mul, hA, hB]

/-- An injective map of the lattice moves the placement. -/
theorem relabel_siteHom {g : Site → Site} (hg : Function.Injective g) (f : V ↪ Site) (A : Op V) :
    HoneycombXXZ.relabel g (siteHom f A) = siteHom (f.trans ⟨g, hg⟩) A :=
  siteHom_unique ((HoneycombXXZ.relabel g).comp (siteHom f)) _ (fun a v => by
    change HoneycombXXZ.relabel g (siteHom f (spin a v)) = _
    rw [siteHom_spin, HoneycombXXZ.relabel_spinAt hg]; rfl) A

/-- The placement of an embedded operator. -/
theorem siteHom_embed (π : V ↪ W) (f : W ↪ Site) (A : Op V) :
    siteHom f (embed π A) = siteHom (π.trans f) A :=
  siteHom_unique ((siteHom f).comp (embedHom π)) _ (fun a v => by
    change siteHom f (embed π (spin a v)) = _
    rw [embed_spin π.injective, siteHom_spin]; rfl) A

/-- The placement through a larger finite set. -/
theorem ofLocal_embed (X : Finset Site) (F : V ↪ X) (f : V ↪ Site) (hF : ∀ v, (F v : Site) = f v)
    (A : Op V) : ofLocal X (embed F A) = siteHom f A :=
  siteHom_unique ((ofLocal X).comp (embedHom F)) _ (fun a v => by
    change ofLocal X (embed F (spin a v)) = _
    rw [embed_spin F.injective, ofLocal_spin, hF]) A

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem LocalTerm.map_injective {f : V → W} (hf : Function.Injective f) :
    Function.Injective (LocalTerm.map f) := by
  intro t t' h
  have hl : Function.Injective (List.map f) := List.map_injective_iff.mpr hf
  cases t <;> cases t' <;> simp only [LocalTerm.map, reduceCtorEq, LocalTerm.signs.injEq,
    LocalTerm.swap.injEq, LocalTerm.pair.injEq] at h ⊢
  · exact hl h
  · exact ⟨hf h.1, hf h.2.1, hl h.2.2⟩
  · exact ⟨hf h.1, hf h.2.1, hf h.2.2.1, hf h.2.2.2⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem LocalTerm.map_map {U : Type*} (f : V → W) (g : W → U) (t : LocalTerm V) :
    (t.map f).map g = t.map (g ∘ f) := by
  cases t <;> simp [LocalTerm.map]

/-- The local observable of a term depends only on the images of its sites. -/
theorem siteHom_op_congr (f f' : V ↪ Site) {t t' : LocalTerm V} (h : t.map f = t'.map f') :
    siteHom f t.op = siteHom f' t'.op := by
  set X : Finset Site := siteRange f ∪ siteRange f' with hX
  let F : V ↪ X :=
    ⟨fun v => ⟨f v, Finset.mem_union_left _ (Finset.mem_map_of_mem f (Finset.mem_univ v))⟩,
      fun _ _ hv => f.injective (congrArg Subtype.val hv)⟩
  let F' : V ↪ X :=
    ⟨fun v => ⟨f' v, Finset.mem_union_right _ (Finset.mem_map_of_mem f' (Finset.mem_univ v))⟩,
      fun _ _ hv => f'.injective (congrArg Subtype.val hv)⟩
  have hF : t.map F = t'.map F' := by
    refine LocalTerm.map_injective (f := (Subtype.val : X → Site)) Subtype.val_injective ?_
    rw [LocalTerm.map_map, LocalTerm.map_map]
    exact h
  rw [← ofLocal_embed X F f (fun _ => rfl), ← ofLocal_embed X F' f' (fun _ => rfl),
    LocalTerm.embed_op F.injective, LocalTerm.embed_op F'.injective, hF]

end SiteHom

/-! ## Invariance under all symmetries of the lattice -/

/-- An injective map of the lattice that keeps all expectation values. -/
def Keeps (ω : State) (g : Site → Site) : Prop :=
  Function.Injective g ∧ ∀ A, ω (HoneycombXXZ.relabel g A) = ω A

theorem Keeps.comp {ω : State} {g g' : Site → Site} (hg : Keeps ω g) (hg' : Keeps ω g') :
    Keeps ω (g ∘ g') := by
  refine ⟨hg.1.comp hg'.1, fun A => ?_⟩
  have hhom : HoneycombXXZ.relabel (g ∘ g')
      = (HoneycombXXZ.relabel g).comp (HoneycombXXZ.relabel g') := by
    apply starAlgHom_ext
    intro ax u
    change HoneycombXXZ.relabel (g ∘ g') (spinAt ax u) =
      HoneycombXXZ.relabel g (HoneycombXXZ.relabel g' (spinAt ax u))
    rw [HoneycombXXZ.relabel_spinAt (hg.1.comp hg'.1), HoneycombXXZ.relabel_spinAt hg'.1,
      HoneycombXXZ.relabel_spinAt hg.1]
    rfl
  rw [hhom]
  exact (hg.2 _).trans (hg'.2 A)

theorem keeps_id (ω : State) : Keeps ω id := by
  refine ⟨Function.injective_id, fun A => ?_⟩
  have hhom : HoneycombXXZ.relabel id = StarAlgHom.id ℂ LocalAlgebra := by
    apply starAlgHom_ext
    intro ax u
    exact HoneycombXXZ.relabel_spinAt Function.injective_id ax u
  rw [hhom]
  rfl

namespace IsSymmetricState

variable {Δ : ℝ} {a : Comp} {ω : State}

theorem keeps_shift (hω : IsSymmetricState Δ a ω) (d : Cell) :
    Keeps ω fun u => (d + u.1, u.2) := by
  have hinj : Function.Injective fun u : Site => ((d + u.1, u.2) : Site) := by
    intro u v h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (add_left_cancel h1) h2
  refine ⟨hinj, fun A => ?_⟩
  have hhom : HoneycombXXZ.relabel (fun u : Site => ((d + u.1, u.2) : Site))
      = LocalAlgebra.translate d := by
    apply starAlgHom_ext
    intro ax u
    rw [HoneycombXXZ.relabel_spinAt hinj, translate_spinAt, add_comm]
  rw [hhom]
  exact hω.translate d A

theorem keeps_rotate (hω : IsSymmetricState Δ a ω) : Keeps ω rotateSite :=
  ⟨isLatticeSymmetry_rotateSite.bijective.1, hω.rotate⟩

theorem keeps_reflect (hω : IsSymmetricState Δ a ω) : Keeps ω reflectSite :=
  ⟨isLatticeSymmetry_reflectSite.bijective.1, hω.reflect⟩

theorem keeps_invert (hω : IsSymmetricState Δ a ω) : Keeps ω invertSite :=
  ⟨isLatticeSymmetry_invertSite.bijective.1, hω.invert⟩

end IsSymmetricState

/-- The symmetry that fixes `A(0,0)` and permutes the bond directions by `f`. -/
def pointPart (f : Fin 3 → Fin 3) (u : Site) : Site :=
  let c : Cell := u.1.1 • (step (f 0) - step (f 1)) + u.1.2 • (step (f 0) - step (f 2))
  if u.2 then (c + step (f 0), true) else (c, false)

theorem bondPermutation_cases : ∀ f : Fin 3 → Fin 3, Function.Injective f →
    f = ![0, 1, 2] ∨ f = ![0, 2, 1] ∨ f = ![1, 0, 2] ∨ f = ![1, 2, 0] ∨ f = ![2, 0, 1] ∨
      f = ![2, 1, 0] := by
  decide +kernel

/-- The point symmetries are words in the rotation and the reflection. -/
theorem pointPart_word :
    pointPart ![0, 1, 2] = id ∧ pointPart ![0, 2, 1] = reflectSite ∧
      pointPart ![1, 2, 0] = rotateSite ∧ pointPart ![2, 0, 1] = rotateSite ∘ rotateSite ∧
      pointPart ![1, 0, 2] = rotateSite ∘ reflectSite ∧
      pointPart ![2, 1, 0] = rotateSite ∘ rotateSite ∘ reflectSite := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · funext ⟨⟨i, j⟩, s⟩
      cases s <;>
        simp [pointPart, step, rotateSite, reflectSite] <;> omega

/-- Every symmetry is a translation after a point symmetry, with or without the inversion. -/
theorem LatticeSymmetry.act_eq (g : LatticeSymmetry) :
    g.act = (fun u : Site => ((g.shift + u.1, u.2) : Site))
      ∘ (if g.inversion then invertSite else id) ∘ pointPart g.dir := by
  funext ⟨c, s⟩
  by_cases h : g.inversion <;> cases s <;>
    simp [LatticeSymmetry.act, LatticeSymmetry.linear, pointPart, invertSite, h] <;> abel

theorem IsSymmetricState.keeps_pointPart {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) {f : Fin 3 → Fin 3} (hf : Function.Injective f) :
    Keeps ω (pointPart f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pointPart_word
  have hr := hω.keeps_rotate
  have hs := hω.keeps_reflect
  rcases bondPermutation_cases f hf with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h1]; exact keeps_id ω
  · rw [h2]; exact hs
  · rw [h5]; exact hr.comp hs
  · rw [h3]; exact hr
  · rw [h4]; exact hr.comp hr
  · rw [h6]; exact hr.comp (hr.comp hs)

/-- **Invariance.** A symmetric state is invariant under every symmetry of the lattice. -/
theorem IsSymmetricState.keeps_act {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) (g : LatticeSymmetry) : Keeps ω g.act := by
  rw [g.act_eq]
  refine (hω.keeps_shift g.shift).comp (Keeps.comp ?_ (hω.keeps_pointPart g.dir_injective))
  split_ifs
  · exact hω.keeps_invert
  · exact keeps_id ω

/-- The expectation does not change when a symmetry moves the placement. -/
theorem IsSymmetricState.siteHom_act {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) (g : LatticeSymmetry) {V : Type*} [Fintype V] [DecidableEq V]
    (f : V ↪ Site) (A : Op V) :
    ω (siteHom (f.trans ⟨g.act, g.act_injective⟩) A) = ω (siteHom f A) := by
  rw [← relabel_siteHom g.act_injective, (hω.keeps_act g).2]

end HoneycombXXZ
