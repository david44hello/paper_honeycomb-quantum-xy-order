-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.FamilyState
public import HoneycombXXZ.Layers
public import HoneycombXXZ.StripStateAuxPair

/-!
# Block product states, layers of equal gates, and the frame rotation

`place f A` is the operator `A` of a finite system acting on the sites `f v` of the lattice. A
product state of equal blocks does not change under a permutation of the blocks, and on two blocks
it is the product density matrix.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

namespace LocalAlgebra

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- The bijection of a finite system with its set of sites. -/
def placeSites (f : V ↪ Site) : V ↪ (Finset.univ.map f : Finset Site) where
  toFun v := ⟨f v, Finset.mem_map_of_mem f (Finset.mem_univ v)⟩
  inj' _ _ h := f.injective (congrArg Subtype.val h)

theorem placeSites_surjective (f : V ↪ Site) : Function.Surjective (placeSites f) := by
  rintro ⟨u, hu⟩
  obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hu
  exact ⟨v, rfl⟩

/-- The operator `A` of a finite system acting on the sites `f v` of the lattice. -/
def place (f : V ↪ Site) : Op V →⋆ₐ[ℂ] LocalAlgebra :=
  (ofLocal (Finset.univ.map f)).comp (embedHom (placeSites f))

theorem place_apply (f : V ↪ Site) (A : Op V) :
    place f A = ofLocal (Finset.univ.map f) (embed (placeSites f) A) := rfl

theorem ofLocal_embed {X : Finset Site} (g : V ↪ X) (A : Op V) :
    ofLocal X (embed g A) = place (g.trans (Function.Embedding.subtype _)) A := by
  have h : (Finset.univ.map (g.trans (Function.Embedding.subtype _)) : Finset Site) ≤ X := by
    intro u hu
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hu
    exact (g v).2
  rw [place_apply, ← ofLocal_inclusion h, inclusion, embedHom_apply,
    embed_embed (includeSites h).injective]
  rfl

/-- Placing an embedded operator. -/
theorem place_embed (f : V ↪ Site) (g : U ↪ V) (A : Op U) :
    place f (embed g A) = place (g.trans f) A := by
  rw [place_apply, embed_embed (placeSites f).injective]
  exact ofLocal_embed (g.trans (placeSites f)) A

theorem place_spin (f : V ↪ Site) (a : Axis) (v : V) : place f (spin a v) = spinAt a (f v) := by
  rw [place_apply, embed_spin (placeSites f).injective, ofLocal_spin]
  rfl

end LocalAlgebra

open LocalAlgebra

section Functionals

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A state on the operators of a finite system that is placed on the lattice. -/
def State.onPlace (ω : State) (f : V ↪ Site) : Op V →ₗ[ℂ] ℂ :=
  ω.toLinearMap ∘ₗ (place f).toAlgHom.toLinearMap

theorem State.onPlace_apply (ω : State) (f : V ↪ Site) (A : Op V) :
    ω.onPlace f A = ω (place f A) := rfl

theorem State.onPlace_nonneg (ω : State) (f : V ↪ Site) (C : Op V) :
    0 ≤ ω.onPlace f (Cᴴ * C) := by
  have h : place f (Cᴴ * C) = star (place f C) * place f C := by
    rw [map_mul]
    congr 1
    exact map_star (place f) C
  rw [State.onPlace_apply, h]
  exact ω.nonneg _

theorem State.onPlace_one (ω : State) (f : V ↪ Site) : ω.onPlace f 1 = 1 := by
  rw [State.onPlace_apply, _root_.map_one (place f)]
  exact ω.map_one

end Functionals

section Blocks

variable {ι F : Type} [Fintype F] [DecidableEq F]

/-- The sites of the blocks `j q` of a decomposition of the lattice into equal blocks. -/
def blockEmb (e : ι × F ≃ Site) {J : Type} (j : J ↪ ι) : J × F ↪ Site :=
  (j.prodMap (Function.Embedding.refl F)).trans e.toEmbedding

omit [Fintype F] [DecidableEq F] in
theorem blockEmb_apply (e : ι × F ≃ Site) {J : Type} (j : J ↪ ι) (q : J) (k : F) :
    blockEmb e j (q, k) = e (j q, k) := rfl

/-- Restriction of configurations along a bijection. -/
theorem sum_comp_bijective {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {φ : X → Y} (hφ : Function.Bijective φ) {M : Type*} [AddCommMonoid M]
    (g : (X → Bool) → M) : ∑ s : Y → Bool, g (s ∘ φ) = ∑ s : X → Bool, g s := by
  refine Fintype.sum_bijective (fun s : Y → Bool => s ∘ φ) ⟨?_, ?_⟩ _ _ fun _ => rfl
  · exact fun s t h => funext fun y => by
      obtain ⟨x, rfl⟩ := hφ.2 y
      exact congrFun h x
  · intro s
    refine ⟨s ∘ (Equiv.ofBijective φ hφ).symm, funext fun x => ?_⟩
    simp only [Function.comp_apply]
    congr 1
    exact (Equiv.ofBijective φ hφ).symm_apply_apply x

theorem embed_apply_surjective {X Y : Type*} {φ : X → Y} (hφ : Function.Surjective φ) (A : Op X)
    (s t : Y → Bool) : embed φ A s t = A (s ∘ φ) (t ∘ φ) :=
  embed_apply_of _ _ fun y hy => absurd (hφ y) (by simpa using hy)

/-- The formula for the product state of equal blocks. -/
def IsBlockState (e : ι × F ≃ Site) (R : Op F) (ω : State) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (j : J ↪ ι) (A : Op (J × F)),
    ω (place (blockEmb e j) A) = ∑ s : J × F → Bool, ∑ t : J × F → Bool,
      (∏ q : J, R (fun k => s (q, k)) (fun k => t (q, k))) * A t s

/-- **Product state of equal blocks.** -/
theorem exists_blockState (e : ι × F ≃ Site) {R : Op F} (hR : R.PosSemidef) (hR1 : R.trace = 1) :
    ∃ ω : State, IsBlockState e R ω := by
  classical
  let emb : ι → (F ↪ Site) := fun i => ⟨fun k => e (i, k), fun k k' h => by
    simpa using e.injective h⟩
  let supp : ι → Finset Site := fun i => Finset.univ.map (emb i)
  have hdisj : Pairwise fun i i' => Disjoint (supp i) (supp i') := by
    intro i i' hii
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨k', -, h⟩ := Finset.mem_map.mp hu'
    exact hii (congrArg Prod.fst (e.injective h)).symm
  have hcover : ∀ u, ∃ i, u ∈ supp i := fun u =>
    ⟨(e.symm u).1, Finset.mem_map.mpr ⟨(e.symm u).2, Finset.mem_univ _, e.apply_symm_apply u⟩⟩
  let ρ : ∀ i, Op (supp i) := fun i =>
    R.submatrix (fun s => s ∘ placeSites (emb i)) (fun s => s ∘ placeSites (emb i))
  have hbij : ∀ i, Function.Bijective (placeSites (emb i)) := fun i =>
    ⟨(placeSites (emb i)).injective, placeSites_surjective (emb i)⟩
  obtain ⟨ω, hω⟩ := exists_productState supp hdisj hcover ρ (fun i => hR.submatrix _) (fun i => by
    rw [← hR1]
    exact sum_comp_bijective (hbij i) fun s => R s s)
  refine ⟨ω, fun J _ _ j A => ?_⟩
  have hsub : ∀ i ∈ Finset.univ.map j, supp i ≤ Finset.univ.map (blockEmb e j) := by
    intro i hi u hu
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_map.mpr ⟨(q, k), Finset.mem_univ _, rfl⟩
  have hcov : ∀ u ∈ Finset.univ.map (blockEmb e j), ∃ i ∈ Finset.univ.map j, u ∈ supp i := by
    intro u hu
    obtain ⟨⟨q, k⟩, -, rfl⟩ := Finset.mem_map.mp hu
    exact ⟨j q, Finset.mem_map_of_mem j (Finset.mem_univ q),
      Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
  have hb : Function.Bijective (placeSites (blockEmb e j)) :=
    ⟨(placeSites _).injective, placeSites_surjective _⟩
  rw [place_apply, hω (Finset.univ.map j) _ hsub hcov]
  let g : (J × F → Bool) → (J × F → Bool) → ℂ := fun s t =>
    (∏ q : J, R (fun k => s (q, k)) (fun k => t (q, k))) * A t s
  rw [← sum_comp_bijective hb fun s => ∑ t, g s t]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← sum_comp_bijective hb fun t => g (s ∘ placeSites (blockEmb e j)) t]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [embed_apply_surjective hb.2]
  refine congrArg (· * A (t ∘ placeSites (blockEmb e j)) (s ∘ placeSites (blockEmb e j))) ?_
  let E : J → (Finset.univ.map j : Finset ι) := fun q =>
    ⟨j q, Finset.mem_map_of_mem j (Finset.mem_univ q)⟩
  have hE : Function.Bijective E := by
    refine ⟨fun q q' h => j.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨i, hi⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hi
    exact ⟨q, rfl⟩
  exact (hE.prod_comp fun i : (Finset.univ.map j : Finset ι) =>
    ρ i (fun v => s (includeSites (hsub i i.2) v)) (fun v => t (includeSites (hsub i i.2) v))).symm

variable {e : ι × F ≃ Site} {R : Op F} {ω : State}

/-- Every finite system on the lattice lies in finitely many blocks. -/
theorem exists_blocks {V : Type*} [Fintype V] (f : V ↪ Site) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (j : J ↪ ι) (g : V ↪ J × F),
      f = g.trans (blockEmb e j) := by
  classical
  let I : Finset ι := Finset.univ.image fun v => (e.symm (f v)).1
  refine ⟨I, inferInstance, inferInstance, Function.Embedding.subtype _,
    ⟨fun v => (⟨(e.symm (f v)).1, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩,
      (e.symm (f v)).2), fun v v' h => ?_⟩, ?_⟩
  · have h1 := congrArg (fun p : I × F => (p.1 : ι)) h
    have h2 := congrArg (fun p : I × F => p.2) h
    exact f.injective (e.symm.injective (Prod.ext h1 h2))
  · ext1 v
    exact (e.apply_symm_apply (f v)).symm

/-- **Shift invariance.** A map of sites that permutes the blocks leaves the block state
invariant. -/
theorem IsBlockState.shift (hω : IsBlockState e R ω) {V : Type*} [Fintype V] [DecidableEq V]
    (f : V ↪ Site) (τ : ι ↪ ι) (σ : Site ↪ Site) (hσ : ∀ i k, σ (e (i, k)) = e (τ i, k))
    (A : Op V) : ω (place (f.trans σ) A) = ω (place f A) := by
  obtain ⟨J, _, _, j, g, rfl⟩ := exists_blocks (e := e) f
  have h : (g.trans (blockEmb e j)).trans σ = g.trans (blockEmb e (j.trans τ)) := by
    ext1 v
    exact hσ _ _
  rw [h, ← place_embed, ← place_embed, hω J, hω J]

/-- **Two blocks.** On two different blocks the state is the product density matrix. -/
theorem IsBlockState.two_blocks (hω : IsBlockState e R ω) {V : Type*} [Fintype V] [DecidableEq V]
    {i₁ i₂ : ι} (hi : i₁ ≠ i₂) (f : V ↪ Site) (g : V ↪ F ⊕ F)
    (hf : ∀ v, f v = Sum.elim (fun k => e (i₁, k)) (fun k => e (i₂, k)) (g v)) (A : Op V) :
    ω (place f A) = (pairDensity R R * embed g A).trace := by
  let j : Bool ↪ ι := ⟨fun b => if b then i₂ else i₁, fun b b' h => by
    cases b <;> cases b' <;> simp_all [hi.symm]⟩
  let E : F ⊕ F ≃ Bool × F := (Equiv.boolProdEquivSum F).symm
  have hEl : ∀ k, E (Sum.inl k) = (false, k) := fun k => rfl
  have hEr : ∀ k, E (Sum.inr k) = (true, k) := fun k => rfl
  have hfe : f = (g.trans E.toEmbedding).trans (blockEmb e j) := by
    ext1 v
    rw [hf v]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    rcases g v with k | k
    · rfl
    · rfl
  rw [hfe, ← place_embed, hω Bool]
  have hem : ∀ s t, embed (g.trans E.toEmbedding) A t s = embed g A (t ∘ E) (s ∘ E) := by
    intro s t
    have h : embed (g.trans E.toEmbedding) A = embed E (embed g A) :=
      (embed_embed E.injective g A).symm
    rw [h, embed_apply_surjective E.surjective]
  rw [trace_mul_eq_sum, ← sum_comp_bijective E.bijective]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← sum_comp_bijective E.bijective]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hem, Fintype.prod_bool, pairDensity_apply, mul_comm (R _ _)]
  rfl

end Blocks

section Gates

variable {ι : Type*} {G : Type*} [Fintype G] [DecidableEq G]

/-- **A layer of equal gates** on disjoint sets of sites. An operator that meets no gate does not
change, an operator that meets one gate is conjugated with this gate. -/
theorem exists_gateLayer (h : ι → (G ↪ Site)) (hinj : ∀ i i' a a', h i a = h i' a' → i = i')
    {Q : Op G} (hQ : Qᴴ * Q = 1) :
    ∃ T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra,
      (∀ {V : Type} [Fintype V] [DecidableEq V] (f : V ↪ Site) (A : Op V),
        (∀ i a v, h i a ≠ f v) → T (place f A) = place f A) ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (f : V ↪ Site) (A : Op V) (i : ι) (g : G ↪ V),
        (∀ a, f (g a) = h i a) → (∀ i' a v, h i' a = f v → i' = i) →
          T (place f A) = place f ((embed g Q)ᴴ * A * embed g Q) := by
  classical
  let supp : ι → Finset Site := fun i => Finset.univ.map (h i)
  let gate : ∀ i, Op (supp i) := fun i => embed (placeSites (h i)) Q
  have hdisj : Pairwise fun i i' => Disjoint (supp i) (supp i') := by
    intro i i' hii
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨a', -, ha⟩ := Finset.mem_map.mp hu'
    exact hii (hinj _ _ _ _ ha).symm
  have hgate : ∀ i, (gate i)ᴴ * gate i = 1 := by
    intro i
    rw [← embed_conjTranspose, ← embed_mul (placeSites (h i)).injective, hQ, embed_one]
  obtain ⟨T, hT⟩ := exists_layer supp hdisj gate hgate
  refine ⟨T, ?_, ?_⟩
  · intro V _ _ f A hA
    rw [place_apply, hT ∅ _ _ ?_]
    · simp [layerProduct]
    · intro i hi
      exfalso
      rw [Finset.not_disjoint_iff] at hi
      obtain ⟨u, hu, hu'⟩ := hi
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v, -, hv⟩ := Finset.mem_map.mp hu'
      exact hA i a v hv.symm
  · intro V _ _ f A i g hg hA
    have hP : layerProduct supp gate {i} = place f (embed g Q) := by
      rw [place_embed]
      have e : g.trans f = h i := by
        ext1 a
        exact hg a
      rw [e]
      simp [layerProduct, place_apply, supp, gate]
    have hstar : star (place f (embed g Q)) = place f (embed g Q)ᴴ :=
      (map_star (place f) (embed g Q)).symm
    rw [place_apply, hT {i} _ _ ?_, hP, ← place_apply, hstar, ← map_mul, ← map_mul]
    intro i' hi'
    rw [Finset.not_disjoint_iff] at hi'
    obtain ⟨u, hu, hu'⟩ := hi'
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v, -, hv⟩ := Finset.mem_map.mp hu'
    exact Finset.mem_singleton.mpr (hA i' a v hv.symm)

end Gates

/-- The rotation by `π` about the `y`-axis. -/
def flipMatrix : Matrix Bool Bool ℂ :=
  Matrix.of fun s t => if s = t then 0 else if s then Complex.I else -Complex.I

theorem flipMatrix_apply (s t : Bool) :
    flipMatrix s t = if s = t then 0 else if s then Complex.I else -Complex.I := rfl

theorem flipMatrix_unitary : flipMatrixᴴ * flipMatrix = 1 := by
  ext s t
  cases s <;> cases t <;>
    simp [flipMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem flipMatrix_conj (a : Axis) :
    flipMatrixᴴ * spinMatrix a * flipMatrix = frameSign a • spinMatrix a := by
  have hX : ∀ s t, spinMatrix .X s t = if s = t then 0 else 1 / 2 := fun _ _ => rfl
  have hY : ∀ s t, spinMatrix .Y s t =
      if s = t then 0 else if s then Complex.I / 2 else -Complex.I / 2 := fun _ _ => rfl
  have hZ : ∀ s t, spinMatrix .Z s t = if s = t then (if s then -1 / 2 else 1 / 2) else 0 :=
    fun _ _ => rfl
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext s t
  rw [Matrix.smul_apply, smul_eq_mul]
  cases a <;> cases s <;> cases t <;>
    simp [flipMatrix_apply, hX, hY, hZ, Matrix.mul_apply, Matrix.conjTranspose_apply, frameSign] <;>
    first
      | done
      | ring1
      | linear_combination hI / 2
      | linear_combination -hI / 2
      | linear_combination (Complex.I / 2) * hI
      | linear_combination (-Complex.I / 2) * hI

/-- **The frame.** A permutation `π` of the spin axes together with the rotation of every second
spin by `π` about the `y`-axis: every bond product gets the sign of the frame. -/
theorem exists_frame (π : Equiv.Perm Axis) :
    ∃ T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra, ∀ (a : Axis) (u v : Site), u.2 = false → v.2 = true →
      T (spinAt a u * spinAt a v) =
        frameSign (π a) • (spinAt (π a) u * spinAt (π a) v) := by
  obtain ⟨V, ε, hV, hε, h⟩ := exists_axisRotation π
  let V' : Bool → Matrix Bool Bool ℂ := fun s => if s then V * flipMatrix else V
  let ε' : Bool → Axis → ℂ := fun s a => if s then ε a * frameSign (π a) else ε a
  obtain ⟨T, hT⟩ := exists_siteRotation π ε' V' (by
    intro s
    cases s
    · simpa [V'] using hV
    · have e : (V * flipMatrix)ᴴ * (V * flipMatrix) = flipMatrixᴴ * (Vᴴ * V) * flipMatrix := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      simp only [V', ite_true]
      rw [e, hV, Matrix.mul_one, flipMatrix_unitary]) (by
    intro s a
    cases s
    · simpa [V', ε'] using h a
    · have e : (V * flipMatrix)ᴴ * spinMatrix a * (V * flipMatrix) =
          flipMatrixᴴ * (Vᴴ * spinMatrix a * V) * flipMatrix := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      simp only [V', ε', ite_true]
      rw [e, h, Matrix.mul_smul, Matrix.smul_mul, flipMatrix_conj, smul_smul])
  refine ⟨T, fun a u v hu hv => ?_⟩
  rw [map_mul, hT, hT, hu, hv]
  simp only [ε', ite_true, Bool.false_eq_true, ite_false]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rcases hε a with h1 | h1 <;> rw [h1] <;> ring

end HoneycombXXZ
