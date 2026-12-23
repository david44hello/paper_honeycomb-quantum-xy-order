-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.GNS
public import HoneycombXXZ.SpinEnergy
public import HoneycombXXZ.LocalFactsAux

/-!
# Calculus in the algebra of local observables
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology

noncomputable section

namespace HoneycombXXZ

namespace LocalAlgebra

theorem ofLocal_inclusion {X Y : Finset Site} (h : X ≤ Y) (A : Op X) :
    ofLocal Y (inclusion h A) = ofLocal X A :=
  DirectLimit.Algebra.of_f (G := fun X : Finset Site => Op X) (f := fun _ _ h => inclusion h) h A

theorem exists_ofLocal (A : LocalAlgebra) : ∃ (X : Finset Site) (M : Op X), A = ofLocal X M := by
  obtain ⟨X, M, h⟩ := DirectLimit.exists_eq_mk (F := fun X : Finset Site => Op X)
    (fun _ _ h => inclusion h) A
  exact ⟨X, M, h⟩

theorem exists_ofLocal₂ (A B : LocalAlgebra) :
    ∃ (X : Finset Site) (M N : Op X), A = ofLocal X M ∧ B = ofLocal X N := by
  obtain ⟨X, M, N, h, h'⟩ := DirectLimit.exists_eq_mk₂ (F := fun X : Finset Site => Op X)
    (fun _ _ h => inclusion h) A B
  exact ⟨X, M, N, h, h'⟩

theorem ofLocal_injective (X : Finset Site) : Function.Injective (ofLocal X) :=
  DirectLimit.mk_injective (F := fun X : Finset Site => Op X) (fun _ _ h => inclusion h)
    (fun _ _ h => embed_injective (includeSites h).injective) X

theorem ofLocal_spin (X : Finset Site) (a : Axis) (u : X) : ofLocal X (spin a u) = spinAt a u := by
  have h : ({(u : Site)} : Finset Site) ≤ X := Finset.singleton_subset_iff.mpr u.2
  rw [spinAt, ← ofLocal_inclusion h, inclusion, embedHom_apply,
    embed_spin (includeSites h).injective]
  rfl

theorem star_spinAt (a : Axis) (u : Site) : star (spinAt a u) = spinAt a u := by
  rw [spinAt, ← map_star, Matrix.star_eq_conjTranspose, (spin_isHermitian a _).eq]

theorem spinAt_mul_self (a : Axis) (u : Site) :
    spinAt a u * spinAt a u = (1 / 4 : ℂ) • (1 : LocalAlgebra) := by
  rw [spinAt, ← map_mul, spin_mul_self, map_smul, map_one]

theorem spinAt_commute (a b : Axis) {u v : Site} (huv : u ≠ v) :
    spinAt a u * spinAt b v = spinAt b v * spinAt a u := by
  have hu : u ∈ ({u, v} : Finset Site) := by simp
  have hv : v ∈ ({u, v} : Finset Site) := by simp
  rw [← ofLocal_spin {u, v} a ⟨u, hu⟩, ← ofLocal_spin {u, v} b ⟨v, hv⟩, ← map_mul, ← map_mul,
    spin_commute fun h => huv (congrArg Subtype.val h)]

theorem star_staggeredAt (a : Comp) (u : Site) : star (staggeredAt a u) = staggeredAt a u := by
  rw [staggeredAt, star_smul, star_spinAt, Complex.star_def, Complex.conj_ofReal]

theorem star_bondAt (Δ : ℝ) (b : Cell × Fin 3) : star (bondAt Δ b) = bondAt Δ b := by
  have hne : ((b.1, false) : Site) ≠ (b.1 + step b.2, true) := by simp
  simp only [bondAt, star_add, star_smul, star_mul, star_spinAt, Complex.star_def,
    Complex.conj_ofReal]
  rw [spinAt_commute .X .X hne, spinAt_commute .Y .Y hne, spinAt_commute .Z .Z hne]

/-- The spin operators generate the algebra of local observables. -/
theorem adjoin_spinAt :
    Algebra.adjoin ℂ (Set.range fun p : Axis × Site => spinAt p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  induction M using op_induction with
  | hspin a u =>
    rw [ofLocal_spin]
    exact Algebra.subset_adjoin ⟨(a, (u : Site)), rfl⟩
  | hone c => rw [AlgHomClass.commutes]; exact Subalgebra.algebraMap_mem _ c
  | hadd A B hA hB => rw [map_add]; exact add_mem (hA trivial) (hB trivial)
  | hmul A B hA hB => rw [map_mul]; exact mul_mem (hA trivial) (hB trivial)

/-- Induction over all local observables from the spin operators. -/
theorem spinAt_induction {p : LocalAlgebra → Prop} (hspin : ∀ a u, p (spinAt a u))
    (hone : ∀ c : ℂ, p (algebraMap ℂ LocalAlgebra c)) (hadd : ∀ A B, p A → p B → p (A + B))
    (hmul : ∀ A B, p A → p B → p (A * B)) (A : LocalAlgebra) : p A := by
  have hA : A ∈ Algebra.adjoin ℂ (Set.range fun p : Axis × Site => spinAt p.1 p.2) := by
    rw [adjoin_spinAt]; trivial
  refine Algebra.adjoin_induction (p := fun A _ => p A) ?_ hone (fun _ _ _ _ => hadd _ _)
    (fun _ _ _ _ => hmul _ _) hA
  rintro _ ⟨⟨a, u⟩, rfl⟩
  exact hspin a u

/-- Two homomorphisms that agree on the spin operators are equal. -/
theorem hom_eq_of_spinAt (S T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra)
    (h : ∀ a u, S (spinAt a u) = T (spinAt a u)) (A : LocalAlgebra) : S A = T A := by
  induction A using spinAt_induction with
  | hspin a u => exact h a u
  | hone c => rw [AlgHomClass.commutes, AlgHomClass.commutes]
  | hadd A B hA hB => rw [map_add, map_add, hA, hB]
  | hmul A B hA hB => rw [map_mul, map_mul, hA, hB]

/-- The bonds with at least one end in `X`. -/
def bondsMeeting (X : Finset Site) : Finset (Cell × Fin 3) :=
  X.biUnion fun u => Finset.univ.image fun α : Fin 3 => if u.2 then (u.1 - step α, α) else (u.1, α)

theorem mem_bondsMeeting {X : Finset Site} {b : Cell × Fin 3} :
    b ∈ bondsMeeting X ↔ (b.1, false) ∈ X ∨ (b.1 + step b.2, true) ∈ X := by
  obtain ⟨c, α⟩ := b
  simp only [bondsMeeting, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨c', s⟩, hu, β, hβ⟩
    cases s
    · simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq] at hβ
      obtain ⟨rfl, rfl⟩ := hβ
      exact Or.inl hu
    · simp only [ite_true, Prod.mk.injEq] at hβ
      obtain ⟨rfl, rfl⟩ := hβ
      right
      simpa using hu
  · rintro (h | h)
    · exact ⟨_, h, α, by simp⟩
    · exact ⟨_, h, α, by simp⟩

/-- A spin operator commutes with the observables of a finite set that does not contain its site. -/
theorem spinAt_commute_ofLocal (a : Axis) {X : Finset Site} {v : Site} (hv : v ∉ X) (M : Op X) :
    spinAt a v * ofLocal X M = ofLocal X M * spinAt a v := by
  induction M using op_induction with
  | hspin b w =>
    rw [ofLocal_spin]
    exact spinAt_commute a b fun h => hv (h ▸ w.2)
  | hone c => rw [AlgHomClass.commutes]; exact (Algebra.commutes c _).symm
  | hadd A B hA hB => rw [map_add, mul_add, add_mul, hA, hB]
  | hmul A B hA hB => rw [map_mul, ← mul_assoc, hA, mul_assoc, hB, mul_assoc]

theorem bondAt_commute (Δ : ℝ) {X : Finset Site} {b : Cell × Fin 3} (hb : b ∉ bondsMeeting X)
    (M : Op X) : bondAt Δ b * ofLocal X M = ofLocal X M * bondAt Δ b := by
  rw [mem_bondsMeeting, not_or] at hb
  have h : ∀ a, Commute (spinAt a (b.1, false) * spinAt a (b.1 + step b.2, true)) (ofLocal X M) :=
    fun a => Commute.mul_left (spinAt_commute_ofLocal a hb.1 M) (spinAt_commute_ofLocal a hb.2 M)
  exact ((h .X).add_left (h .Y)).add_left ((h .Z).smul_left _)

/-- The commutator with the infinite Hamiltonian is a finite sum. -/
theorem commutatorH_ofLocal (Δ : ℝ) (X : Finset Site) (M : Op X) {S : Finset (Cell × Fin 3)}
    (hS : bondsMeeting X ⊆ S) :
    commutatorH Δ (ofLocal X M) =
      ∑ b ∈ S, (bondAt Δ b * ofLocal X M - ofLocal X M * bondAt Δ b) := by
  unfold commutatorH
  apply finsum_eq_sum_of_support_subset
  intro b hb
  by_contra hbS
  exact hb (sub_eq_zero.mpr (bondAt_commute Δ (fun h => hbS (hS h)) M))

/-- Only finitely many bonds contribute to the commutator. -/
theorem finite_support_commutator (Δ : ℝ) (A : LocalAlgebra) :
    (Function.support fun b => bondAt Δ b * A - A * bondAt Δ b).Finite := by
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  refine (bondsMeeting X).finite_toSet.subset fun b hb => ?_
  by_contra hbS
  exact hb (sub_eq_zero.mpr (bondAt_commute Δ hbS M))

theorem commutatorH_add (Δ : ℝ) (A B : LocalAlgebra) :
    commutatorH Δ (A + B) = commutatorH Δ A + commutatorH Δ B := by
  unfold commutatorH
  rw [← finsum_add_distrib (finite_support_commutator Δ A) (finite_support_commutator Δ B)]
  refine finsum_congr fun b => ?_
  noncomm_ring

theorem commutatorH_smul (Δ : ℝ) (c : ℂ) (A : LocalAlgebra) :
    commutatorH Δ (c • A) = c • commutatorH Δ A := by
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  rw [← map_smul, commutatorH_ofLocal Δ X _ subset_rfl, commutatorH_ofLocal Δ X _ subset_rfl,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- The commutator with the Hamiltonian as a linear map. -/
def commutatorLinear (Δ : ℝ) : LocalAlgebra →ₗ[ℂ] LocalAlgebra where
  toFun := commutatorH Δ
  map_add' := commutatorH_add Δ
  map_smul' := commutatorH_smul Δ

theorem commutatorH_mul (Δ : ℝ) (A B : LocalAlgebra) :
    commutatorH Δ (A * B) = commutatorH Δ A * B + A * commutatorH Δ B := by
  obtain ⟨X, M, N, rfl, rfl⟩ := exists_ofLocal₂ A B
  rw [← map_mul, commutatorH_ofLocal Δ X _ subset_rfl, commutatorH_ofLocal Δ X _ subset_rfl,
    commutatorH_ofLocal Δ X _ subset_rfl, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul]
  noncomm_ring

theorem commutatorH_star (Δ : ℝ) (A : LocalAlgebra) :
    commutatorH Δ (star A) = - star (commutatorH Δ A) := by
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  rw [← map_star, commutatorH_ofLocal Δ X _ subset_rfl, commutatorH_ofLocal Δ X _ subset_rfl,
    star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_sub, star_mul, star_mul, star_bondAt, map_star, neg_sub]

/-- The bijection of a finite set of sites with its image under an injective map of sites. -/
def mapSites (φ : Site ↪ Site) (X : Finset Site) : X ↪ X.map φ where
  toFun x := ⟨φ x, Finset.mem_map_of_mem φ x.2⟩
  inj' _ _ h := Subtype.ext (φ.injective (congrArg Subtype.val h))

theorem relabel_compat (φ : Site ↪ Site) {X Y : Finset Site} (h : X ≤ Y) (M : Op X) :
    ofLocal (Y.map φ) (embedHom (mapSites φ Y) (inclusion h M)) =
      ofLocal (X.map φ) (embedHom (mapSites φ X) M) := by
  have h' : X.map φ ≤ Y.map φ := Finset.map_subset_map.mpr h
  rw [← ofLocal_inclusion h', inclusion, inclusion, embedHom_apply, embedHom_apply,
    embedHom_apply, embedHom_apply, embed_embed (mapSites φ Y).injective,
    embed_embed (includeSites h').injective]
  rfl

/-- The homomorphism of the local observables that comes from an injective map of sites. -/
def relabel (φ : Site ↪ Site) : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra where
  __ := DirectLimit.Algebra.lift (fun X : Finset Site => Op X) (fun _ _ h => inclusion h)
    LocalAlgebra (fun X => ((ofLocal (X.map φ)).comp (embedHom (mapSites φ X))).toAlgHom)
    (fun _ _ h M => relabel_compat φ h M)
  map_star' A := by
    obtain ⟨X, M, rfl⟩ := exists_ofLocal A
    exact map_star ((ofLocal (X.map φ)).comp (embedHom (mapSites φ X))) M

theorem relabel_ofLocal (φ : Site ↪ Site) (X : Finset Site) (M : Op X) :
    relabel φ (ofLocal X M) = ofLocal (X.map φ) (embed (mapSites φ X) M) := rfl

theorem relabel_spinAt (φ : Site ↪ Site) (a : Axis) (u : Site) :
    relabel φ (spinAt a u) = spinAt a (φ u) := by
  rw [spinAt, relabel_ofLocal, embed_spin (mapSites φ _).injective, ofLocal_spin]
  rfl

/-- The translation of the sites by the lattice vector `d`. -/
def shiftSites (d : Cell) : Site ↪ Site where
  toFun u := (u.1 + d, u.2)
  inj' u v h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (add_right_cancel h1) h2

/-- The translation of the local observables by the lattice vector `d`. -/
theorem exists_translate (d : Cell) :
    ∃ T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra, ∀ a u, T (spinAt a u) = spinAt a (u.1 + d, u.2) :=
  ⟨relabel (shiftSites d), fun a u => relabel_spinAt _ a u⟩

/-- The translation of the local observables by the lattice vector `d`. -/
def translate (d : Cell) : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra := (exists_translate d).choose

theorem translate_spinAt (d : Cell) (a : Axis) (u : Site) :
    translate d (spinAt a u) = spinAt a (u.1 + d, u.2) := (exists_translate d).choose_spec a u

/-- The translation of an operator on `X` is the same operator on the translated set. -/
theorem translate_ofLocal (d : Cell) (X : Finset Site) (M : Op X) :
    translate d (ofLocal X M) =
      ofLocal (X.map (shiftSites d)) (embed (mapSites (shiftSites d) X) M) := by
  rw [← relabel_ofLocal]
  exact hom_eq_of_spinAt _ _ (fun a u => by rw [translate_spinAt, relabel_spinAt]; rfl) _

theorem translate_zero (A : LocalAlgebra) : translate 0 A = A :=
  hom_eq_of_spinAt (translate 0) (StarAlgHom.id ℂ LocalAlgebra)
    (fun a u => by rw [translate_spinAt, add_zero]; rfl) A

theorem translate_translate (d e : Cell) (A : LocalAlgebra) :
    translate d (translate e A) = translate (e + d) A :=
  hom_eq_of_spinAt ((translate d).comp (translate e)) (translate (e + d))
    (fun a u => by
      rw [StarAlgHom.comp_apply, translate_spinAt, translate_spinAt, translate_spinAt, add_assoc]) A

theorem translate_bondAt (Δ : ℝ) (d : Cell) (b : Cell × Fin 3) :
    translate d (bondAt Δ b) = bondAt Δ (b.1 + d, b.2) := by
  simp only [bondAt, map_add, map_mul, map_smul, translate_spinAt, add_right_comm]

theorem translate_commutatorH (Δ : ℝ) (d : Cell) (A : LocalAlgebra) :
    translate d (commutatorH Δ A) = commutatorH Δ (translate d A) := by
  unfold commutatorH
  rw [map_finsum (translate d) (finite_support_commutator Δ A)]
  refine Eq.trans ?_ (finsum_comp_equiv ((Equiv.addRight d).prodCongr (Equiv.refl (Fin 3)))
    (f := fun b => bondAt Δ b * translate d A - translate d A * bondAt Δ b))
  refine finsum_congr fun b => ?_
  have hb : ((Equiv.addRight d).prodCongr (Equiv.refl (Fin 3))) b = (b.1 + d, b.2) := rfl
  rw [map_sub, map_mul, map_mul, translate_bondAt, hb]

/-- Entrywise complex conjugation, constructed on the direct limit. -/
def conjHom : LocalAlgebra →+* LocalAlgebra :=
  DirectLimit.Ring.lift (fun X : Finset Site => Op X) (fun _ _ h => inclusion h)
    LocalAlgebra (fun X => (ofLocal X).toAlgHom.toRingHom.comp (RingHom.mapMatrix (starRingEnd ℂ)))
    (fun X Y h M => by
      change ofLocal Y ((embed (includeSites h) M).map (starRingEnd ℂ)) =
        ofLocal X (M.map (starRingEnd ℂ))
      rw [← embed_map_conj, ← ofLocal_inclusion h]
      rfl)

theorem conjHom_ofLocal (X : Finset Site) (M : Op X) :
    conjHom (ofLocal X M) = ofLocal X (M.map (starRingEnd ℂ)) := rfl

/-- Entrywise complex conjugation of local observables in the `Z`-basis: an antilinear ring
homomorphism that fixes `X` and `Z` and changes the sign of `Y`. -/
theorem exists_conjugate :
    ∃ J : LocalAlgebra →+* LocalAlgebra, (∀ (c : ℂ) A, J (c • A) = (starRingEnd ℂ c) • J A) ∧
      (∀ A, J (star A) = star (J A)) ∧ (∀ A, J (J A) = A) ∧
      ∀ a u, J (spinAt a u) = (if a = .Y then (-1 : ℂ) else 1) • spinAt a u := by
  refine ⟨conjHom, fun c A => ?_, fun A => ?_, fun A => ?_, fun a u => ?_⟩
  · obtain ⟨X, M, rfl⟩ := exists_ofLocal A
    rw [← map_smul, conjHom_ofLocal, conjHom_ofLocal, ← map_smul]
    congr 1
    ext s t
    simp
  · obtain ⟨X, M, rfl⟩ := exists_ofLocal A
    rw [← map_star, conjHom_ofLocal, conjHom_ofLocal, ← map_star]
    congr 1
  · obtain ⟨X, M, rfl⟩ := exists_ofLocal A
    rw [conjHom_ofLocal, conjHom_ofLocal]
    congr 1
    ext s t
    simp
  · rw [spinAt, conjHom_ofLocal, spin_map_conj, map_smul]

/-- Entrywise complex conjugation of local observables. -/
def conjugate : LocalAlgebra →+* LocalAlgebra := exists_conjugate.choose

theorem conjugate_smul (c : ℂ) (A : LocalAlgebra) :
    conjugate (c • A) = (starRingEnd ℂ c) • conjugate A := exists_conjugate.choose_spec.1 c A

theorem conjugate_star (A : LocalAlgebra) : conjugate (star A) = star (conjugate A) :=
  exists_conjugate.choose_spec.2.1 A

theorem conjugate_conjugate (A : LocalAlgebra) : conjugate (conjugate A) = A :=
  exists_conjugate.choose_spec.2.2.1 A

theorem conjugate_spinAt (a : Axis) (u : Site) :
    conjugate (spinAt a u) = (if a = .Y then (-1 : ℂ) else 1) • spinAt a u :=
  exists_conjugate.choose_spec.2.2.2 a u

/-- The conjugation of an operator on `X` is the entrywise conjugate matrix. -/
theorem conjugate_ofLocal (X : Finset Site) (M : Op X) :
    conjugate (ofLocal X M) = ofLocal X (M.map (starRingEnd ℂ)) := by
  rw [← conjHom_ofLocal]
  have hone : ∀ (J : LocalAlgebra →+* LocalAlgebra)
      (_ : ∀ (c : ℂ) A, J (c • A) = (starRingEnd ℂ c) • J A) (c : ℂ),
      J (algebraMap ℂ LocalAlgebra c) = algebraMap ℂ LocalAlgebra (starRingEnd ℂ c) := by
    intro J hJ c
    rw [Algebra.algebraMap_eq_smul_one, hJ, map_one, Algebra.algebraMap_eq_smul_one]
  generalize ofLocal X M = A
  induction A using spinAt_induction with
  | hspin a u => rw [conjugate_spinAt, spinAt, conjHom_ofLocal, spin_map_conj, map_smul]
  | hone c =>
    rw [hone _ conjugate_smul, hone _ fun c A => ?_]
    obtain ⟨X, M, rfl⟩ := exists_ofLocal A
    rw [← map_smul, conjHom_ofLocal, conjHom_ofLocal, ← map_smul]
    congr 1
    ext s t
    simp
  | hadd A B hA hB => rw [map_add, map_add, hA, hB]
  | hmul A B hA hB => rw [map_mul, map_mul, hA, hB]

theorem conjugate_bondAt (Δ : ℝ) (b : Cell × Fin 3) : conjugate (bondAt Δ b) = bondAt Δ b := by
  simp only [bondAt, map_add, map_mul, conjugate_smul, conjugate_spinAt, Complex.conj_ofReal]
  simp

theorem conjugate_commutatorH (Δ : ℝ) (A : LocalAlgebra) :
    conjugate (commutatorH Δ A) = commutatorH Δ (conjugate A) := by
  unfold commutatorH
  rw [map_finsum conjugate (finite_support_commutator Δ A)]
  refine finsum_congr fun b => ?_
  rw [map_sub, map_mul, map_mul, conjugate_bondAt]

end LocalAlgebra

open LocalAlgebra

/-- A bound of a local observable: `A` is a finite sum of observables `ofLocal (X i) (M i)` with
at most `n` sites in each `X i`, and the operator norms of the `M i` have the sum at most `c`. -/
def IsBoundedBy (n : ℕ) (c : ℝ) (A : LocalAlgebra) : Prop :=
  open scoped Matrix.Norms.L2Operator in
  ∃ (N : ℕ) (X : Fin N → Finset Site) (M : ∀ i, Op (X i)),
    A = ∑ i, ofLocal (X i) (M i) ∧ (∀ i, (X i).card ≤ n) ∧ ∑ i, ‖M i‖ ≤ c

section Norms

open scoped Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem norm_one_op_le : ‖(1 : Op V)‖ ≤ 1 := CStarRing.norm_one.le

/-- The norm of a spin operator is at most `1/2`. -/
theorem norm_spin_le (a : Axis) (u : V) : ‖(spin a u : Op V)‖ ≤ 1 / 2 := by
  have h : ‖(spin a u : Op V)‖ * ‖(spin a u : Op V)‖ ≤ 1 / 4 := by
    rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, (spin_isHermitian a u).eq,
      spin_mul_self, norm_smul]
    have := norm_one_op_le (V := V)
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [h4]
    linarith
  nlinarith [norm_nonneg (spin a u : Op V)]

theorem norm_spin_mul_spin_le (a : Axis) (u v : V) : ‖(spin a u * spin a v : Op V)‖ ≤ 1 / 4 := by
  refine (norm_mul_le _ _).trans ?_
  nlinarith [norm_spin_le a u, norm_spin_le a v, norm_nonneg (spin a u : Op V),
    norm_nonneg (spin a v : Op V)]

/-- The norm of a bond term is at most `(2 + |Δ|) / 4`. -/
theorem norm_bondTerm_le (Δ : ℝ) (u v : V) : ‖(bondTerm Δ u v : Op V)‖ ≤ (2 + |Δ|) / 4 := by
  have h1 := norm_spin_mul_spin_le .X u v
  have h2 := norm_spin_mul_spin_le .Y u v
  have h3 := norm_spin_mul_spin_le .Z u v
  have h4 : ‖((Δ : ℂ) • (spin .Z u * spin .Z v) : Op V)‖ ≤ |Δ| * (1 / 4) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg Δ)
  unfold bondTerm
  refine (norm_add_le _ _).trans ?_
  have h5 := norm_add_le (spin .X u * spin .X v : Op V) (spin .Y u * spin .Y v)
  linarith

theorem norm_inclusion_le {X Y : Finset Site} (h : X ≤ Y) (M : Op X) : ‖inclusion h M‖ ≤ ‖M‖ :=
  NonUnitalStarAlgHom.norm_apply_le (inclusion h) M

theorem inner_gnsVector (ω : State) (A B : LocalAlgebra) :
    inner ℂ (gnsVector ω A) (gnsVector ω B) = ω (star A * B) :=
  UniformSpace.Completion.inner_coe _ _

/-- `ω(A* A) ≤ ‖A‖²` for an operator on a finite set of sites. -/
theorem State.star_mul_ofLocal_le (ω : State) (X : Finset Site) (M : Op X) :
    (ω (star (ofLocal X M) * ofLocal X M)).re ≤ ‖M‖ ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N : Op X, algebraMap ℝ (Op X) (‖M‖ ^ 2) - star M * M = star N * N := by
    open scoped MatrixOrder in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (sub_nonneg.mpr (CStarAlgebra.star_mul_le_algebraMap_norm_sq M))
  have h := ω.nonneg (ofLocal X N)
  have h1 : ofLocal X (algebraMap ℝ (Op X) (‖M‖ ^ 2)) = ((‖M‖ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (Op X), Algebra.algebraMap_eq_smul_one, map_smul,
      _root_.map_one]
    rfl
  rw [← map_star, ← map_mul, ← hN, map_sub, h1, map_mul, map_star, map_sub, map_smul, ω.map_one,
    smul_eq_mul, mul_one] at h
  have h2 := (Complex.nonneg_iff.mp h).1
  rw [Complex.sub_re, Complex.ofReal_re] at h2
  linarith

theorem norm_gnsVector_sq (ω : State) (A : LocalAlgebra) :
    ‖gnsVector ω A‖ ^ 2 = (ω (star A * A)).re := by
  rw [← inner_gnsVector, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem norm_gnsVector_ofLocal_le (ω : State) (X : Finset Site) (M : Op X) :
    ‖gnsVector ω (ofLocal X M)‖ ≤ ‖M‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg M)
  rw [norm_gnsVector_sq]
  exact ω.star_mul_ofLocal_le X M

/-- The norm of the vector `A Ω` is at most the bound of `A`. -/
theorem norm_gnsVector_le_of_isBoundedBy (ω : State) {n : ℕ} {c : ℝ} {A : LocalAlgebra}
    (hA : IsBoundedBy n c A) : ‖gnsVector ω A‖ ≤ c := by
  obtain ⟨N, X, M, rfl, -, hc⟩ := hA
  rw [map_sum]
  exact ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => norm_gnsVector_ofLocal_le ω (X i) (M i))).trans hc

theorem isBoundedBy_of_sum {ι : Type*} [Fintype ι] {n : ℕ} {c : ℝ} {A : LocalAlgebra}
    (X : ι → Finset Site) (M : ∀ i, Op (X i)) (hA : A = ∑ i, ofLocal (X i) (M i))
    (hX : ∀ i, (X i).card ≤ n) (hM : ∑ i, ‖M i‖ ≤ c) : IsBoundedBy n c A := by
  refine ⟨Fintype.card ι, fun i => X ((Fintype.equivFin ι).symm i),
    fun i => M ((Fintype.equivFin ι).symm i), ?_, fun i => hX _, ?_⟩
  · rw [hA]
    exact (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => ofLocal (X i) (M i)).symm
  · refine le_trans (le_of_eq ?_) hM
    exact Equiv.sum_comp (Fintype.equivFin ι).symm fun i => ‖M i‖

theorem isBoundedBy_ofLocal {n : ℕ} {c : ℝ} (X : Finset Site) (M : Op X) (hX : X.card ≤ n)
    (hM : ‖M‖ ≤ c) : IsBoundedBy n c (ofLocal X M) :=
  isBoundedBy_of_sum (fun _ : Unit => X) (fun _ => M) (by simp) (fun _ => hX) (by simpa using hM)

theorem IsBoundedBy.mono {n n' : ℕ} {c c' : ℝ} {A : LocalAlgebra} (hA : IsBoundedBy n c A)
    (hn : n ≤ n') (hc : c ≤ c') : IsBoundedBy n' c' A := by
  obtain ⟨N, X, M, h, hX, hM⟩ := hA
  exact ⟨N, X, M, h, fun i => (hX i).trans hn, hM.trans hc⟩

theorem IsBoundedBy.add {n : ℕ} {c d : ℝ} {A B : LocalAlgebra} (hA : IsBoundedBy n c A)
    (hB : IsBoundedBy n d B) : IsBoundedBy n (c + d) (A + B) := by
  obtain ⟨N, X, M, rfl, hX, hM⟩ := hA
  obtain ⟨N', X', M', rfl, hX', hM'⟩ := hB
  refine isBoundedBy_of_sum (ι := Fin N ⊕ Fin N') (Sum.elim X X')
    (fun i => match i with
      | .inl i => M i
      | .inr i => M' i) ?_ ?_ ?_
  · rw [Fintype.sum_sum_type]
    rfl
  · rintro (i | i)
    · exact hX i
    · exact hX' i
  · rw [Fintype.sum_sum_type]
    exact add_le_add hM hM'

theorem IsBoundedBy.sum {ι : Type*} {n : ℕ} (s : Finset ι) {c : ι → ℝ} {B : ι → LocalAlgebra}
    (h : ∀ i ∈ s, IsBoundedBy n (c i) (B i)) : IsBoundedBy n (∑ i ∈ s, c i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => ∅, fun _ => 0, by simp, by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The product `A* B` of two operators on finite sets of sites lives on the union of the sets. -/
theorem isBoundedBy_star_mul_ofLocal {n : ℕ} (X Y : Finset Site) (M : Op X) (N : Op Y)
    (hX : X.card ≤ n) (hY : Y.card ≤ n) :
    IsBoundedBy (2 * n) (‖M‖ * ‖N‖) (star (ofLocal X M) * ofLocal Y N) := by
  have h1 : X ≤ X ∪ Y := Finset.subset_union_left
  have h2 : Y ≤ X ∪ Y := Finset.subset_union_right
  rw [← ofLocal_inclusion h1, ← ofLocal_inclusion h2, ← map_star, ← map_mul]
  refine isBoundedBy_ofLocal _ _ ((Finset.card_union_le X Y).trans (by omega)) ?_
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  exact mul_le_mul (norm_inclusion_le h1 M) (norm_inclusion_le h2 N) (norm_nonneg _) (norm_nonneg _)

theorem card_bondsMeeting_le (X : Finset Site) : (bondsMeeting X).card ≤ 3 * X.card := by
  rw [mul_comm]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun u _ => ?_
  exact Finset.card_image_le.trans (by simp)

/-- The commutator of one bond term with an operator on `X`, if the bond meets `X`. -/
theorem isBoundedBy_bond_commutator (Δ : ℝ) {n : ℕ} {X : Finset Site} (hX : X.card ≤ n) (M : Op X)
    {b : Cell × Fin 3} (hb : b ∈ bondsMeeting X) :
    IsBoundedBy (n + 1) (2 * ((2 + |Δ|) / 4) * ‖M‖)
      (bondAt Δ b * ofLocal X M - ofLocal X M * bondAt Δ b) := by
  set Y : Finset Site := insert (b.1, false) (insert (b.1 + step b.2, true) X) with hYdef
  have hXY : X ≤ Y := fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hu : ((b.1, false) : Site) ∈ Y := Finset.mem_insert_self _ _
  have hv : ((b.1 + step b.2, true) : Site) ∈ Y :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hY : Y.card ≤ n + 1 := by
    rcases mem_bondsMeeting.mp hb with h | h
    · rw [hYdef, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)]
      exact (Finset.card_insert_le _ _).trans (by omega)
    · rw [hYdef, Finset.insert_eq_of_mem h]
      exact (Finset.card_insert_le _ _).trans (by omega)
  have hbond : bondAt Δ b = ofLocal Y (bondTerm Δ ⟨_, hu⟩ ⟨_, hv⟩) := by
    simp only [bondAt, bondTerm, map_add, map_mul, map_smul, ofLocal_spin]
  rw [hbond, ← ofLocal_inclusion hXY, ← map_mul, ← map_mul, ← map_sub]
  refine isBoundedBy_ofLocal _ _ hY ?_
  have h1 := norm_bondTerm_le Δ (⟨_, hu⟩ : Y) ⟨_, hv⟩
  have h2 := norm_inclusion_le hXY M
  have h3 : (0 : ℝ) ≤ (2 + |Δ|) / 4 := by positivity
  refine (norm_sub_le _ _).trans ?_
  have h4 := (norm_mul_le (bondTerm Δ (⟨_, hu⟩ : Y) ⟨_, hv⟩) (inclusion hXY M)).trans
    (mul_le_mul h1 h2 (norm_nonneg _) h3)
  have h5 := (norm_mul_le (inclusion hXY M) (bondTerm Δ (⟨_, hu⟩ : Y) ⟨_, hv⟩)).trans
    (mul_le_mul h2 h1 (norm_nonneg _) (norm_nonneg _))
  linarith

theorem isBoundedBy_commutatorH_ofLocal (Δ : ℝ) {n : ℕ} {X : Finset Site} (hX : X.card ≤ n)
    (M : Op X) :
    IsBoundedBy (n + 1) (6 * n * ((2 + |Δ|) / 4) * ‖M‖) (commutatorH Δ (ofLocal X M)) := by
  rw [commutatorH_ofLocal Δ X M subset_rfl]
  refine (IsBoundedBy.sum _ fun b hb => isBoundedBy_bond_commutator Δ hX M hb).mono le_rfl ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : ((bondsMeeting X).card : ℝ) ≤ 3 * n := by
    exact_mod_cast (card_bondsMeeting_le X).trans (Nat.mul_le_mul_left 3 hX)
  have h2 : (0 : ℝ) ≤ 2 * ((2 + |Δ|) / 4) * ‖M‖ := by positivity
  calc _ ≤ 3 * (n : ℝ) * (2 * ((2 + |Δ|) / 4) * ‖M‖) := mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by ring

end Norms

theorem State.norm_le_of_isBoundedBy (ω : State) {n : ℕ} {c : ℝ} {A : LocalAlgebra}
    (hA : IsBoundedBy n c A) : ‖ω A‖ ≤ c := by
  have h1 : ‖gnsVector ω 1‖ = 1 := by
    have h := norm_gnsVector_sq ω 1
    rw [star_one, mul_one, ω.map_one, Complex.one_re] at h
    nlinarith [norm_nonneg (gnsVector ω 1)]
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (gnsVector ω 1) (gnsVector ω A)
  rw [inner_gnsVector, star_one, one_mul, h1, one_mul] at h2
  exact h2.trans (norm_gnsVector_le_of_isBoundedBy ω hA)

theorem exists_isBoundedBy (A : LocalAlgebra) : ∃ (n : ℕ) (c : ℝ), 0 ≤ c ∧ IsBoundedBy n c A := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  exact ⟨X.card, ‖M‖, norm_nonneg M, isBoundedBy_ofLocal X M le_rfl le_rfl⟩

theorem IsBoundedBy.star_mul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {A : LocalAlgebra}
    (hA : IsBoundedBy n c A) : IsBoundedBy (2 * n) (c ^ 2) (star A * A) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨N, X, M, rfl, hX, hM⟩ := hA
  rw [star_sum, Finset.sum_mul_sum]
  refine (IsBoundedBy.sum _ fun i _ => IsBoundedBy.sum _ fun j _ =>
    isBoundedBy_star_mul_ofLocal (X i) (X j) (M i) (M j) (hX i) (hX j)).mono le_rfl ?_
  rw [← Finset.sum_mul_sum, sq]
  exact mul_le_mul hM hM (Finset.sum_nonneg fun i _ => norm_nonneg _) hc

theorem IsBoundedBy.commutatorH {Δ : ℝ} {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {A : LocalAlgebra}
    (hA : IsBoundedBy n c A) :
    IsBoundedBy (n + 1) (6 * n * ((2 + |Δ|) / 4) * c) (LocalAlgebra.commutatorH Δ A) := by
  clear hc
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨N, X, M, rfl, hX, hM⟩ := hA
  have h : LocalAlgebra.commutatorH Δ (∑ i, ofLocal (X i) (M i)) =
      ∑ i, LocalAlgebra.commutatorH Δ (ofLocal (X i) (M i)) :=
    map_sum (commutatorLinear Δ) _ _
  rw [h]
  refine (IsBoundedBy.sum _ fun i _ => isBoundedBy_commutatorH_ofLocal Δ (hX i) (M i)).mono
    le_rfl ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- The bound of the iterated commutators. -/
theorem IsBoundedBy.commutator_pow {Δ : ℝ} {n₀ : ℕ} {c : ℝ} (hc : 0 ≤ c) {A : LocalAlgebra}
    (hA : IsBoundedBy n₀ c A) (n : ℕ) :
    IsBoundedBy (n₀ + n) ((6 * ((2 + |Δ|) / 4)) ^ n * c * (n + n₀).factorial)
      ((commutatorLinear Δ ^ n) A) := by
  induction n with
  | zero =>
    refine hA.mono (by simp) ?_
    have : (1 : ℝ) ≤ (0 + n₀).factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    rw [pow_zero, one_mul]
    exact le_mul_of_one_le_right hc this
  | succ n ih =>
    have h0 : (commutatorLinear Δ ^ (n + 1)) A =
        LocalAlgebra.commutatorH Δ ((commutatorLinear Δ ^ n) A) := by
      rw [pow_succ']
      rfl
    rw [h0]
    refine (ih.commutatorH (Δ := Δ) (by positivity)).mono (by omega) ?_
    have h1 : ((n + 1 + n₀).factorial : ℝ) = (n + 1 + n₀ : ℝ) * (n + n₀).factorial := by
      rw [show n + 1 + n₀ = n + n₀ + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    rw [h1, pow_succ]
    push_cast
    have h2 : (0 : ℝ) ≤ (6 * ((2 + |Δ|) / 4)) ^ n * c * (n + n₀).factorial *
        (6 * ((2 + |Δ|) / 4)) := by positivity
    nlinarith

/-- The norms of the iterated commutators grow at most like `Cⁿ (n + k)!`, in every state. -/
theorem exists_commutatorH_growth (Δ : ℝ) (A : LocalAlgebra) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ (ω : State) (n : ℕ),
      ‖gnsVector ω ((commutatorLinear Δ ^ n) A)‖ ≤ C ^ (n + 1) * (n + k).factorial := by
  obtain ⟨n₀, c, hc, hA⟩ := exists_isBoundedBy A
  have hK : (0 : ℝ) < 6 * ((2 + |Δ|) / 4) := by positivity
  refine ⟨6 * ((2 + |Δ|) / 4) + c, n₀, by linarith, fun ω n => ?_⟩
  refine (norm_gnsVector_le_of_isBoundedBy ω (hA.commutator_pow hc n)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hK.le (by linarith) n) (by linarith) hc (by positivity)

theorem denseRange_gnsVector (ω : State) : DenseRange (gnsVector ω) :=
  UniformSpace.Completion.denseRange_coe (α := PreGNS ω)

end HoneycombXXZ
