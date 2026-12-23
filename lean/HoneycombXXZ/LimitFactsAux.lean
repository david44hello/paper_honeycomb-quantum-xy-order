-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.LocalFacts
public import HoneycombXXZ.EnergyGeometry

/-!
# Symmetries of the Hamiltonian of a periodic domain, ground projections under relabelling
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology Matrix

noncomputable section

namespace HoneycombXXZ

section BondTerm

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem bondTerm_isHermitian (Δ : ℝ) {u v : V} (huv : u ≠ v) : (bondTerm Δ u v).IsHermitian := by
  unfold Matrix.IsHermitian bondTerm
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_mul, (spin_isHermitian _ _).eq,
    Complex.star_def, Complex.conj_ofReal]
  rw [spin_commute (a := .X) (b := .X) huv, spin_commute (a := .Y) (b := .Y) huv,
    spin_commute (a := .Z) (b := .Z) huv]

theorem embed_bondTerm_of_injective (Δ : ℝ) {f : W → V} (hf : Function.Injective f) (u v : W) :
    embed f (bondTerm Δ u v) = bondTerm Δ (f u) (f v) := by
  simp only [bondTerm, embed_add, embed_smul, embed_mul hf, embed_spin hf]

/-- A bond term commutes with an operator on sites away from both ends of the bond. -/
theorem bondTerm_commute_embed (Δ : ℝ) {f : W → V} (hf : Function.Injective f) {u v : V}
    (hu : ∀ w, f w ≠ u) (hv : ∀ w, f w ≠ v) (A : Op W) :
    bondTerm Δ u v * embed f A = embed f A * bondTerm Δ u v := by
  have h : ∀ a, Commute (spin a u * spin a v) (embed f A) := fun a =>
    Commute.mul_left (spin_commute_embed hf a hu A) (spin_commute_embed hf a hv A)
  exact ((h .X).add_left (h .Y)).add_left ((h .Z).smul_left _)

/-- A bond term is a real matrix. -/
theorem bondTerm_map_conj (Δ : ℝ) (u v : V) :
    (bondTerm Δ u v).map (starRingEnd ℂ) = bondTerm Δ u v := by
  have hadd : ∀ A B : Op V, (A + B).map (starRingEnd ℂ) =
      A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := fun A B =>
    map_add (RingHom.mapMatrix (starRingEnd ℂ)) A B
  have hmul : ∀ A B : Op V, (A * B).map (starRingEnd ℂ) =
      A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := fun A B =>
    map_mul (RingHom.mapMatrix (starRingEnd ℂ)) A B
  have hsmul : ∀ (c : ℂ) (A : Op V), (c • A).map (starRingEnd ℂ) =
      (starRingEnd ℂ c) • A.map (starRingEnd ℂ) := fun c A => by ext s t; simp
  unfold bondTerm
  rw [hadd, hadd, hsmul, hmul, hmul, hmul, spin_map_conj, spin_map_conj, spin_map_conj,
    spin_map_conj, spin_map_conj, spin_map_conj, Complex.conj_ofReal]
  simp

end BondTerm

section Relabel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The permutation of the configurations that belongs to a permutation of the sites. -/
def relabelConfig (σ : V ≃ V) : (V → Bool) ≃ (V → Bool) where
  toFun s := s ∘ σ
  invFun s := s ∘ σ.symm
  left_inv s := by funext v; simp
  right_inv s := by funext v; simp

theorem embed_equiv (σ : V ≃ V) (A : Op V) :
    embed σ A = A.submatrix (relabelConfig σ) (relabelConfig σ) := by
  ext s t
  rw [embed_apply_of]
  · rfl
  · intro v hv
    exact absurd ⟨σ.symm v, by simp⟩ hv

theorem trace_embed_equiv (σ : V ≃ V) (A : Op V) : (embed σ A).trace = A.trace := by
  rw [embed_equiv]
  exact Equiv.sum_comp (relabelConfig σ) fun s => A s s

/-- The relabelled ground projection of a matrix that does not change under the relabelling. -/
theorem IsGroundProjection.embed_equiv {M P : Op V} (hP : IsGroundProjection M P) (σ : V ≃ V)
    (hM : embed σ M = M) : IsGroundProjection M (embed σ P) := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · unfold Matrix.IsHermitian
    rw [← embed_conjTranspose, hP.isHermitian.eq]
  · rw [← embed_mul σ.injective, hP.idempotent]
  · have key : ∀ Q : Op V, embed σ Q *ᵥ v =
        (Q *ᵥ (v ∘ (relabelConfig σ).symm)) ∘ relabelConfig σ := fun Q => by
      rw [HoneycombXXZ.embed_equiv, submatrix_mulVec_equiv]
    have hinj : ∀ w w' : (V → Bool) → ℂ, w ∘ relabelConfig σ = w' ∘ relabelConfig σ ↔ w = w' :=
      fun w w' => (relabelConfig σ).surjective.injective_comp_right.eq_iff
    have hv : v = (v ∘ (relabelConfig σ).symm) ∘ relabelConfig σ := by
      funext s; simp
    have h1 := hP.range_eq (v ∘ (relabelConfig σ).symm)
    rw [← hinj, ← hv, ← key P] at h1
    rw [h1, ← hinj, ← key M, hM]
    have h2 : ((groundEnergy M : ℂ) • (v ∘ (relabelConfig σ).symm)) ∘ relabelConfig σ =
        (groundEnergy M : ℂ) • v := by
      funext s; simp
    rw [h2]

/-- The complex conjugate of a ground projection of a real matrix. -/
theorem IsGroundProjection.map_conj {n : Type*} [Fintype n] [DecidableEq n] {M P : Matrix n n ℂ}
    (hP : IsGroundProjection M P) (hM : M.map (starRingEnd ℂ) = M) :
    IsGroundProjection M (P.map (starRingEnd ℂ)) := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · ext i j
    have := congrFun (congrFun hP.isHermitian.eq i) j
    rw [conjTranspose_apply] at this ⊢
    rw [Matrix.map_apply, Matrix.map_apply, ← this]
    simp
  · have := map_mul (RingHom.mapMatrix (starRingEnd ℂ)) P P
    rw [hP.idempotent] at this
    exact this.symm
  · have key : ∀ (Q : Matrix n n ℂ), Q.map (starRingEnd ℂ) *ᵥ v = star (Q *ᵥ star v) := fun Q => by
      funext i
      simp [Matrix.mulVec, dotProduct, map_sum]
    have h1 := hP.range_eq (star v)
    rw [← star_inj, ← key P, star_star] at h1
    rw [h1, ← star_inj, ← key M, hM, star_smul, star_star]
    simp

end Relabel

namespace PeriodicDomain

variable (D : PeriodicDomain)

/-- The translation of the sites of a periodic domain. -/
def shiftTorus (d : Cell) : SiteOf D.Torus ≃ SiteOf D.Torus :=
  (Equiv.addRight (QuotientAddGroup.mk d : D.Torus)).prodCongr (Equiv.refl Bool)

theorem shiftTorus_apply (d : Cell) (q : D.Torus) (s : Bool) :
    D.shiftTorus d (q, s) = (q + QuotientAddGroup.mk d, s) := rfl

theorem shiftTorus_proj (d : Cell) (u : Site) :
    D.shiftTorus d (D.proj u) = D.proj (LocalAlgebra.shiftSites d u) := rfl

/-- The Hamiltonian of a periodic domain is translation invariant. -/
theorem embed_shiftTorus_hamiltonian (Δ : ℝ) (d : Cell) :
    embed (D.shiftTorus d) (D.hamiltonian Δ) = D.hamiltonian Δ := by
  change embedHom (D.shiftTorus d).toEmbedding (D.hamiltonian Δ) = _
  unfold hamiltonian
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (QuotientAddGroup.mk d : D.Torus)) _)
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [embedHom_apply]
  refine (embed_bondTerm_of_injective Δ (D.shiftTorus d).injective _ _).trans ?_
  rw [shiftTorus_apply, shiftTorus_apply, Equiv.coe_addRight, add_right_comm]

/-- The Hamiltonian of a periodic domain is a real matrix. -/
theorem hamiltonian_map_conj (Δ : ℝ) :
    (D.hamiltonian Δ).map (starRingEnd ℂ) = D.hamiltonian Δ := by
  change RingHom.mapMatrix (starRingEnd ℂ) (D.hamiltonian Δ) = _
  unfold hamiltonian
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => bondTerm_map_conj Δ _ _

end PeriodicDomain

end HoneycombXXZ
