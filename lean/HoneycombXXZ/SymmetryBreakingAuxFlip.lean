-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SymmetricState

/-!
# The flip of all spins

The product of all `σˣ` exchanges the two states of every spin. It commutes with the Hamiltonian of
every periodic domain, so every periodic-limit ground state is invariant under the flip.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

section Flip

variable {V W : Type*}

/-- The flip of all spins of a configuration. -/
def flipConfig (V : Type*) : (V → Bool) ≃ (V → Bool) where
  toFun s v := !s v
  invFun s v := !s v
  left_inv s := by funext v; simp
  right_inv s := by funext v; simp

/-- The conjugation of an operator with the product of all `σˣ`. -/
def flipOp (A : Op V) : Op V := A.submatrix (flipConfig V) (flipConfig V)

theorem flipOp_add (A B : Op V) : flipOp (A + B) = flipOp A + flipOp B := rfl

theorem flipOp_smul (c : ℂ) (A : Op V) : flipOp (c • A) = c • flipOp A := rfl

theorem flipOp_sum {ι : Type*} (T : Finset ι) (A : ι → Op V) :
    flipOp (∑ i ∈ T, A i) = ∑ i ∈ T, flipOp (A i) := by
  ext s t
  simp only [flipOp, Matrix.submatrix_apply, Matrix.sum_apply]

theorem flipOp_mul [Fintype V] [DecidableEq V] (A B : Op V) :
    flipOp (A * B) = flipOp A * flipOp B :=
  (Matrix.submatrix_mul_equiv A B _ (flipConfig V) _).symm

theorem flipOp_embed (f : W → V) (A : Op W) : flipOp (embed f A) = embed f (flipOp A) := by
  ext s t
  by_cases h : ∀ v, v ∉ Set.range f → s v = t v
  · have h' : ∀ v, v ∉ Set.range f → flipConfig V s v = flipConfig V t v := fun v hv =>
      congrArg (fun b => !b) (h v hv)
    change embed f A (flipConfig V s) (flipConfig V t) = _
    rw [embed_apply_of f A h', embed_apply_of f _ h]
    rfl
  · have h' : ¬ ∀ v, v ∉ Set.range f → flipConfig V s v = flipConfig V t v := fun h1 =>
      h fun v hv => Bool.not_inj (h1 v hv)
    change embed f A (flipConfig V s) (flipConfig V t) = _
    rw [embed_apply_of_not f A h', embed_apply_of_not f _ h]

theorem flipOp_spin (a : Axis) (u : V) :
    flipOp (spin a u) = (if a = .X then (1 : ℂ) else -1) • spin a u := by
  rw [spin_eq_embed_oneSite, flipOp_embed, ← embed_smul]
  congr 1
  ext s t
  change spinMatrix a (!s ()) (!t ()) =
    (if a = .X then (1 : ℂ) else -1) * spinMatrix a (s ()) (t ())
  generalize s () = x
  generalize t () = y
  cases a <;> cases x <;> cases y <;> simp [spinMatrix] <;> ring

variable [Fintype V] [DecidableEq V]

theorem flipOp_bondTerm (Δ : ℝ) (u v : V) : flipOp (bondTerm Δ u v) = bondTerm Δ u v := by
  simp only [bondTerm, flipOp_add, flipOp_smul, flipOp_mul, flipOp_spin]
  simp

theorem flipOp_hamiltonian (D : PeriodicDomain) (Δ : ℝ) :
    flipOp (D.hamiltonian Δ) = D.hamiltonian Δ := by
  unfold PeriodicDomain.hamiltonian
  simp only [flipOp_sum, flipOp_bondTerm]

/-- The ground projection of a flip-invariant matrix is flip-invariant. -/
theorem IsGroundProjection.flipOp_eq {M P : Op V} (hP : IsGroundProjection M P)
    (hM : flipOp M = M) : flipOp P = P := by
  refine IsGroundProjection.unique (M := M) ⟨?_, ?_, fun v => ?_⟩ hP
  · change (flipOp P)ᴴ = flipOp P
    rw [flipOp, Matrix.conjTranspose_submatrix, hP.isHermitian.eq]
  · rw [← flipOp_mul, hP.idempotent]
  · have key : ∀ Q : Op V, flipOp Q *ᵥ v =
        (Q *ᵥ (v ∘ (flipConfig V).symm)) ∘ flipConfig V := fun Q => by
      rw [flipOp, Matrix.submatrix_mulVec_equiv]
    have hinj : ∀ w w' : (V → Bool) → ℂ, w ∘ flipConfig V = w' ∘ flipConfig V ↔ w = w' :=
      fun w w' => (flipConfig V).surjective.injective_comp_right.eq_iff
    have hv : v = (v ∘ (flipConfig V).symm) ∘ flipConfig V := by
      funext s; simp
    have h1 := hP.range_eq (v ∘ (flipConfig V).symm)
    rw [← hinj, ← hv, ← key P] at h1
    rw [h1, ← hinj, ← key M, hM]
    have h2 : ((groundEnergy M : ℂ) • (v ∘ (flipConfig V).symm)) ∘ flipConfig V =
        (groundEnergy M : ℂ) • v := by
      funext s; simp
    rw [h2]

theorem trace_mul_flipOp {M P : Op V} (hP : IsGroundProjection M P) (hM : flipOp M = M)
    (A : Op V) : (P * flipOp A).trace = (P * A).trace := by
  conv_lhs => rw [← hP.flipOp_eq hM, ← flipOp_mul]
  exact Equiv.sum_comp (flipConfig V) fun s => (P * A) s s

end Flip

/-- A periodic-limit ground state is invariant under the flip of all spins. -/
theorem IsPeriodicLimit.expect_flip {Δ : ℝ} {ω : State} (hω : IsPeriodicLimit Δ ω)
    (X : Finset Site) (A : Op X) : ω (ofLocal X (flipOp A)) = ω (ofLocal X A) := by
  obtain ⟨D, P, -, hP, hlim⟩ := hω
  refine tendsto_nhds_unique (hlim X (flipOp A)) ((hlim X A).congr fun n => ?_)
  rw [← flipOp_embed, trace_mul_flipOp (hP n) (flipOp_hamiltonian (D n) Δ)]

/-- An observable that the flip negates has expectation zero. -/
theorem IsPeriodicLimit.expect_eq_zero_of_flip {Δ : ℝ} {ω : State} (hω : IsPeriodicLimit Δ ω)
    (X : Finset Site) {A : Op X} (hA : flipOp A = -A) : ω (ofLocal X A) = 0 := by
  have h := hω.expect_flip X A
  rw [hA, map_neg, map_neg] at h
  exact self_eq_neg.mp h.symm

/-- The case of the component `Z`: the flip negates every `Z_u`. -/
theorem IsPeriodicLimit.expect_staggered_zero_Z {Δ : ℝ} {ω : State} (hω : IsPeriodicLimit Δ ω)
    (u v w : Site) : ω (staggeredAt .Z u) = 0 ∧
      ω (staggeredAt .Z u * staggeredAt .Z v * staggeredAt .Z w) = 0 := by
  let X : Finset Site := {u, v, w}
  let T : X → Op X := fun x => (sublatticeSign x.1.2 : ℂ) • spin .Z x
  have hT : ∀ x : X, ofLocal X (T x) = staggeredAt .Z x := fun x => by
    rw [map_smul, ofLocal_spin]
    rfl
  have hflip : ∀ x : X, flipOp (T x) = -T x := fun x => by
    simp only [T, flipOp_smul, flipOp_spin]
    simp
  have hu : u ∈ X := by simp [X]
  have hv : v ∈ X := by simp [X]
  have hw : w ∈ X := by simp [X]
  constructor
  · rw [← hT ⟨u, hu⟩]
    exact hω.expect_eq_zero_of_flip X (hflip _)
  · rw [← hT ⟨u, hu⟩, ← hT ⟨v, hv⟩, ← hT ⟨w, hw⟩, ← map_mul, ← map_mul]
    refine hω.expect_eq_zero_of_flip X ?_
    rw [flipOp_mul, flipOp_mul, hflip, hflip, hflip]
    simp

/-- The case of the component `X`: two quarter turns negate every `X_u`. -/
theorem IsPeriodicLimit.expect_staggered_zero_X {Δ : ℝ} {ω : State} (hω : IsPeriodicLimit Δ ω)
    (u v w : Site) : ω (staggeredAt .X u) = 0 ∧
      ω (staggeredAt .X u * staggeredAt .X v * staggeredAt .X w) = 0 := by
  have hT : ∀ x : Site, HoneycombXXZ.quarterTurn (HoneycombXXZ.quarterTurn (staggeredAt .X x)) =
      -staggeredAt .X x := fun x => by
    have h := exists_quarterTurn.choose_spec x
    change HoneycombXXZ.quarterTurn (HoneycombXXZ.quarterTurn
      ((sublatticeSign x.2 : ℂ) • spinAt .X x)) = -((sublatticeSign x.2 : ℂ) • spinAt .X x)
    have h1 : HoneycombXXZ.quarterTurn (spinAt .X x) = spinAt .Y x := h.1
    have h2 : HoneycombXXZ.quarterTurn (spinAt .Y x) = -spinAt .X x := h.2.1
    rw [map_smul, map_smul, h1, h2, smul_neg]
  have hzero : ∀ A : LocalAlgebra, HoneycombXXZ.quarterTurn (HoneycombXXZ.quarterTurn A) = -A →
      ω A = 0 := fun A hA => by
    have h := (hω.quarterTurn (HoneycombXXZ.quarterTurn A)).trans (hω.quarterTurn A)
    rw [hA, map_neg] at h
    exact self_eq_neg.mp h.symm
  refine ⟨hzero _ (hT u), hzero _ ?_⟩
  rw [map_mul, map_mul, map_mul, map_mul, hT, hT, hT]
  simp

end HoneycombXXZ
