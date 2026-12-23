-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripStateAuxExpect
public import HoneycombXXZ.SpinEnergy

/-!
# Two independent strips and the energy of one bond

The expectation of an operator on two strips is bilinear in the states of the two first virtual
bonds, it is given by a product density matrix, and it changes little if the two bond states change
little. The three spin products of one bond satisfy four linear inequalities in every state; they
give the spectral width `max 1 ((1 + Δ) / 2)` of a bond term.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

noncomputable section

namespace HoneycombXXZ

section PairDensity

variable {V₁ V₂ : Type*}

/-- The product of the density matrices of two disjoint systems. -/
def pairDensity (R₁ : Op V₁) (R₂ : Op V₂) : Op (V₁ ⊕ V₂) :=
  Matrix.of fun s t => R₁ (s ∘ Sum.inl) (t ∘ Sum.inl) * R₂ (s ∘ Sum.inr) (t ∘ Sum.inr)

theorem pairDensity_apply (R₁ : Op V₁) (R₂ : Op V₂) (s t : V₁ ⊕ V₂ → Bool) :
    pairDensity R₁ R₂ s t =
      R₁ (s ∘ Sum.inl) (t ∘ Sum.inl) * R₂ (s ∘ Sum.inr) (t ∘ Sum.inr) := rfl

theorem pairDensity_sub_left (R R' : Op V₁) (R₂ : Op V₂) :
    pairDensity (R - R') R₂ = pairDensity R R₂ - pairDensity R' R₂ := by
  ext s t
  simp [pairDensity_apply, sub_mul]

theorem pairDensity_sub_right (R₁ : Op V₁) (R R' : Op V₂) :
    pairDensity R₁ (R - R') = pairDensity R₁ R - pairDensity R₁ R' := by
  ext s t
  simp [pairDensity_apply, mul_sub]

variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem sum_sumElim [DecidableEq V₁] [DecidableEq V₂] {M : Type*} [AddCommMonoid M]
    (f : (V₁ ⊕ V₂ → Bool) → M) :
    ∑ s, f s = ∑ u : V₁ → Bool, ∑ u' : V₂ → Bool, f (Sum.elim u u') := by
  rw [← (Equiv.sumArrowEquivProdArrow V₁ V₂ Bool).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem pairDensity_posSemidef {R₁ : Op V₁} {R₂ : Op V₂} (h₁ : R₁.PosSemidef)
    (h₂ : R₂.PosSemidef) : (pairDensity R₁ R₂).PosSemidef := by
  have h := (h₁.kronecker h₂).submatrix fun s : V₁ ⊕ V₂ → Bool => (s ∘ Sum.inl, s ∘ Sum.inr)
  exact h

theorem pairDensity_trace (R₁ : Op V₁) (R₂ : Op V₂) :
    (pairDensity R₁ R₂).trace = R₁.trace * R₂.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [sum_sumElim, Finset.sum_mul_sum]
  rfl

omit [Fintype V₂] [DecidableEq V₂] in
theorem trace_mul_eq_sum (M N : Op V₁) : (M * N).trace = ∑ u, ∑ v, M u v * N v u := rfl

/-- The expectation in a product density matrix, first in the second and then in the first
system. -/
theorem trace_pairDensity_mul (R₁ : Op V₁) (R₂ : Op V₂) (B : Op (V₁ ⊕ V₂)) :
    (pairDensity R₁ R₂ * B).trace = (R₁ * Matrix.of fun u v => (R₂ * Matrix.of fun u' v' =>
      B (Sum.elim u u') (Sum.elim v v')).trace).trace := by
  refine (trace_mul_eq_sum _ _).trans (Eq.trans ?_ (trace_mul_eq_sum _ _).symm)
  rw [sum_sumElim]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h : ∀ u' : V₂ → Bool, ∑ t, pairDensity R₁ R₂ (Sum.elim u u') t * B t (Sum.elim u u') =
      ∑ v : V₁ → Bool, ∑ v' : V₂ → Bool,
        R₁ u v * (R₂ u' v' * B (Sum.elim v v') (Sum.elim u u')) := by
    intro u'
    rw [sum_sumElim]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
    rw [pairDensity_apply, mul_assoc]
    rfl
  rw [Finset.sum_congr rfl fun u' _ => h u', Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.of_apply, trace_mul_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.mul_sum]
  rfl

/-- Two product density matrices with close factors give close expectation values. -/
theorem abs_trace_pairDensity_sub_le {R₁ R₁' : Op V₁} {R₂ R₂' : Op V₂} {t₁ t₂ : ℝ}
    (h₁' : R₁'.PosSemidef) (h₂ : R₂.PosSemidef) (tr₁' : R₁'.trace = 1) (tr₂ : R₂.trace = 1)
    (hc₁ : TraceClose (R₁ - R₁') t₁) (hc₂ : TraceClose (R₂ - R₂') t₂) {A : Op (V₁ ⊕ V₂)}
    (hA : Aᴴ = A) (hA2 : A * A = (1 / 16 : ℂ) • 1) :
    |(pairDensity R₁ R₂ * A).trace.re - (pairDensity R₁' R₂' * A).trace.re| ≤ (t₁ + t₂) / 4 := by
  obtain ⟨P, N, hP, hN, hPN, ht⟩ := hc₁
  obtain ⟨P', N', hP', hN', hPN', ht'⟩ := hc₂
  have e : pairDensity R₁ R₂ - pairDensity R₁' R₂' =
      (pairDensity P R₂ - pairDensity N R₂) + (pairDensity R₁' P' - pairDensity R₁' N') := by
    rw [← pairDensity_sub_left, ← pairDensity_sub_right, ← hPN, ← hPN', pairDensity_sub_left,
      pairDensity_sub_right]
    abel
  have b₁ := abs_trace_mul_le (pairDensity_posSemidef hP h₂) hA hA2
  have b₂ := abs_trace_mul_le (pairDensity_posSemidef hN h₂) hA hA2
  have b₃ := abs_trace_mul_le (pairDensity_posSemidef h₁' hP') hA hA2
  have b₄ := abs_trace_mul_le (pairDensity_posSemidef h₁' hN') hA hA2
  rw [pairDensity_trace, tr₂, mul_one] at b₁ b₂
  rw [pairDensity_trace, tr₁', one_mul] at b₃ b₄
  have e' : (pairDensity R₁ R₂ * A).trace.re - (pairDensity R₁' R₂' * A).trace.re =
      ((pairDensity P R₂ * A).trace.re - (pairDensity N R₂ * A).trace.re) +
        ((pairDensity R₁' P' * A).trace.re - (pairDensity R₁' N' * A).trace.re) := by
    have h := congrArg (fun M => (M * A).trace.re) e
    simpa only [sub_mul, add_mul, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re,
      Complex.add_re] using h
  rw [e']
  rw [abs_le] at *
  constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2, b₃.1, b₃.2, b₄.1, b₄.2]

end PairDensity

namespace StripData

variable {W : ℕ} (S : StripData W)

/-- The expectation of an operator on two independent strips. -/
def pairExpect (n₁ : ℕ) (i₁ : Fin (2 * W)) (ρ₁ : Matrix (Fin (S.dim i₁)) (Fin (S.dim i₁)) ℂ)
    (n₂ : ℕ) (i₂ : Fin (2 * W)) (ρ₂ : Matrix (Fin (S.dim i₂)) (Fin (S.dim i₂)) ℂ)
    (B : Op (Fin n₁ ⊕ Fin n₂)) : ℂ :=
  S.expect n₁ i₁ ρ₁ fun u v => S.expect n₂ i₂ ρ₂ fun u' v' => B (Sum.elim u u') (Sum.elim v v')

theorem pairExpect_eq_trace (n₁ : ℕ) (i₁ : Fin (2 * W))
    (ρ₁ : Matrix (Fin (S.dim i₁)) (Fin (S.dim i₁)) ℂ) (n₂ : ℕ) (i₂ : Fin (2 * W))
    (ρ₂ : Matrix (Fin (S.dim i₂)) (Fin (S.dim i₂)) ℂ) (B : Op (Fin n₁ ⊕ Fin n₂)) :
    S.pairExpect n₁ i₁ ρ₁ n₂ i₂ ρ₂ B =
      (pairDensity (S.density n₁ i₁ ρ₁) (S.density n₂ i₂ ρ₂) * B).trace := by
  rw [trace_pairDensity_mul, ← expect_eq_trace]
  have h : (Matrix.of fun u v => (S.density n₂ i₂ ρ₂ * Matrix.of fun u' v' =>
      B (Sum.elim u u') (Sum.elim v v')).trace : Op (Fin n₁)) =
      fun u v => S.expect n₂ i₂ ρ₂ fun u' v' => B (Sum.elim u u') (Sum.elim v v') := by
    ext u v
    exact (S.expect_eq_trace n₂ i₂ ρ₂ _).symm
  rw [h]
  rfl

/-- The operator on the second strip for fixed configurations of the first strip. -/
def innerOp {V₁ V₂ : Type*} (B : Op (V₁ ⊕ V₂)) (u v : V₁ → Bool) : Op V₂ :=
  Matrix.of fun u' v' => B (Sum.elim u u') (Sum.elim v v')

/-- **Marginals of two strips.** Only the consecutive sites from the first to the last site of the
operator matter in each of the two strips. -/
theorem pairExpect_embed {N₁ N₂ m₁ m₂ : ℕ} (k₁ k₂ : ℕ) (h₁ : k₁ + m₁ ≤ N₁) (h₂ : k₂ + m₂ ≤ N₂)
    (i₁ i₂ : Fin (2 * W)) (ρ₁ : Matrix (Fin (S.dim i₁)) (Fin (S.dim i₁)) ℂ)
    (ρ₂ : Matrix (Fin (S.dim i₂)) (Fin (S.dim i₂)) ℂ) (f₁ : Fin m₁ → Fin N₁) (f₂ : Fin m₂ → Fin N₂)
    (hf₁ : ∀ j, (f₁ j : ℕ) = k₁ + j) (hf₂ : ∀ j, (f₂ j : ℕ) = k₂ + j)
    (C : Op (Fin m₁ ⊕ Fin m₂)) :
    S.pairExpect N₁ i₁ ρ₁ N₂ i₂ ρ₂ (embed (Sum.map f₁ f₂) C) =
      S.pairExpect m₁ (nextSite^[k₁] i₁) (S.iterTransfer k₁ i₁ ρ₁)
        m₂ (nextSite^[k₂] i₂) (S.iterTransfer k₂ i₂ ρ₂) C := by
  classical
  have hcomp : ∀ (u : Fin N₁ → Bool) (u' : Fin N₂ → Bool),
      Sum.elim u u' ∘ Sum.map f₁ f₂ = Sum.elim (u ∘ f₁) (u' ∘ f₂) := by
    intro u u'
    funext x
    cases x <;> rfl
  have hinner : ∀ u v : Fin N₁ → Bool,
      S.expect N₂ i₂ ρ₂ (innerOp (embed (Sum.map f₁ f₂) C) u v) =
      embed f₁ (Matrix.of fun a b => S.expect m₂ (nextSite^[k₂] i₂) (S.iterTransfer k₂ i₂ ρ₂)
        (innerOp C a b)) u v := by
    intro u v
    by_cases hc : ∀ x, x ∉ Set.range f₁ → u x = v x
    · rw [embed_apply_of _ _ hc, Matrix.of_apply, ← S.expect_embed_shift m₂ k₂ N₂ h₂ i₂ ρ₂ f₂ hf₂]
      congr 1
      ext u' v'
      rw [innerOp, Matrix.of_apply]
      by_cases hc' : ∀ x, x ∉ Set.range f₂ → u' x = v' x
      · rw [embed_apply_of _ _ hc', embed_apply_of, hcomp, hcomp]
        · rfl
        rintro (x | x) hx
        · exact hc x fun ⟨y, hy⟩ => hx ⟨Sum.inl y, by simp [hy]⟩
        · exact hc' x fun ⟨y, hy⟩ => hx ⟨Sum.inr y, by simp [hy]⟩
      · rw [embed_apply_of_not _ _ hc', embed_apply_of_not]
        intro h
        refine hc' fun x hx => h (Sum.inr x) ?_
        rintro ⟨y | y, hy⟩
        · simp at hy
        · exact hx ⟨y, by simpa using hy⟩
    · rw [embed_apply_of_not _ _ hc]
      have : innerOp (embed (Sum.map f₁ f₂) C) u v = 0 := by
        ext u' v'
        refine embed_apply_of_not _ _ fun h => hc fun x hx => h (Sum.inl x) ?_
        rintro ⟨y | y, hy⟩
        · exact hx ⟨y, by simpa using hy⟩
        · simp at hy
      exact (congrArg (S.expect N₂ i₂ ρ₂) this).trans (S.expect_zero_right N₂ i₂ ρ₂)
  have h := S.expect_embed_shift m₁ k₁ N₁ h₁ i₁ ρ₁ f₁ hf₁
    (Matrix.of fun a b => S.expect m₂ (nextSite^[k₂] i₂) (S.iterTransfer k₂ i₂ ρ₂) (innerOp C a b))
  refine Eq.trans ?_ h
  unfold pairExpect
  congr 1
  ext u v
  exact hinner u v

/-- The densities of two close bond states are close. -/
theorem traceClose_density (n : ℕ) (i : Fin (2 * W))
    {ρ σ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ} {t : ℝ} (h : TraceClose (ρ - σ) t) :
    TraceClose (S.density n i ρ - S.density n i σ) t := by
  obtain ⟨P, N, hP, hN, hPN, ht⟩ := h
  refine ⟨S.density n i P, S.density n i N, S.density_posSemidef n i hP,
    S.density_posSemidef n i hN, ?_, ?_⟩
  · rw [← map_sub, ← map_sub, hPN]
  · rwa [density_trace, density_trace]

/-- The next site of the site number `p` has the number `p + 1`. -/
theorem nextSite_cellSite (hW : 0 < W) (p : ℤ) :
    nextSite (cellSite hW p) = cellSite hW (p + 1) := by
  have hm : (0 : ℤ) < 2 * W := by omega
  apply Fin.ext
  have h1 := Int.emod_nonneg p hm.ne'
  have h2 := Int.emod_nonneg (p + 1) hm.ne'
  simp only [nextSite, cellSite]
  zify
  rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.emod_add_emod]

theorem nextSite_iterate_cellSite (hW : 0 < W) (k : ℕ) : ∀ p : ℤ,
    nextSite^[k] (cellSite hW p) = cellSite hW (p + k) := by
  induction k with
  | zero => intro p; simp
  | succ k ih =>
    intro p
    rw [Function.iterate_succ_apply, nextSite_cellSite, ih]
    congr 1
    push_cast
    ring

theorem cellSite_congr (hW : 0 < W) {p q : ℤ} (h : p % (2 * W) = q % (2 * W)) :
    cellSite hW p = cellSite hW q := by
  apply Fin.ext
  simp only [cellSite, h]

theorem stepDefect_nonneg (i : Fin (2 * W)) : 0 ≤ S.stepDefect i := traceNorm_nonneg _

/-- The defects of `L` full cells of `2 W` sites add up to `L δ`. -/
theorem sum_stepDefect (hW : 0 < W) (L : ℕ) :
    ∑ l ∈ Finset.range (2 * W * L), S.stepDefect (nextSite^[l] (cellSite hW 0)) =
      L * S.transferDefect := by
  have hcell : ∀ l : ℕ, nextSite^[l] (cellSite hW 0) = cellSite hW (l : ℤ) := fun l => by
    rw [nextSite_iterate_cellSite, zero_add]
  simp only [hcell]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    have h : ∑ x ∈ Finset.range (2 * W), S.stepDefect (cellSite hW ((2 * W * L + x : ℕ) : ℤ)) =
        S.transferDefect := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : cellSite hW ((2 * W * L + (x : ℕ) : ℕ) : ℤ) = x := by
        apply Fin.ext
        have hx2 := x.2
        simp only [cellSite]
        push_cast
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      rw [hx]
      rfl
    rw [h]
    push_cast
    ring

/-- Inside a patch of `L` cells the bond state differs from the reference by at most `L δ`. -/
theorem traceClose_patch (hW : 0 < W) {L k : ℕ} (hk : k ≤ 2 * W * L) {η : ℝ} (hη : 0 < η) :
    TraceClose (S.iterTransfer k (cellSite hW 0) (S.referenceState (cellSite hW 0)) -
      S.referenceState (nextSite^[k] (cellSite hW 0))) (L * S.transferDefect + k * η) := by
  obtain ⟨P, N, hP, hN, hPN, ht⟩ := S.traceClose_iterTransfer_reference hη k (cellSite hW 0)
  refine ⟨P, N, hP, hN, hPN, ht.trans ?_⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h : ∑ l ∈ Finset.range k, S.stepDefect (nextSite^[l] (cellSite hW 0)) ≤
      L * S.transferDefect := by
    rw [← S.sum_stepDefect hW L]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      fun _ _ _ => S.stepDefect_nonneg _
  linarith

/-- **One bond in the interior of two patches.** The true value differs from the reference value by
at most `2 L δ / 4`. -/
theorem abs_pairExpect_sub_le (hW : 0 < W) {L k₁ k₂ : ℕ} (hk₁ : k₁ ≤ 2 * W * L)
    (hk₂ : k₂ ≤ 2 * W * L) (m₁ m₂ : ℕ) {A : Op (Fin m₁ ⊕ Fin m₂)} (hA : Aᴴ = A)
    (hA2 : A * A = (1 / 16 : ℂ) • 1) :
    |(S.pairExpect m₁ (nextSite^[k₁] (cellSite hW 0))
        (S.iterTransfer k₁ (cellSite hW 0) (S.referenceState (cellSite hW 0)))
        m₂ (nextSite^[k₂] (cellSite hW 0))
        (S.iterTransfer k₂ (cellSite hW 0) (S.referenceState (cellSite hW 0))) A).re -
      (S.pairExpect m₁ (nextSite^[k₁] (cellSite hW 0)) (S.referenceState _)
        m₂ (nextSite^[k₂] (cellSite hW 0)) (S.referenceState _) A).re| ≤
      2 * (L * S.transferDefect) / 4 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η : ℝ := ε / (k₁ + k₂ + 1) with hηdef
  have hη : 0 < η := by positivity
  rw [pairExpect_eq_trace, pairExpect_eq_trace]
  refine (abs_trace_pairDensity_sub_le (S.density_posSemidef _ _ (S.referenceState_posSemidef _))
    (S.density_posSemidef _ _ (S.iterTransfer_posSemidef _ _ (S.referenceState_posSemidef _)))
    ?_ ?_ (S.traceClose_density _ _ (S.traceClose_patch hW hk₁ hη))
    (S.traceClose_density _ _ (S.traceClose_patch hW hk₂ hη)) hA hA2).trans ?_
  · rw [density_trace, referenceState_trace]
  · rw [density_trace, iterTransfer_trace, referenceState_trace]
  · have h : (k₁ + k₂ : ℝ) * η ≤ ε := by
      rw [hηdef, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith

end StripData

section BondTriple

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Three operators with the algebraic relations of `-Sˣ_u Sˣ_v`, `Sʸ_u Sʸ_v`, `-Sᶻ_u Sᶻ_v`. -/
structure IsBondTriple (T : Axis → Op V) : Prop where
  isHermitian : ∀ a, (T a)ᴴ = T a
  sq : ∀ a, T a * T a = (1 / 16 : ℂ) • 1
  mul_of_ne : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → T a * T b = (-1 / 4 : ℂ) • T c

/-- Conjugation with a unitary keeps the relations. -/
theorem IsBondTriple.conj {T : Axis → Op V} (hT : IsBondTriple T) {Q : Op V} (hQ : Qᴴ * Q = 1) :
    IsBondTriple fun a => Qᴴ * T a * Q := by
  have hQ' : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
  have hmul : ∀ A B : Op V, Qᴴ * A * Q * (Qᴴ * B * Q) = Qᴴ * (A * B) * Q := by
    intro A B
    calc Qᴴ * A * Q * (Qᴴ * B * Q) = Qᴴ * A * (Q * Qᴴ) * B * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨fun a => ?_, fun a => ?_, fun a b c h1 h2 h3 => ?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hT.isHermitian,
      Matrix.mul_assoc]
  · rw [hmul, hT.sq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ]
  · rw [hmul, hT.mul_of_ne a b c h1 h2 h3, Matrix.mul_smul, Matrix.smul_mul]

/-- Embedding into a larger system keeps the relations. -/
theorem IsBondTriple.embed {U : Type*} [Fintype U] [DecidableEq U] {T : Axis → Op V}
    (hT : IsBondTriple T) {f : V → U} (hf : Function.Injective f) :
    IsBondTriple fun a => HoneycombXXZ.embed f (T a) := by
  refine ⟨fun a => ?_, fun a => ?_, fun a b c h1 h2 h3 => ?_⟩
  · rw [← embed_conjTranspose, hT.isHermitian]
  · rw [← embed_mul hf, hT.sq, embed_smul, embed_one]
  · rw [← embed_mul hf, hT.mul_of_ne a b c h1 h2 h3, embed_smul]

/-- The product of two different spin operators at one site, times the same product at another
site. -/
theorem spin_mul_spin_mul (a b c : Axis) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ z : ℂ, z * z = -1 / 4 ∧ ∀ u : V, spin a u * spin b u = z • spin c u := by
  have hf : ∀ u : V, Function.Injective fun _ : Unit => u := fun u _ _ _ => rfl
  let m : Axis → Op Unit := fun a => Matrix.of fun s t => spinMatrix a (s ()) (t ())
  have key : ∀ z : ℂ, (∀ s t : Bool, ∑ r : Bool, spinMatrix a s r * spinMatrix b r t =
      z * spinMatrix c s t) → ∀ u : V, spin a u * spin b u = z • spin c u := by
    intro z hz u
    change embed _ (m a) * embed _ (m b) = z • embed _ (m c)
    rw [← embed_mul (hf u), ← embed_smul]
    congr 1
    ext s t
    rw [Matrix.mul_apply, ← (Equiv.funUnique Unit Bool).symm.sum_comp]
    exact hz (s ()) (t ())
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases a <;> cases b <;> cases c <;> first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac | skip
  · refine ⟨Complex.I / 2, by linear_combination hI / 4, key _ ?_⟩
    intro s t; cases s <;> cases t <;> simp [spinMatrix] <;> ring
  · refine ⟨-Complex.I / 2, by linear_combination hI / 4, key _ ?_⟩
    intro s t; cases s <;> cases t <;> simp [spinMatrix] <;> first
      | ring1 | linear_combination hI / 4 | linear_combination -hI / 4
  · refine ⟨-Complex.I / 2, by linear_combination hI / 4, key _ ?_⟩
    intro s t; cases s <;> cases t <;> simp [spinMatrix] <;> ring
  · refine ⟨Complex.I / 2, by linear_combination hI / 4, key _ ?_⟩
    intro s t; cases s <;> cases t <;> simp [spinMatrix] <;> ring
  · refine ⟨Complex.I / 2, by linear_combination hI / 4, key _ ?_⟩
    intro s t; cases s <;> cases t <;> simp [spinMatrix] <;> first
      | ring1 | linear_combination hI / 4 | linear_combination -hI / 4
  · refine ⟨-Complex.I / 2, by linear_combination hI / 4, key _ ?_⟩
    intro s t; cases s <;> cases t <;> simp [spinMatrix] <;> ring

/-- The three spin products of a bond, with the signs of the frame. -/
theorem isBondTriple_spin {u v : V} (huv : u ≠ v) :
    IsBondTriple fun a => frameSign a • (spin a u * spin a v : Op V) := by
  have hs : ∀ a, frameSign a * frameSign a = 1 := fun a => by
    unfold frameSign; split_ifs <;> norm_num
  have hcomm : ∀ a b, (spin a v * spin b u : Op V) = spin b u * spin a v :=
    fun a b => spin_commute huv.symm
  have hprod : ∀ a b, (spin a u * spin a v) * (spin b u * spin b v) =
      (spin a u * spin b u) * (spin a v * spin b v : Op V) := by
    intro a b
    calc _ = spin a u * (spin a v * spin b u) * spin b v := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcomm]; simp only [Matrix.mul_assoc]
  refine ⟨fun a => ?_, fun a => ?_, fun a b c hab hbc hac => ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (spin_isHermitian a u).eq,
      (spin_isHermitian a v).eq, hcomm]
    congr 1
    unfold frameSign
    split_ifs <;> simp
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, one_smul, hprod, spin_mul_self,
      spin_mul_self, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num
  · obtain ⟨z, hz, h⟩ := spin_mul_spin_mul (V := V) a b c hab hbc hac
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod, h, h, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, smul_smul]
    congr 1
    have hfs : frameSign a * frameSign b = frameSign c := by
      cases a <;> cases b <;> cases c <;> simp_all [frameSign]
    linear_combination (frameSign a * frameSign b) * hz + (-1 / 4) * hfs

/-- The four linear inequalities of the three bond values in a state. -/
structure BondValues (x : Axis → ℝ) : Prop where
  zero : 0 ≤ 1 / 4 - x .X - x .Y - x .Z
  one : 0 ≤ 1 / 4 + x .X + x .Y - x .Z
  two : 0 ≤ 1 / 4 + x .X - x .Y + x .Z
  three : 0 ≤ 1 / 4 - x .X + x .Y + x .Z

/-- The four inequalities hold for every positive normalized functional. -/
theorem IsBondTriple.bondValues {T : Axis → Op V} (hT : IsBondTriple T) (φ : Op V →ₗ[ℂ] ℂ)
    (hφ : ∀ C : Op V, 0 ≤ φ (Cᴴ * C)) (hφ1 : φ 1 = 1) : BondValues fun a => (φ (T a)).re := by
  have key : ∀ x y z : ℝ, x * x = 1 → y * y = 1 → z * z = 1 → x * y = -z → y * z = -x →
      x * z = -y → 0 ≤ 1 / 4 + x * (φ (T .X)).re + y * (φ (T .Y)).re + z * (φ (T .Z)).re := by
    intro x y z hx hy hz hxy hyz hxz
    let P : Op V := (1 / 4 : ℂ) • 1 + (x : ℂ) • T .X + (y : ℂ) • T .Y + (z : ℂ) • T .Z
    have hPh : Pᴴ = P := by simp [P, hT.isHermitian]
    have cx : (x : ℂ) * x = 1 := by exact_mod_cast hx
    have cy : (y : ℂ) * y = 1 := by exact_mod_cast hy
    have cz : (z : ℂ) * z = 1 := by exact_mod_cast hz
    have cxy : (x : ℂ) * y = -z := by exact_mod_cast hxy
    have cyz : (y : ℂ) * z = -x := by exact_mod_cast hyz
    have cxz : (x : ℂ) * z = -y := by exact_mod_cast hxz
    have hPP : Pᴴ * P = P := by
      rw [hPh]
      simp only [P, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
        smul_smul, hT.sq, hT.mul_of_ne .X .Y .Z (by decide) (by decide) (by decide),
        hT.mul_of_ne .Y .X .Z (by decide) (by decide) (by decide),
        hT.mul_of_ne .X .Z .Y (by decide) (by decide) (by decide),
        hT.mul_of_ne .Z .X .Y (by decide) (by decide) (by decide),
        hT.mul_of_ne .Y .Z .X (by decide) (by decide) (by decide),
        hT.mul_of_ne .Z .Y .X (by decide) (by decide) (by decide)]
      match_scalars
      · linear_combination (cx + cy + cz) / 16
      · linear_combination -cyz / 2
      · linear_combination -cxz / 2
      · linear_combination -cxy / 2
    have h := hφ P
    rw [hPP] at h
    have h1 := (Complex.nonneg_iff.mp h).1
    have h2 : φ P = (1 / 4 : ℂ) + (x : ℂ) * φ (T .X) + (y : ℂ) * φ (T .Y) +
        (z : ℂ) * φ (T .Z) := by
      simp only [P, map_add, map_smul, hφ1, smul_eq_mul, mul_one]
    rw [h2] at h1
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im] at h1
    norm_num at h1
    linarith
  have h0 := key (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h1 := key 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := key 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := key (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  constructor <;> linarith

/-- The inequalities are symmetric in the three axes. -/
theorem BondValues.perm {x : Axis → ℝ} (hx : BondValues x) (π : Equiv.Perm Axis) :
    BondValues fun a => x (π a) := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hXY : π .X ≠ π .Y := fun h => by cases π.injective h
  have hYZ : π .Y ≠ π .Z := fun h => by cases π.injective h
  have hXZ : π .X ≠ π .Z := fun h => by cases π.injective h
  constructor <;>
    (rcases hX : π .X <;> rcases hY : π .Y <;> rcases hZ : π .Z <;>
      simp only [hX, hY, hZ, ne_eq, not_true_eq_false] at hXY hYZ hXZ ⊢ <;> linarith)

/-- **The spectral width of a bond term.** -/
theorem BondValues.width {x y : Axis → ℝ} (hx : BondValues x) (hy : BondValues y) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    (x .X + x .Y + Δ * x .Z) - (y .X + y .Y + Δ * y .Z) ≤ max 1 ((1 + Δ) / 2) := by
  obtain ⟨a0, a1, a2, a3⟩ := hx
  obtain ⟨b0, b1, b2, b3⟩ := hy
  have hlow : -(2 + Δ) / 4 ≤ y .X + y .Y + Δ * y .Z := by
    have hz : 0 ≤ y .Z + 1 / 4 := by linarith
    have := mul_nonneg hΔ hz
    linarith
  rcases le_total Δ 1 with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have hz : 0 ≤ x .Z + 1 / 4 := by linarith
    have := mul_nonneg (sub_nonneg.mpr h) hz
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have hz : 0 ≤ 1 / 4 - x .Z := by linarith
    have := mul_nonneg (sub_nonneg.mpr h) hz
    linarith

end BondTriple

end HoneycombXXZ
