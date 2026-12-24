-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.PointSymmetry
public import HoneycombXXZ.LimitFacts
public import HoneycombXXZ.TorusEnergy
public import HoneycombXXZ.StatementsB

/-!
# The average over the point symmetries (Lemma 3.2)
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- An infrared state with all symmetries of the lattice, invariant under a quarter turn of the spins
about the third axis, whose bond energies are all equal to `2 ε₀ / 3`. -/
structure IsSymmetricState (Δ : ℝ) (a : Comp) (ω : State) : Prop extends IsInfraredState Δ a ω where
  rotate : ∀ A, ω (relabel rotateSite A) = ω A
  reflect : ∀ A, ω (relabel reflectSite A) = ω A
  invert : ∀ A, ω (relabel invertSite A) = ω A
  quarter : ∀ A, ω (quarterTurn A) = ω A
  energy : ∀ ε₀ : ℝ, IsGroundEnergyDensity Δ ε₀ → ∀ b, ω (bondAt Δ b) = ((2 / 3 * ε₀ : ℝ) : ℂ)

private theorem sym_quarter_spin (u : Site) :
    quarterTurn (spinAt .X u) = spinAt .Y u ∧
      quarterTurn (spinAt .Y u) = -spinAt .X u ∧
      quarterTurn (spinAt .Z u) = spinAt .Z u :=
  exists_quarterTurn.choose_spec u

private def symQuarterPhase {V : Type*} [Fintype V] (s : V → Bool) : ℂ :=
  ∏ u, if s u then -Complex.I else 1

private theorem symQuarterPhase_unit {V : Type*} [Fintype V] (s : V → Bool) :
    star (symQuarterPhase s) * symQuarterPhase s = 1 := by
  classical
  let p : V → ℂ := fun u => if s u then -Complex.I else 1
  have hp (u : V) : star (p u) * p u = 1 := by
    cases hs : s u <;> simp [p, hs]
  have hprod (F : Finset V) :
      star (∏ u ∈ F, p u) * (∏ u ∈ F, p u) = 1 := by
    induction F using Finset.induction_on with
    | empty =>
        simp
    | @insert u F hu hF =>
        simp only [Finset.prod_insert hu, star_mul]
        calc
          _ = (star (p u) * p u) *
              (star (∏ v ∈ F, p v) * (∏ v ∈ F, p v)) := by
            ring
          _ = 1 := by
            rw [hp u, hF]
            simp
  exact hprod Finset.univ

private theorem symQuarterPhase_pair {V : Type*} [Fintype V]
    (u : V) (s t : V → Bool) (h : ∀ v, v ≠ u → s v = t v) :
    star (symQuarterPhase s) * symQuarterPhase t =
      star (if s u then -Complex.I else 1) *
        (if t u then -Complex.I else 1) := by
  classical
  let p (r : V → Bool) (v : V) : ℂ := if r v then -Complex.I else 1
  have hprod (F : Finset V) :
      star (∏ v ∈ F, p s v) * (∏ v ∈ F, p t v) =
        ∏ v ∈ F, (star (p s v) * p t v) := by
    induction F using Finset.induction_on with
    | empty =>
        simp
    | @insert v F hv hF =>
        simp only [Finset.prod_insert hv, star_mul]
        calc
          _ = (star (p s v) * p t v) *
              (star (∏ w ∈ F, p s w) * (∏ w ∈ F, p t w)) := by
            ring
          _ = _ := by rw [hF]
  change star (∏ v : V, p s v) * (∏ v : V, p t v) = _
  rw [hprod]
  change (∏ v : V, (star (p s v) * p t v)) = star (p s u) * p t u
  apply Finset.prod_eq_single u
  · intro v _ hvu
    dsimp only [p]
    rw [h v hvu]
    cases ht : t v <;> simp [ht]
  · intro hu
    exact False.elim (hu (Finset.mem_univ u))

/-- The remaining entrywise calculation for the explicit diagonal quarter-turn matrix. -/
private theorem sym_quarter_diagonal_spin (V : Type*) [Fintype V] [DecidableEq V] :
    let U : Op V := Matrix.diagonal (fun s => symQuarterPhase s)
    ∀ u : V,
      Uᴴ * spin .X u * U = spin .Y u ∧
        Uᴴ * spin .Y u * U = -spin .X u ∧
        Uᴴ * spin .Z u * U = spin .Z u := by
  classical
  let U : Op V := Matrix.diagonal (fun s => symQuarterPhase s)
  change ∀ u : V,
    Uᴴ * spin .X u * U = spin .Y u ∧
      Uᴴ * spin .Y u * U = -spin .X u ∧
      Uᴴ * spin .Z u * U = spin .Z u
  have hstar :
      Uᴴ = Matrix.diagonal (fun s : V → Bool => star (symQuarterPhase s)) := by
    ext s t
    change star (U t s) = _
    by_cases h : s = t
    · subst t
      simp [U, Matrix.diagonal_apply]
    · simp [U, Matrix.diagonal_apply, h, Ne.symm h]
  have hentry (ax : Axis) (u : V) (s t : V → Bool) :
      (Uᴴ * spin ax u * U) s t =
        star (symQuarterPhase s) * spin ax u s t * symQuarterPhase t := by
    change
      (Uᴴ * spin ax u *
        Matrix.diagonal (fun r : V → Bool => symQuarterPhase r)) s t = _
    rw [hstar, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hspin (ax : Axis) (u : V) (s t : V → Bool) :
      spin ax u s t =
        if (∀ v, v ≠ u → s v = t v) then spinMatrix ax (s u) (t u) else 0 := by
    have hoff :
        (∀ v, v ∉ Set.range (fun _ : Unit => u) → s v = t v) ↔
          (∀ v, v ≠ u → s v = t v) := by
      simp
    by_cases h : ∀ v, v ≠ u → s v = t v
    · rw [if_pos h]
      exact embed_apply_of (fun _ : Unit => u)
        (fun r q => spinMatrix ax (r ()) (q ())) (hoff.mpr h)
    · rw [if_neg h]
      exact embed_apply_of_not (fun _ : Unit => u)
        (fun r q => spinMatrix ax (r ()) (q ()))
        (fun h' => h (hoff.mp h'))
  intro u
  have hcalc (ax : Axis) (s t : V → Bool)
      (h : ∀ v, v ≠ u → s v = t v) :
      (Uᴴ * spin ax u * U) s t =
        (star (if s u then -Complex.I else 1) *
          (if t u then -Complex.I else 1)) * spinMatrix ax (s u) (t u) := by
    rw [hentry, hspin, if_pos h]
    calc
      _ = (star (symQuarterPhase s) * symQuarterPhase t) *
          spinMatrix ax (s u) (t u) := by ring
      _ = _ := by rw [symQuarterPhase_pair u s t h]
  refine ⟨?_, ?_, ?_⟩
  · ext s t
    by_cases h : ∀ v, v ≠ u → s v = t v
    · rw [hcalc .X s t h, hspin .Y u s t, if_pos h]
      cases hs : s u <;> cases ht : t u <;>
        simp [spinMatrix, hs, ht, ← mul_div_assoc] <;> ring
    · rw [hentry, hspin .X u s t, hspin .Y u s t]
      simp [h]
  · ext s t
    change (Uᴴ * spin .Y u * U) s t = -(spin .X u s t)
    by_cases h : ∀ v, v ≠ u → s v = t v
    · rw [hcalc .Y s t h, hspin .X u s t, if_pos h]
      cases hs : s u <;> cases ht : t u <;>
        simp [spinMatrix, hs, ht, ← mul_div_assoc] <;> ring
    · rw [hentry, hspin .Y u s t, hspin .X u s t]
      simp [h]
  · ext s t
    by_cases h : ∀ v, v ≠ u → s v = t v
    · rw [hcalc .Z s t h, hspin .Z u s t, if_pos h]
      cases hs : s u <;> cases ht : t u <;>
        simp [spinMatrix, hs, ht, ← mul_div_assoc] <;> ring
    · rw [hentry, hspin .Z u s t]
      simp [h]

/-- The remaining finite-dimensional construction: take the diagonal matrix with entry
`∏ u, if s u then -I else 1` at the configuration `s`. -/
private theorem sym_exists_quarterUnitary (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ U : Op V, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ u : V,
        Uᴴ * spin .X u * U = spin .Y u ∧
          Uᴴ * spin .Y u * U = -spin .X u ∧
          Uᴴ * spin .Z u * U = spin .Z u := by
  classical
  let U : Op V := Matrix.diagonal (fun s => symQuarterPhase s)
  have hstar :
      Uᴴ = Matrix.diagonal (fun s : V → Bool => star (symQuarterPhase s)) := by
    ext s t
    change star (U t s) = _
    by_cases h : s = t
    · subst t
      simp [U, Matrix.diagonal_apply]
    · simp [U, Matrix.diagonal_apply, h, Ne.symm h]
  have hUl : Uᴴ * U = 1 := by
    rw [hstar]
    change
      Matrix.diagonal (fun s : V → Bool => star (symQuarterPhase s)) *
        Matrix.diagonal (fun s : V → Bool => symQuarterPhase s) = 1
    rw [Matrix.diagonal_mul_diagonal]
    have hfun :
        (fun s : V → Bool => star (symQuarterPhase s) * symQuarterPhase s) =
          (fun _ => (1 : ℂ)) := by
      funext s
      exact symQuarterPhase_unit s
    rw [hfun]
    rfl
  have hUr : U * Uᴴ = 1 := by
    rw [hstar]
    change
      Matrix.diagonal (fun s : V → Bool => symQuarterPhase s) *
        Matrix.diagonal (fun s : V → Bool => star (symQuarterPhase s)) = 1
    rw [Matrix.diagonal_mul_diagonal]
    have hfun :
        (fun s : V → Bool => symQuarterPhase s * star (symQuarterPhase s)) =
          (fun _ => (1 : ℂ)) := by
      funext s
      rw [mul_comm]
      exact symQuarterPhase_unit s
    rw [hfun]
    rfl
  exact ⟨U, hUl, hUr, sym_quarter_diagonal_spin V⟩

private def symQuarterHom {V : Type*} [Fintype V] [DecidableEq V]
    (U : Op V) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) :
    Op V →⋆ₐ[ℂ] Op V where
  toFun A := Uᴴ * A * U
  map_one' := by
    simpa only [mul_one] using hUl
  map_zero' := by
    simp only [mul_zero, zero_mul]
  map_add' A B := by
    simp only [mul_add, add_mul]
  map_mul' A B := by
    symm
    calc
      (Uᴴ * A * U) * (Uᴴ * B * U) =
          Uᴴ * A * (U * Uᴴ) * B * U := by
        simp only [mul_assoc]
      _ = Uᴴ * (A * B) * U := by
        rw [hUr]
        simp only [mul_one, mul_assoc]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      smul_mul_assoc, mul_one, hUl]
  map_star' A := by
    change Uᴴ * Aᴴ * U = (Uᴴ * A * U)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

private def symFiniteQuarter (V : Type*) [Fintype V] [DecidableEq V] :
    Op V →⋆ₐ[ℂ] Op V :=
  symQuarterHom (sym_exists_quarterUnitary V).choose
    (sym_exists_quarterUnitary V).choose_spec.1
    (sym_exists_quarterUnitary V).choose_spec.2.1

private theorem symFiniteQuarter_spin (V : Type*) [Fintype V] [DecidableEq V] (u : V) :
    symFiniteQuarter V (spin .X u) = spin .Y u ∧
      symFiniteQuarter V (spin .Y u) = -spin .X u ∧
      symFiniteQuarter V (spin .Z u) = spin .Z u :=
  (sym_exists_quarterUnitary V).choose_spec.2.2 u

private theorem sym_quarter_bondTerm {V : Type*} [Fintype V] [DecidableEq V]
    (T : Op V →⋆ₐ[ℂ] Op V)
    (hT : ∀ u : V,
      T (spin .X u) = spin .Y u ∧
        T (spin .Y u) = -spin .X u ∧
        T (spin .Z u) = spin .Z u)
    (Δ : ℝ) (u v : V) :
    T (bondTerm Δ u v) = bondTerm Δ u v := by
  simp only [bondTerm, map_add, map_mul, map_smul,
    (hT u).1, (hT v).1, (hT u).2.1, (hT v).2.1,
    (hT u).2.2, (hT v).2.2, neg_mul_neg]
  rw [add_comm (spin .Y u * spin .Y v) (spin .X u * spin .X v)]

private theorem symFiniteQuarter_hamiltonian (D : PeriodicDomain) (Δ : ℝ) :
    symFiniteQuarter (SiteOf D.Torus) (D.hamiltonian Δ) = D.hamiltonian Δ := by
  unfold PeriodicDomain.hamiltonian
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro α _
  exact sym_quarter_bondTerm (symFiniteQuarter (SiteOf D.Torus))
    (symFiniteQuarter_spin (SiteOf D.Torus)) Δ _ _

private theorem symFiniteQuarter_trace {V : Type*} [Fintype V] [DecidableEq V]
    {M P : Op V} (hP : IsGroundProjection M P)
    (hM : symFiniteQuarter V M = M) (A : Op V) :
    (P * symFiniteQuarter V A).trace = (P * A).trace := by
  let U : Op V := (sym_exists_quarterUnitary V).choose
  have hUl : Uᴴ * U = 1 :=
    (sym_exists_quarterUnitary V).choose_spec.1
  have hUr : U * Uᴴ = 1 :=
    (sym_exists_quarterUnitary V).choose_spec.2.1
  change Uᴴ * M * U = M at hM
  have hcomm : U * M = M * U := by
    have hh := congrArg (fun N : Op V => U * N) hM
    have hh' : M * U = U * M := by
      simpa only [← mul_assoc, hUr, one_mul] using hh
    exact hh'.symm
  have hPc : U * P = P * U :=
    IsGroundProjection.commute hP hUl hcomm
  change (P * (Uᴴ * A * U)).trace = (P * A).trace
  calc
    (P * (Uᴴ * A * U)).trace = ((P * Uᴴ * A) * U).trace := by
      simp only [mul_assoc]
    _ = (U * (P * Uᴴ * A)).trace := Matrix.trace_mul_comm _ _
    _ = ((U * P) * Uᴴ * A).trace := by
      simp only [mul_assoc]
    _ = ((P * U) * Uᴴ * A).trace := by
      rw [hPc]
    _ = (P * A).trace := by
      rw [mul_assoc P U Uᴴ, hUr, mul_one]

private theorem symFiniteQuarter_embed {W V : Type*}
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {f : W → V} (hf : Function.Injective f) (A : Op W) :
    symFiniteQuarter V (embed f A) = embed f (symFiniteQuarter W A) := by
  let E : Op W →⋆ₐ[ℂ] Op V := embedHom ⟨f, hf⟩
  have hE (ax : Axis) (u : W) :
      E (spin ax u) = spin ax (f u) := by
    change embed f (spin ax u) = spin ax (f u)
    calc
      embed f (spin ax u) =
          embed f (embed (fun _ : Unit => u) (oneSite (spinMatrix ax))) :=
        congrArg (embed f) (spin_eq_embed_oneSite ax u)
      _ = embed (fun _ : Unit => f u) (oneSite (spinMatrix ax)) :=
        embed_embed hf (fun _ : Unit => u) (oneSite (spinMatrix ax))
      _ = spin ax (f u) :=
        (spin_eq_embed_oneSite ax (f u)).symm
  change symFiniteQuarter V (E A) = E (symFiniteQuarter W A)
  refine op_induction
    (p := fun B : Op W =>
      symFiniteQuarter V (E B) = E (symFiniteQuarter W B))
    ?_ ?_ ?_ ?_ A
  · intro ax u
    cases ax with
    | X =>
        rw [hE, (symFiniteQuarter_spin V (f u)).1,
          (symFiniteQuarter_spin W u).1, hE]
    | Y =>
        rw [hE, (symFiniteQuarter_spin V (f u)).2.1,
          (symFiniteQuarter_spin W u).2.1, map_neg, hE]
    | Z =>
        rw [hE, (symFiniteQuarter_spin V (f u)).2.2,
          (symFiniteQuarter_spin W u).2.2, hE]
  · intro c
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  · intro B C hB hC
    simp only [map_add, hB, hC]
  · intro B C hB hC
    simp only [map_mul, hB, hC]

private theorem symFiniteQuarter_ofLocal (X : Finset Site) (A : Op X) :
    ofLocal X (symFiniteQuarter X A) = quarterTurn (ofLocal X A) := by
  refine op_induction
    (p := fun B : Op X =>
      ofLocal X (symFiniteQuarter X B) = quarterTurn (ofLocal X B))
    ?_ ?_ ?_ ?_ A
  · intro ax u
    cases ax with
    | X =>
        simpa only [(symFiniteQuarter_spin X u).1, ofLocal_spin] using
          (sym_quarter_spin (u : Site)).1.symm
    | Y =>
        simpa only [(symFiniteQuarter_spin X u).2.1, map_neg, ofLocal_spin] using
          (sym_quarter_spin (u : Site)).2.1.symm
    | Z =>
        simpa only [(symFiniteQuarter_spin X u).2.2, ofLocal_spin] using
          (sym_quarter_spin (u : Site)).2.2.symm
  · intro c
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  · intro B C hB hC
    simp only [map_add, hB, hC]
  · intro B C hB hC
    simp only [map_mul, hB, hC]

/-- A periodic-limit ground state is invariant under a quarter turn of the spins. -/
theorem IsPeriodicLimit.quarterTurn {Δ : ℝ} {ω : State} (hω : IsPeriodicLimit Δ ω)
    (A : LocalAlgebra) : ω (HoneycombXXZ.quarterTurn A) = ω A := by
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  obtain ⟨D, P, hD, hP, hlim⟩ := hω
  have hQ := hlim X (symFiniteQuarter X M)
  rw [symFiniteQuarter_ofLocal] at hQ
  have heq :
      (fun n =>
        (P n * embed (fun x : X => (D n).proj x) (symFiniteQuarter X M)).trace /
          (P n).trace) =ᶠ[atTop]
      (fun n =>
        (P n * embed (fun x : X => (D n).proj x) M).trace / (P n).trace) := by
    filter_upwards [eventually_injOn_proj hD X] with n hn
    have hi := symFiniteQuarter_embed hn M
    rw [← hi, symFiniteQuarter_trace (hP n)
      (symFiniteQuarter_hamiltonian (D n) Δ)]
  exact tendsto_nhds_unique hQ ((hlim X M).congr' heq.symm)

private theorem sym_cells_pos (D : PeriodicDomain) : 0 < D.cells.card := by
  obtain ⟨c, ⟨hc, _⟩, _⟩ := D.existsUnique 0
  exact Finset.card_pos.mpr ⟨c, hc⟩

private def symCellEquivTorus (D : PeriodicDomain) : D.cells ≃ D.Torus :=
  Equiv.ofBijective (fun c : D.cells => (QuotientAddGroup.mk (c : Cell) : D.Torus))
    ⟨by
      intro c₁ c₂ h
      rw [QuotientAddGroup.eq] at h
      obtain ⟨c, _, hc⟩ := D.existsUnique (c₂ : Cell)
      have h1 : (c₁ : Cell) = c :=
        hc c₁.1 ⟨c₁.2, by simpa [sub_eq_neg_add] using h⟩
      have h2 : (c₂ : Cell) = c :=
        hc c₂.1 ⟨c₂.2, by rw [sub_self]; exact D.periods.zero_mem⟩
      exact Subtype.ext (h1.trans h2.symm),
    by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        obtain ⟨c, ⟨hc, hx⟩, _⟩ := D.existsUnique x
        refine ⟨⟨c, hc⟩, ?_⟩
        rw [QuotientAddGroup.eq]
        simpa [sub_eq_neg_add] using hx⟩

private theorem sym_torus_card (D : PeriodicDomain) :
    Fintype.card D.Torus = D.cells.card := by
  simpa using (Fintype.card_congr (symCellEquivTorus D)).symm

private def symTorusBond (D : PeriodicDomain) (Δ : ℝ) (q : D.Torus)
    (α : Fin 3) : Op (SiteOf D.Torus) :=
  bondTerm Δ (q, false) (q + QuotientAddGroup.mk (step α), true)

private theorem sym_embed_shift_bond (D : PeriodicDomain) (Δ : ℝ) (d : Cell)
    (α : Fin 3) :
    embed (D.shiftTorus d) (symTorusBond D Δ 0 α) =
      symTorusBond D Δ (QuotientAddGroup.mk d) α := by
  unfold symTorusBond
  rw [embed_bondTerm_of_injective Δ (D.shiftTorus d).injective]
  simp only [PeriodicDomain.shiftTorus_apply, zero_add]
  rw [add_comm (QuotientAddGroup.mk (step α) : D.Torus)
    (QuotientAddGroup.mk d)]

private theorem sym_trace_bond (D : PeriodicDomain) (Δ : ℝ)
    (P : Op (SiteOf D.Torus)) (hP : IsGroundProjection (D.hamiltonian Δ) P)
    (q : D.Torus) (α : Fin 3) :
    (P * symTorusBond D Δ q α).trace =
      (P * symTorusBond D Δ 0 α).trace := by
  induction q using QuotientAddGroup.induction_on with
  | H d =>
    have hfix : embed (D.shiftTorus d) P = P :=
      (hP.embed_equiv (D.shiftTorus d)
        (D.embed_shiftTorus_hamiltonian Δ d)).unique hP
    calc
      (P * symTorusBond D Δ (QuotientAddGroup.mk d) α).trace =
          (embed (D.shiftTorus d) (P * symTorusBond D Δ 0 α)).trace := by
        rw [embed_mul (D.shiftTorus d).injective, hfix,
          sym_embed_shift_bond D Δ d α]
      _ = (P * symTorusBond D Δ 0 α).trace :=
        trace_embed_equiv (D.shiftTorus d) _

private theorem sym_normalized_trace_bond_sum (D : PeriodicDomain) (Δ : ℝ)
    (P : Op (SiteOf D.Torus)) (hP : IsGroundProjection (D.hamiltonian Δ) P) :
    (∑ α : Fin 3, (P * symTorusBond D Δ 0 α).trace / P.trace) =
      (groundEnergy (D.hamiltonian Δ) : ℂ) / (D.cells.card : ℂ) := by
  have htr : P.trace ≠ 0 := by
    intro hz
    have hp := (IsGroundProjection.trace_pos (D.hamiltonian_isHermitian Δ) hP).1
    simpa [hz] using hp
  have hN : (D.cells.card : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (sym_cells_pos D))
  have hsum :
      (P * D.hamiltonian Δ).trace =
        (D.cells.card : ℂ) * (∑ α : Fin 3, (P * symTorusBond D Δ 0 α).trace) := by
    change
      (P * ∑ q : D.Torus, ∑ α : Fin 3, symTorusBond D Δ q α).trace = _
    simp only [Finset.mul_sum, Matrix.trace_sum]
    simp_rw [sym_trace_bond D Δ P hP]
    simp [nsmul_eq_mul, sym_torus_card, Finset.mul_sum]
  have htrace :
      (P * D.hamiltonian Δ).trace =
        (groundEnergy (D.hamiltonian Δ) : ℂ) * P.trace := by
    rw [IsGroundProjection.mul_eq' (D.hamiltonian_isHermitian Δ) hP]
    simp [smul_eq_mul]
  rw [← Finset.sum_div]
  apply (div_eq_div_iff htr hN).2
  calc
    (∑ α : Fin 3, (P * symTorusBond D Δ 0 α).trace) * (D.cells.card : ℂ) =
        (D.cells.card : ℂ) * (∑ α : Fin 3, (P * symTorusBond D Δ 0 α).trace) :=
      mul_comm _ _
    _ = (groundEnergy (D.hamiltonian Δ) : ℂ) * P.trace :=
      hsum.symm.trans htrace

private def symBondSites (b : Cell × Fin 3) : Finset Site :=
  {(b.1, false), (b.1 + step b.2, true)}

private def symBondMatrix (Δ : ℝ) (b : Cell × Fin 3) : Op (symBondSites b) :=
  bondTerm Δ
    ⟨(b.1, false), by simp [symBondSites]⟩
    ⟨(b.1 + step b.2, true), by simp [symBondSites]⟩

private theorem sym_ofLocal_bondMatrix (Δ : ℝ) (b : Cell × Fin 3) :
    ofLocal (symBondSites b) (symBondMatrix Δ b) = bondAt Δ b := by
  simp only [symBondMatrix, bondTerm, bondAt, map_add, map_mul, map_smul, ofLocal_spin]

private theorem sym_embed_bondMatrix_zero (D : PeriodicDomain) (Δ : ℝ) (α : Fin 3)
    (hinj : Function.Injective
      (fun x : symBondSites ((0 : Cell), α) => D.proj x)) :
    embed (fun x : symBondSites ((0 : Cell), α) => D.proj x)
        (symBondMatrix Δ ((0 : Cell), α)) =
      symTorusBond D Δ 0 α := by
  unfold symBondMatrix
  rw [embed_bondTerm_of_injective Δ hinj]
  simp [symTorusBond, PeriodicDomain.proj]

private theorem sym_torus_density_tendsto {Δ ε₀ : ℝ}
    (hε : IsGroundEnergyDensity Δ ε₀) {D : ℕ → PeriodicDomain}
    (hD : IsFolner (fun n => (D n).cells)) :
    Tendsto
      (fun n => groundEnergy ((D n).hamiltonian Δ) / ((D n).cells.card : ℝ))
      atTop (𝓝 (2 * ε₀)) := by
  let B : ℝ := (2 + |Δ|) / 4
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hzero : BondBounded (fun _ : Site => (0 : ℝ)) 0 := by
    intro c α
    simp
  have htor (D : PeriodicDomain) :
      |groundEnergy (D.hamiltonian Δ) - openEnergy Δ .X (fun _ => 0) D.cells| ≤
        B * (leavingBonds D.cells).card := by
    have ht :=
      abs_torusEnergy_sub_openEnergy_le (Δ := Δ) (a := Comp.X)
        D (fun _ => 0) hzero
    simpa [B, bondBound, torusHamiltonian, PeriodicDomain.hamiltonian,
      fieldBondTerm] using ht
  have hopen (D : PeriodicDomain) :
      |2 * (D.cells.card : ℝ) * ε₀ - openEnergy Δ .X (fun _ => 0) D.cells| ≤
        B * (leavingBonds D.cells).card := by
    have ht :=
      abs_energyDensity_sub_openEnergy_le hzero
        (show IsEnergyDensity Δ .X (fun _ => 0) ε₀ from hε)
        D (by intro d hd c s; rfl)
    simpa [B, bondBound] using ht
  have herr (D : PeriodicDomain) :
      |groundEnergy (D.hamiltonian Δ) - 2 * (D.cells.card : ℝ) * ε₀| ≤
        2 * B * (leavingBonds D.cells).card := by
    obtain ⟨ht1, ht2⟩ := abs_le.mp (htor D)
    obtain ⟨ho1, ho2⟩ := abs_le.mp (hopen D)
    apply abs_le.mpr
    constructor <;> nlinarith only [ht1, ht2, ho1, ho2]
  have hbound (D : PeriodicDomain) :
      |groundEnergy (D.hamiltonian Δ) / (D.cells.card : ℝ) - 2 * ε₀| ≤
        (6 * B) * ((boundaryCells D.cells).card : ℝ) / (D.cells.card : ℝ) := by
    have hN : 0 < (D.cells.card : ℝ) := by
      exact_mod_cast (sym_cells_pos D)
    have hL :
        ((leavingBonds D.cells).card : ℝ) ≤
          3 * ((boundaryCells D.cells).card : ℝ) := by
      exact_mod_cast (card_leavingBonds_le D.cells)
    have hdiff :
        groundEnergy (D.hamiltonian Δ) / (D.cells.card : ℝ) - 2 * ε₀ =
          (groundEnergy (D.hamiltonian Δ) - 2 * (D.cells.card : ℝ) * ε₀) /
            (D.cells.card : ℝ) := by
      field_simp [ne_of_gt hN] <;> ring
    rw [hdiff, abs_div, abs_of_pos hN]
    apply (div_le_div_iff_of_pos_right hN).2
    have hgeom :=
      mul_le_mul_of_nonneg_left hL (show 0 ≤ 2 * B by positivity)
    exact (herr D).trans (by nlinarith only [hgeom])
  have hupper :
      Tendsto
        (fun n =>
          (6 * B) * ((boundaryCells (D n).cells).card : ℝ) /
            ((D n).cells.card : ℝ))
        atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hD.2.const_mul (6 * B)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hev := (tendsto_order.mp hupper).2 δ hδ
  filter_upwards [hev] with n hn
  rw [Real.dist_eq]
  exact (hbound (D n)).trans_lt hn

/-- The mean energy of a periodic-limit ground state: the three bonds of a cell have together the
energy `2 ε₀`. -/
theorem IsPeriodicLimit.sum_bondAt {Δ : ℝ} {ω : State} (hω : IsPeriodicLimit Δ ω) {ε₀ : ℝ}
    (hε : IsGroundEnergyDensity Δ ε₀) (c : Cell) :
    ∑ α : Fin 3, ω (bondAt Δ (c, α)) = ((2 * ε₀ : ℝ) : ℂ) := by
  have htranslate (d : Cell) (A : LocalAlgebra) :
      ω (LocalAlgebra.translate d A) = ω A :=
    IsPeriodicLimit.translate hω d A
  obtain ⟨D, P, hD, hP, hlim⟩ := hω
  let f : ℕ → Fin 3 → ℂ := fun n α =>
    (P n *
      embed (fun x : symBondSites ((0 : Cell), α) => (D n).proj x)
        (symBondMatrix Δ ((0 : Cell), α))).trace / (P n).trace
  have hf (α : Fin 3) :
      Tendsto (fun n => f n α) atTop (𝓝 (ω (bondAt Δ ((0 : Cell), α)))) := by
    simpa only [f, sym_ofLocal_bondMatrix] using
      hlim (symBondSites ((0 : Cell), α)) (symBondMatrix Δ ((0 : Cell), α))
  have hs :
      Tendsto (fun n => ∑ α : Fin 3, f n α) atTop
        (𝓝 (∑ α : Fin 3, ω (bondAt Δ ((0 : Cell), α)))) :=
    tendsto_finset_sum _ (fun α _ => hf α)
  have hinjEach (α : Fin 3) :
      ∀ᶠ n in atTop,
        Function.Injective
          (fun x : symBondSites ((0 : Cell), α) => (D n).proj x) :=
    eventually_injOn_proj hD (symBondSites ((0 : Cell), α))
  have hinj :
      ∀ᶠ n in atTop, ∀ α : Fin 3,
        Function.Injective
          (fun x : symBondSites ((0 : Cell), α) => (D n).proj x) := by
    filter_upwards [hinjEach 0, hinjEach 1, hinjEach 2] with n h0 h1 h2
    intro α
    fin_cases α <;> assumption
  have hevent :
      (fun n => ∑ α : Fin 3, f n α) =ᶠ[atTop]
        (fun n =>
          ((groundEnergy ((D n).hamiltonian Δ) /
            ((D n).cells.card : ℝ) : ℝ) : ℂ)) := by
    filter_upwards [hinj] with n hn
    calc
      (∑ α : Fin 3, f n α) =
          ∑ α : Fin 3,
            (P n * symTorusBond (D n) Δ 0 α).trace / (P n).trace := by
        apply Finset.sum_congr rfl
        intro α _
        dsimp only [f]
        rw [sym_embed_bondMatrix_zero (D n) Δ α (hn α)]
      _ = (groundEnergy ((D n).hamiltonian Δ) : ℂ) /
          ((D n).cells.card : ℂ) :=
        sym_normalized_trace_bond_sum (D n) Δ (P n) (hP n)
      _ = ((groundEnergy ((D n).hamiltonian Δ) /
          ((D n).cells.card : ℝ) : ℝ) : ℂ) := by
        push_cast <;> rfl
  have hc :
      Tendsto
        (fun n =>
          ((groundEnergy ((D n).hamiltonian Δ) /
            ((D n).cells.card : ℝ) : ℝ) : ℂ))
        atTop (𝓝 ((2 * ε₀ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (2 * ε₀)).comp
      (sym_torus_density_tendsto hε hD)
  have hzero :
      (∑ α : Fin 3, ω (bondAt Δ ((0 : Cell), α))) = ((2 * ε₀ : ℝ) : ℂ) :=
    tendsto_nhds_unique hs (hc.congr' hevent.symm)
  calc
    (∑ α : Fin 3, ω (bondAt Δ (c, α))) =
        ∑ α : Fin 3, ω (bondAt Δ ((0 : Cell), α)) := by
      apply Finset.sum_congr rfl
      intro α _
      simpa only [translate_bondAt, zero_add] using
        htranslate c (bondAt Δ ((0 : Cell), α))
    _ = ((2 * ε₀ : ℝ) : ℂ) := hzero

private theorem sym_quarter_relabel {g : Site → Site}
    (hg : Function.Injective g) (A : LocalAlgebra) :
    quarterTurn (relabel g A) = relabel g (quarterTurn A) := by
  have h :
      quarterTurn.comp (relabel g) = (relabel g).comp quarterTurn := by
    apply starAlgHom_ext
    intro ax u
    change quarterTurn (relabel g (spinAt ax u)) =
      relabel g (quarterTurn (spinAt ax u))
    cases ax with
    | X =>
        rw [relabel_spinAt hg, (sym_quarter_spin (g u)).1,
          (sym_quarter_spin u).1, relabel_spinAt hg]
    | Y =>
        rw [relabel_spinAt hg, (sym_quarter_spin (g u)).2.1,
          (sym_quarter_spin u).2.1, map_neg, relabel_spinAt hg]
    | Z =>
        rw [relabel_spinAt hg, (sym_quarter_spin (g u)).2.2,
          (sym_quarter_spin u).2.2, relabel_spinAt hg]
  exact congrArg (fun T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra => T A) h

/-! ## Pullbacks and finite averages of states -/

private def symPullState (ω : State)
    (T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra) : State where
  toLinearMap := ω.toLinearMap.comp T.toAlgHom.toLinearMap
  map_one := by
    change ω (T 1) = 1
    rw [map_one]
    exact ω.map_one
  nonneg A := by
    change 0 ≤ ω (T (star A * A))
    rw [map_mul, map_star]
    exact ω.nonneg (T A)

private theorem symPullState_apply (ω : State)
    (T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra) (A : LocalAlgebra) :
    symPullState ω T A = ω (T A) :=
  rfl

private def symAverageWeight (ι : Type*) [Fintype ι] : ℝ :=
  (Fintype.card ι : ℝ)⁻¹

private theorem symAverageWeight_nonneg (ι : Type*) [Fintype ι] :
    0 ≤ symAverageWeight ι := by
  exact inv_nonneg.mpr (Nat.cast_nonneg _)

private theorem symAverageWeight_card (ι : Type*) [Fintype ι] [Nonempty ι] :
    symAverageWeight ι * (Fintype.card ι : ℝ) = 1 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card ι ≠ 0 from Fintype.card_ne_zero)
  exact inv_mul_cancel₀ hN

private theorem sym_weighted_nonneg {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ (symAverageWeight ι : ℂ) * ∑ i, z i := by
  have hs : 0 ≤ ∑ i, z i :=
    Finset.sum_nonneg (fun i _ => hz i)
  obtain ⟨hr, hi⟩ := RCLike.nonneg_iff.mp hs
  change 0 ≤ (∑ i, z i).re at hr
  change (∑ i, z i).im = 0 at hi
  apply RCLike.nonneg_iff.mpr
  constructor
  · change 0 ≤ ((symAverageWeight ι : ℂ) * ∑ i, z i).re
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using
      mul_nonneg (symAverageWeight_nonneg ι) hr
  · change ((symAverageWeight ι : ℂ) * ∑ i, z i).im = 0
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      hi, mul_zero, zero_mul, add_zero]

private def symStateAverage {ι : Type*} [Fintype ι] [Nonempty ι]
    (ρ : ι → State) : State where
  toLinearMap :=
    { toFun := fun A => (symAverageWeight ι : ℂ) * ∑ i, ρ i A
      map_add' := by
        intro A B
        change
          (symAverageWeight ι : ℂ) * ∑ i, (ρ i).toLinearMap (A + B) =
            (symAverageWeight ι : ℂ) * (∑ i, ρ i A) +
              (symAverageWeight ι : ℂ) * (∑ i, ρ i B)
        simp only [map_add, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro c A
        change
          (symAverageWeight ι : ℂ) * ∑ i, (ρ i).toLinearMap (c • A) =
            c • ((symAverageWeight ι : ℂ) * ∑ i, ρ i A)
        simp only [map_smul, smul_eq_mul, ← Finset.mul_sum]
        ring }
  map_one := by
    change (symAverageWeight ι : ℂ) * ∑ i, ρ i 1 = 1
    have h1 (i : ι) : ρ i 1 = 1 := (ρ i).map_one
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast (symAverageWeight_card ι)
  nonneg A := by
    change
      0 ≤ (symAverageWeight ι : ℂ) * ∑ i, ρ i (star A * A)
    exact sym_weighted_nonneg _ (fun i => (ρ i).nonneg A)

private theorem symStateAverage_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (ρ : ι → State) (A : LocalAlgebra) :
    symStateAverage ρ A = (symAverageWeight ι : ℂ) * ∑ i, ρ i A :=
  rfl

private theorem sym_re_sum {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    (∑ i ∈ s, z i).re = ∑ i ∈ s, (z i).re := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Complex.add_re, ih]

private theorem symStateAverage_re {ι : Type*} [Fintype ι] [Nonempty ι]
    (ρ : ι → State) (A : LocalAlgebra) :
    (symStateAverage ρ A).re = symAverageWeight ι * ∑ i, (ρ i A).re := by
  simp only [symStateAverage_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sym_re_sum]

private theorem symStateAverage_infrared {ι : Type*} [Fintype ι] [Nonempty ι]
    {Δ : ℝ} {a : Comp} (ρ : ι → State)
    (hρ : ∀ i, IsInfraredState Δ a (ρ i)) :
    IsInfraredState Δ a (symStateAverage ρ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A
    have hz (i : ι) : ρ i (commutatorH Δ A) = 0 :=
      (hρ i).stationary A
    simp only [symStateAverage_apply, hz, Finset.sum_const_zero, mul_zero]
  · intro A
    change
      0 ≤ (symAverageWeight ι : ℂ) *
        ∑ i, ρ i (star A * commutatorH Δ A)
    exact sym_weighted_nonneg _ (fun i => (hρ i).nonneg A)
  · intro d A
    change
      (symAverageWeight ι : ℂ) * ∑ i, ρ i (LocalAlgebra.translate d A) =
        (symAverageWeight ι : ℂ) * ∑ i, ρ i A
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (hρ i).translate d A
  · intro A
    change
      (symAverageWeight ι : ℂ) * ∑ i, ρ i (LocalAlgebra.conjugate A) =
        (starRingEnd ℂ) ((symAverageWeight ι : ℂ) * ∑ i, ρ i A)
    rw [map_mul, map_sum]
    have hw :
        (starRingEnd ℂ) (symAverageWeight ι : ℂ) =
          (symAverageWeight ι : ℂ) := by
      simp
    rw [hw]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (hρ i).conjugate A
  · intro h hh B
    let X : ι → ℝ := fun i => (ρ i (star B * commutatorH Δ B)).re
    let Y : ι → ℝ := fun i => (ρ i (fieldObservable a h * B)).re
    let t : ℝ := 2 * a.coupling Δ
    let C : ℝ := a.coupling Δ / 2 * fieldEnergy h
    have hsum : 0 ≤ ∑ i, (X i - t * Y i + C) := by
      apply Finset.sum_nonneg
      intro i _
      exact (hρ i).kraus h hh B
    rw [symStateAverage_re, symStateAverage_re]
    change
      0 ≤ symAverageWeight ι * (∑ i, X i) -
        t * (symAverageWeight ι * ∑ i, Y i) + C
    calc
      0 ≤ symAverageWeight ι * ∑ i, (X i - t * Y i + C) :=
        mul_nonneg (symAverageWeight_nonneg ι) hsum
      _ = symAverageWeight ι * (∑ i, X i) -
          t * (symAverageWeight ι * ∑ i, Y i) + C := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc
          _ = symAverageWeight ι * (∑ i, X i) -
              t * (symAverageWeight ι * ∑ i, Y i) +
                (symAverageWeight ι * (Fintype.card ι : ℝ)) * C := by
            ring
          _ = _ := by
            rw [symAverageWeight_card ι, one_mul]

/-! ## Translation covariance of the twelve site maps -/

private def SymShiftCovariant (g : Site → Site) : Prop :=
  ∀ d : Cell, ∃ e : Cell, ∀ u : Site,
    g (u.1 + d, u.2) = ((g u).1 + e, (g u).2)

private theorem symShiftCovariant_id : SymShiftCovariant id := by
  intro d
  exact ⟨d, fun _ => rfl⟩

private theorem symShiftCovariant_comp {g g' : Site → Site}
    (hg : SymShiftCovariant g) (hg' : SymShiftCovariant g') :
    SymShiftCovariant (g ∘ g') := by
  intro d
  obtain ⟨e, he⟩ := hg' d
  obtain ⟨k, hk⟩ := hg e
  refine ⟨k, ?_⟩
  intro u
  change
    g (g' (u.1 + d, u.2)) =
      ((g (g' u)).1 + k, (g (g' u)).2)
  rw [he u, hk (g' u)]

private theorem symShiftCovariant_rotate : SymShiftCovariant rotateSite := by
  rintro ⟨di, dj⟩
  refine ⟨(-di - dj, di), ?_⟩
  rintro ⟨⟨i, j⟩, s⟩
  cases s <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    simp [rotateSite] <;> ring

private theorem symShiftCovariant_reflect : SymShiftCovariant reflectSite := by
  intro d
  exact ⟨(d.2, d.1), fun _ => rfl⟩

private theorem symShiftCovariant_invert : SymShiftCovariant invertSite := by
  intro d
  refine ⟨-d, ?_⟩
  intro u
  apply Prod.ext
  · change -(u.1 + d) = -u.1 + -d
    exact neg_add _ _
  · rfl

private theorem sym_relabel_translate {g : Site → Site}
    (hinj : Function.Injective g) (hg : SymShiftCovariant g) (d : Cell) :
    ∃ e : Cell, ∀ A : LocalAlgebra,
      relabel g (LocalAlgebra.translate d A) =
        LocalAlgebra.translate e (relabel g A) := by
  obtain ⟨e, he⟩ := hg d
  refine ⟨e, ?_⟩
  have hhom :
      (relabel g).comp (LocalAlgebra.translate d) =
        (LocalAlgebra.translate e).comp (relabel g) := by
    apply starAlgHom_ext
    intro ax u
    change
      relabel g (LocalAlgebra.translate d (spinAt ax u)) =
        LocalAlgebra.translate e (relabel g (spinAt ax u))
    rw [translate_spinAt, relabel_spinAt hinj,
      relabel_spinAt hinj, translate_spinAt]
    exact congrArg (spinAt ax) (he u)
  intro A
  exact congrArg (fun T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra => T A) hhom

private theorem symPullState_infrared {Δ : ℝ} {a : Comp} {ω : State}
    (hinf : IsInfraredState Δ a ω) {g : Site → Site}
    (hg : IsLatticeSymmetry g) (hcov : SymShiftCovariant g) :
    IsInfraredState Δ a (symPullState ω (relabel g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A
    change ω (relabel g (commutatorH Δ A)) = 0
    rw [relabel_commutatorH hg]
    exact hinf.stationary (relabel g A)
  · intro A
    change 0 ≤ ω (relabel g (star A * commutatorH Δ A))
    rw [map_mul, map_star, relabel_commutatorH hg]
    exact hinf.nonneg (relabel g A)
  · intro d A
    change
      ω (relabel g (LocalAlgebra.translate d A)) = ω (relabel g A)
    obtain ⟨e, he⟩ := sym_relabel_translate hg.bijective.1 hcov d
    rw [he A]
    exact hinf.translate e (relabel g A)
  · intro A
    change
      ω (relabel g (LocalAlgebra.conjugate A)) =
        (starRingEnd ℂ) (ω (relabel g A))
    rw [relabel_conjugate hg.bijective.1]
    exact hinf.conjugate (relabel g A)
  · intro h hh B
    obtain ⟨h', hh', hF, hE⟩ := relabel_fieldObservable hg a hh
    change
      0 ≤ (ω (relabel g (star B * commutatorH Δ B))).re -
        2 * a.coupling Δ *
          (ω (relabel g (fieldObservable a h * B))).re +
        a.coupling Δ / 2 * fieldEnergy h
    rw [map_mul (relabel g), map_star (relabel g),
      relabel_commutatorH hg, map_mul (relabel g), hF, ← hE]
    exact hinf.kraus h' hh' (relabel g B)

private def symRotationMap : ℕ → Site → Site
  | 0 => id
  | n + 1 => rotateSite ∘ symRotationMap n

private theorem symRotationMap_symmetry (n : ℕ) :
    IsLatticeSymmetry (symRotationMap n) := by
  induction n with
  | zero =>
      exact isLatticeSymmetry_id
  | succ n ih =>
      exact isLatticeSymmetry_rotateSite.comp ih

private theorem symRotationMap_covariant (n : ℕ) :
    SymShiftCovariant (symRotationMap n) := by
  induction n with
  | zero =>
      exact symShiftCovariant_id
  | succ n ih =>
      exact symShiftCovariant_comp symShiftCovariant_rotate ih

private def symPointMap (p : Fin 3 × Bool × Bool) : Site → Site :=
  (if p.2.2 then invertSite else id) ∘
    ((if p.2.1 then reflectSite else id) ∘ symRotationMap p.1.val)

private theorem symPointMap_symmetry (p : Fin 3 × Bool × Bool) :
    IsLatticeSymmetry (symPointMap p) := by
  unfold symPointMap
  refine IsLatticeSymmetry.comp ?_ (IsLatticeSymmetry.comp ?_ ?_)
  · split
    · exact isLatticeSymmetry_invertSite
    · exact isLatticeSymmetry_id
  · split
    · exact isLatticeSymmetry_reflectSite
    · exact isLatticeSymmetry_id
  · exact symRotationMap_symmetry p.1.val

private theorem symPointMap_covariant (p : Fin 3 × Bool × Bool) :
    SymShiftCovariant (symPointMap p) := by
  unfold symPointMap
  refine symShiftCovariant_comp ?_ (symShiftCovariant_comp ?_ ?_)
  · split
    · exact symShiftCovariant_invert
    · exact symShiftCovariant_id
  · split
    · exact symShiftCovariant_reflect
    · exact symShiftCovariant_id
  · exact symRotationMap_covariant p.1.val

/-- The explicit uniform average over the twelve point maps. -/
private def symPointAverage (ω : State) : State :=
  symStateAverage
    (fun p : Fin 3 × Bool × Bool => symPullState ω (relabel (symPointMap p)))

private theorem symPointAverage_infrared {Δ : ℝ} {a : Comp} {ω : State}
    (hinf : IsInfraredState Δ a ω) :
    IsInfraredState Δ a (symPointAverage ω) := by
  apply symStateAverage_infrared
  intro p
  exact symPullState_infrared hinf
    (symPointMap_symmetry p) (symPointMap_covariant p)

private theorem symPointAverage_quarter {Δ : ℝ} {ω : State}
    (hω : IsPeriodicLimit Δ ω) (A : LocalAlgebra) :
    symPointAverage ω (quarterTurn A) = symPointAverage ω A := by
  change
    (symAverageWeight (Fin 3 × Bool × Bool) : ℂ) *
        (∑ p : Fin 3 × Bool × Bool, ω (relabel (symPointMap p) (quarterTurn A))) =
      (symAverageWeight (Fin 3 × Bool × Bool) : ℂ) *
        (∑ p : Fin 3 × Bool × Bool, ω (relabel (symPointMap p) A))
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [← sym_quarter_relabel (symPointMap_symmetry p).bijective.1]
  exact hω.quarterTurn (relabel (symPointMap p) A)

/-! ## Reindexing the twelve point maps -/

private def symRotateIndex (p : Fin 3 × Bool × Bool) : Fin 3 × Bool × Bool :=
  (![1, 2, 0] p.1, p.2)

private def symReflectIndex (p : Fin 3 × Bool × Bool) : Fin 3 × Bool × Bool :=
  (![0, 2, 1] p.1, !p.2.1, p.2.2)

private def symInvertIndex (p : Fin 3 × Bool × Bool) : Fin 3 × Bool × Bool :=
  (p.1, p.2.1, !p.2.2)

private def symInvertShift (p : Fin 3 × Bool × Bool) : Cell :=
  let d : Cell := ![(0, 0), (-1, 0), (0, -1)] p.1
  let e : Cell := if p.2.1 then (d.2, d.1) else d
  if p.2.2 then -e else e

private theorem symPointAverage_invariant {Δ : ℝ} {ω : State}
    (hω : IsPeriodicLimit Δ ω) (γ : Site → Site)
    (hγ : Function.Injective γ)
    (σ : (Fin 3 × Bool × Bool) → (Fin 3 × Bool × Bool))
    (hσ : Function.Bijective σ)
    (d : (Fin 3 × Bool × Bool) → Cell)
    (hgeom : ∀ p u,
      symPointMap p (γ u) =
        ((symPointMap (σ p) u).1 + d p, (symPointMap (σ p) u).2))
    (A : LocalAlgebra) :
    symPointAverage ω (relabel γ A) = symPointAverage ω A := by
  have hterm (p : Fin 3 × Bool × Bool) :
      ω (relabel (symPointMap p) (relabel γ A)) =
        ω (relabel (symPointMap (σ p)) A) := by
    have hhom :
        (relabel (symPointMap p)).comp (relabel γ) =
          (LocalAlgebra.translate (d p)).comp (relabel (symPointMap (σ p))) := by
      apply starAlgHom_ext
      intro ax u
      change
        relabel (symPointMap p) (relabel γ (spinAt ax u)) =
          LocalAlgebra.translate (d p)
            (relabel (symPointMap (σ p)) (spinAt ax u))
      rw [relabel_spinAt hγ,
        relabel_spinAt (symPointMap_symmetry p).bijective.1,
        relabel_spinAt (symPointMap_symmetry (σ p)).bijective.1,
        translate_spinAt]
      exact congrArg (spinAt ax) (hgeom p u)
    have hA :
        relabel (symPointMap p) (relabel γ A) =
          LocalAlgebra.translate (d p) (relabel (symPointMap (σ p)) A) :=
      congrArg (fun T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra => T A) hhom
    rw [hA]
    exact hω.translate (d p) (relabel (symPointMap (σ p)) A)
  change
    (symAverageWeight (Fin 3 × Bool × Bool) : ℂ) *
        (∑ p : Fin 3 × Bool × Bool, ω (relabel (symPointMap p) (relabel γ A))) =
      (symAverageWeight (Fin 3 × Bool × Bool) : ℂ) *
        (∑ p : Fin 3 × Bool × Bool, ω (relabel (symPointMap p) A))
  congr 1
  calc
    (∑ p : Fin 3 × Bool × Bool, ω (relabel (symPointMap p) (relabel γ A))) =
        ∑ p : Fin 3 × Bool × Bool, ω (relabel (symPointMap (σ p)) A) := by
      apply Finset.sum_congr rfl
      intro p _
      exact hterm p
    _ = ∑ p : Fin 3 × Bool × Bool, ω (relabel (symPointMap p) A) := by
      refine Finset.sum_bij (fun p _ => σ p) ?_ ?_ ?_ ?_
      · intro p _
        exact Finset.mem_univ _
      · intro p _ q _ hpq
        exact hσ.1 hpq
      · intro q _
        obtain ⟨p, hp⟩ := hσ.2 q
        exact ⟨p, Finset.mem_univ _, hp⟩
      · intro p _
        rfl

private theorem symPointAverage_rotate {Δ : ℝ} {ω : State}
    (hω : IsPeriodicLimit Δ ω) (A : LocalAlgebra) :
    symPointAverage ω (relabel rotateSite A) = symPointAverage ω A := by
  refine symPointAverage_invariant hω rotateSite
    isLatticeSymmetry_rotateSite.bijective.1
    symRotateIndex (by decide) (fun _ => 0) ?_ A
  rintro ⟨r, e, i⟩ ⟨⟨x, y⟩, s⟩
  fin_cases r <;> cases e <;> cases i <;> cases s <;>
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    norm_num [symPointMap, symRotationMap, symRotateIndex,
      rotateSite, reflectSite, invertSite, Function.comp_def] <;> omega

private theorem symPointAverage_reflect {Δ : ℝ} {ω : State}
    (hω : IsPeriodicLimit Δ ω) (A : LocalAlgebra) :
    symPointAverage ω (relabel reflectSite A) = symPointAverage ω A := by
  refine symPointAverage_invariant hω reflectSite
    isLatticeSymmetry_reflectSite.bijective.1
    symReflectIndex (by decide) (fun _ => 0) ?_ A
  rintro ⟨r, e, i⟩ ⟨⟨x, y⟩, s⟩
  fin_cases r <;> cases e <;> cases i <;> cases s <;>
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    norm_num [symPointMap, symRotationMap, symReflectIndex,
      rotateSite, reflectSite, invertSite, Function.comp_def] <;> omega

private theorem symPointAverage_invert {Δ : ℝ} {ω : State}
    (hω : IsPeriodicLimit Δ ω) (A : LocalAlgebra) :
    symPointAverage ω (relabel invertSite A) = symPointAverage ω A := by
  refine symPointAverage_invariant hω invertSite
    isLatticeSymmetry_invertSite.bijective.1
    symInvertIndex (by decide) symInvertShift ?_ A
  rintro ⟨r, e, i⟩ ⟨⟨x, y⟩, s⟩
  fin_cases r <;> cases e <;> cases i <;> cases s <;>
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    norm_num [symPointMap, symRotationMap, symInvertIndex, symInvertShift,
      rotateSite, reflectSite, invertSite, Function.comp_def] <;> omega

/-! ## Bond directions and the energy of the average -/

/-- Rotation adds its index modulo three; reflection exchanges directions one and two.
Inversion reverses the endpoints but preserves the direction index. -/
private def symPointDirection (p : Fin 3 × Bool × Bool) (α : Fin 3) : Fin 3 :=
  if p.2.1 then ![0, 2, 1] (p.1 + α) else p.1 + α

private theorem symPointMap_bond (p : Fin 3 × Bool × Bool) (c : Cell) (α : Fin 3) :
    ∃ d : Cell,
      (symPointMap p (c, false) = (d, false) ∧
        symPointMap p (c + step α, true) =
          (d + step (symPointDirection p α), true)) ∨
      (symPointMap p (c, false) =
          (d + step (symPointDirection p α), true) ∧
        symPointMap p (c + step α, true) = (d, false)) := by
  rcases p with ⟨r, e, i⟩
  rcases c with ⟨x, y⟩
  cases i with
  | false =>
      refine ⟨(symPointMap (r, e, false) ((x, y), false)).1,
        Or.inl ⟨?_, ?_⟩⟩
      all_goals
        fin_cases r <;> fin_cases α <;> cases e <;>
          refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
          norm_num [symPointMap, symPointDirection, symRotationMap,
            rotateSite, reflectSite, invertSite, Function.comp_def, step] <;> omega
  | true =>
      refine ⟨(symPointMap (r, e, true) ((x, y) + step α, true)).1,
        Or.inr ⟨?_, ?_⟩⟩
      all_goals
        fin_cases r <;> fin_cases α <;> cases e <;>
          refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
          norm_num [symPointMap, symPointDirection, symRotationMap,
            rotateSite, reflectSite, invertSite, Function.comp_def, step] <;> omega

private theorem sym_relabel_bond_expectation {Δ : ℝ} {ω : State}
    (hω : IsPeriodicLimit Δ ω) {g : Site → Site} (hg : Function.Injective g)
    {c d : Cell} {α β : Fin 3}
    (hbond :
      (g (c, false) = (d, false) ∧
        g (c + step α, true) = (d + step β, true)) ∨
      (g (c, false) = (d + step β, true) ∧
        g (c + step α, true) = (d, false))) :
    ω (relabel g (bondAt Δ (c, α))) =
      ω (bondAt Δ ((0 : Cell), β)) := by
  have hmap : relabel g (bondAt Δ (c, α)) = bondAt Δ (d, β) := by
    rcases hbond with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · simp only [bondAt, map_add, map_mul, map_smul, relabel_spinAt hg, hA, hB]
    · have hne : (d + step β, true) ≠ (d, false) := by
        intro he
        have hf : (true : Bool) = false := congrArg Prod.snd he
        cases hf
      simp only [bondAt, map_add, map_mul, map_smul, relabel_spinAt hg, hA, hB]
      rw [spinAt_commute .X .X hne, spinAt_commute .Y .Y hne,
        spinAt_commute .Z .Z hne]
  rw [hmap]
  simpa only [translate_bondAt, zero_add] using
    hω.translate d (bondAt Δ ((0 : Cell), β))

private theorem symPointDirection_sum (α : Fin 3) (z : Fin 3 → ℂ) :
    (∑ p : Fin 3 × Bool × Bool, z (symPointDirection p α)) =
      4 * ∑ β : Fin 3, z β := by
  fin_cases α <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_succ, symPointDirection] <;> ring

private theorem symPointAverage_energy {Δ : ℝ} {ω : State}
    (hω : IsPeriodicLimit Δ ω) :
    ∀ ε₀ : ℝ, IsGroundEnergyDensity Δ ε₀ → ∀ b,
      symPointAverage ω (bondAt Δ b) = ((2 / 3 * ε₀ : ℝ) : ℂ) := by
  intro ε₀ hε b
  rcases b with ⟨c, α⟩
  have hv (p : Fin 3 × Bool × Bool) :
      ω (relabel (symPointMap p) (bondAt Δ (c, α))) =
        ω (bondAt Δ ((0 : Cell), symPointDirection p α)) := by
    obtain ⟨d, hd⟩ := symPointMap_bond p c α
    exact sym_relabel_bond_expectation hω
      (symPointMap_symmetry p).bijective.1 hd
  change
    (symAverageWeight (Fin 3 × Bool × Bool) : ℂ) *
        (∑ p : Fin 3 × Bool × Bool,
          ω (relabel (symPointMap p) (bondAt Δ (c, α)))) =
      ((2 / 3 * ε₀ : ℝ) : ℂ)
  simp_rw [hv]
  rw [symPointDirection_sum α
    (fun β : Fin 3 => ω (bondAt Δ ((0 : Cell), β)))]
  rw [hω.sum_bondAt hε (0 : Cell)]
  have hw : (symAverageWeight (Fin 3 × Bool × Bool) : ℂ) = (1 / 12 : ℂ) := by
    norm_num [symAverageWeight, Fintype.card_prod]
  rw [hw]
  push_cast
  ring

/-! ## Preservation of the order parameter -/

private def symNeighbour (u : Site) (α : Fin 3) : Site :=
  if u.2 then (u.1 - step α, false) else (u.1 + step α, true)

/-- A map fixing the centre and permuting the neighbours preserves every graph ball. -/
private theorem sym_graphBall_image {g : Site → Site}
    (hzero : g ((0, 0), false) = ((0, 0), false))
    (δ : Fin 3 → Fin 3) (hδ : Function.Surjective δ)
    (hneighbour : ∀ u α, g (symNeighbour u α) = symNeighbour (g u) (δ α))
    (R : ℕ) :
    (graphBall R).image g = graphBall R := by
  classical
  induction R with
  | zero =>
      simpa only [graphBall, Finset.image_singleton] using
        congrArg (fun u : Site => ({u} : Finset Site)) hzero
  | succ R ih =>
      change
        (graphBall R ∪
          (graphBall R).biUnion (fun u => Finset.univ.image (symNeighbour u))).image g =
        graphBall R ∪
          (graphBall R).biUnion (fun u => Finset.univ.image (symNeighbour u))
      ext v
      constructor
      · intro hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        rcases Finset.mem_union.mp hw with hw | hw
        · apply Finset.mem_union.mpr
          left
          rw [← ih]
          exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
        · obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
          obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hwu
          apply Finset.mem_union.mpr
          right
          apply Finset.mem_biUnion.mpr
          refine ⟨g u, ?_, ?_⟩
          · rw [← ih]
            exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
          · exact Finset.mem_image.mpr
              ⟨δ α, Finset.mem_univ _, (hneighbour u α).symm⟩
      · intro hv
        rcases Finset.mem_union.mp hv with hv | hv
        · rw [← ih] at hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_image.mpr
            ⟨u, Finset.mem_union.mpr (Or.inl hu), rfl⟩
        · obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hvu
          rw [← ih] at hu
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨β, hβ⟩ := hδ α
          apply Finset.mem_image.mpr
          refine ⟨symNeighbour w β, ?_, ?_⟩
          · apply Finset.mem_union.mpr
            right
            exact Finset.mem_biUnion.mpr
              ⟨w, hw, Finset.mem_image.mpr ⟨β, Finset.mem_univ _, rfl⟩⟩
          · rw [hneighbour, hβ]

private theorem sym_graphBall_rotate (R : ℕ) :
    (graphBall R).image rotateSite = graphBall R := by
  apply sym_graphBall_image
    (δ := fun α => ![1, 2, 0] α)
    (hδ := by decide)
  · norm_num [rotateSite]
  · rintro ⟨⟨x, y⟩, s⟩ α
    fin_cases α <;> cases s <;>
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
      norm_num [symNeighbour, rotateSite, step] <;> omega

private theorem sym_graphBall_reflect (R : ℕ) :
    (graphBall R).image reflectSite = graphBall R := by
  apply sym_graphBall_image
    (δ := fun α => ![0, 2, 1] α)
    (hδ := by decide)
  · rfl
  · rintro ⟨⟨x, y⟩, s⟩ α
    fin_cases α <;> cases s <;>
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
      norm_num [symNeighbour, reflectSite, step] <;> omega

private theorem sym_relabel_ball_sum {g : Site → Site}
    (hg : Function.Injective g)
    (hsublattice : ∀ u, (g u).2 = u.2)
    (a : Comp) (R : ℕ)
    (hball : (graphBall R).image g = graphBall R) :
    relabel g (∑ u ∈ graphBall R, staggeredAt a u) =
      ∑ u ∈ graphBall R, staggeredAt a u := by
  classical
  rw [map_sum]
  calc
    (∑ u ∈ graphBall R, relabel g (staggeredAt a u)) =
        ∑ u ∈ graphBall R, staggeredAt a (g u) := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [staggeredAt, map_smul, relabel_spinAt hg, hsublattice]
    _ = ∑ u ∈ graphBall R, staggeredAt a u := by
      have hsum :
          (∑ u ∈ (graphBall R).image g, staggeredAt a u) =
            ∑ u ∈ graphBall R, staggeredAt a (g u) := by
        rw [Finset.sum_image]
        intro u _ v _ huv
        exact hg huv
      rw [hball] at hsum
      exact hsum.symm

private def symBallSquare (a : Comp) (R : ℕ) : LocalAlgebra :=
  (∑ u ∈ graphBall R, staggeredAt a u) ^ 2

private theorem sym_relabel_rotate_ballSquare (a : Comp) (R : ℕ) :
    relabel rotateSite (symBallSquare a R) = symBallSquare a R := by
  unfold symBallSquare
  rw [map_pow]
  rw [sym_relabel_ball_sum isLatticeSymmetry_rotateSite.bijective.1
    (by
      rintro ⟨c, s⟩
      cases s <;> simp [rotateSite])
    a R (sym_graphBall_rotate R)]

private theorem sym_relabel_reflect_ballSquare (a : Comp) (R : ℕ) :
    relabel reflectSite (symBallSquare a R) = symBallSquare a R := by
  unfold symBallSquare
  rw [map_pow]
  rw [sym_relabel_ball_sum isLatticeSymmetry_reflectSite.bijective.1
    (fun _ => rfl) a R (sym_graphBall_reflect R)]

private theorem sym_relabel_id (A : LocalAlgebra) :
    relabel id A = A := by
  have hhom : relabel id = StarAlgHom.id ℂ LocalAlgebra := by
    apply starAlgHom_ext
    intro ax u
    exact relabel_spinAt Function.injective_id ax u
  exact congrArg (fun T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra => T A) hhom

private theorem sym_relabel_comp {g g' : Site → Site}
    (hg : Function.Injective g) (hg' : Function.Injective g')
    (A : LocalAlgebra) :
    relabel (g ∘ g') A = relabel g (relabel g' A) := by
  have hhom : relabel (g ∘ g') = (relabel g).comp (relabel g') := by
    apply starAlgHom_ext
    intro ax u
    change relabel (g ∘ g') (spinAt ax u) =
      relabel g (relabel g' (spinAt ax u))
    rw [relabel_spinAt (hg.comp hg'), relabel_spinAt hg', relabel_spinAt hg]
    rfl
  exact congrArg (fun T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra => T A) hhom

private theorem sym_relabel_rotation_ballSquare (n : ℕ) (a : Comp) (R : ℕ) :
    relabel (symRotationMap n) (symBallSquare a R) = symBallSquare a R := by
  induction n with
  | zero =>
      exact sym_relabel_id _
  | succ n ih =>
      change relabel (rotateSite ∘ symRotationMap n) (symBallSquare a R) =
        symBallSquare a R
      rw [sym_relabel_comp isLatticeSymmetry_rotateSite.bijective.1
        (symRotationMap_symmetry n).bijective.1,
        ih, sym_relabel_rotate_ballSquare]

/-- On ball squares only the inversion bit of a point map matters. -/
private theorem symPointMap_ballSquare (p : Fin 3 × Bool × Bool) (a : Comp) (R : ℕ) :
    relabel (symPointMap p) (symBallSquare a R) =
      if p.2.2 then relabel invertSite (symBallSquare a R) else symBallSquare a R := by
  rcases p with ⟨r, e, i⟩
  have hE : Function.Injective (if e then reflectSite else id) := by
    cases e
    · exact Function.injective_id
    · exact isLatticeSymmetry_reflectSite.bijective.1
  have hI : Function.Injective (if i then invertSite else id) := by
    cases i
    · exact Function.injective_id
    · exact isLatticeSymmetry_invertSite.bijective.1
  have hR : Function.Injective (symRotationMap r.val) :=
    (symRotationMap_symmetry r.val).bijective.1
  change
    relabel
        ((if i then invertSite else id) ∘
          ((if e then reflectSite else id) ∘ symRotationMap r.val))
        (symBallSquare a R) =
      if i then relabel invertSite (symBallSquare a R) else symBallSquare a R
  rw [sym_relabel_comp hI (hE.comp hR),
    sym_relabel_comp hE hR,
    sym_relabel_rotation_ballSquare]
  have href :
      relabel (if e then reflectSite else id) (symBallSquare a R) =
        symBallSquare a R := by
    cases e
    · exact sym_relabel_id _
    · exact sym_relabel_reflect_ballSquare a R
  rw [href]
  cases i
  · exact sym_relabel_id _
  · rfl

private theorem symPointAverage_ballSquare (ω : State) (a : Comp) (R : ℕ) :
    symPointAverage ω (symBallSquare a R) =
      (ω (symBallSquare a R) + ω (relabel invertSite (symBallSquare a R))) / 2 := by
  change
    (symAverageWeight (Fin 3 × Bool × Bool) : ℂ) *
        (∑ p : Fin 3 × Bool × Bool,
          ω (relabel (symPointMap p) (symBallSquare a R))) =
      (ω (symBallSquare a R) + ω (relabel invertSite (symBallSquare a R))) / 2
  simp_rw [symPointMap_ballSquare]
  have hw : (symAverageWeight (Fin 3 × Bool × Bool) : ℂ) = (1 / 12 : ℂ) := by
    norm_num [symAverageWeight, Fintype.card_prod]
  rw [hw]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ] <;> ring

/-!
Inversion descends to every periodic quotient, unlike rotation and reflection.
Consequently a periodic-limit state is already inversion invariant. This gives
the required ball-square comparison exactly, without a boundary estimate.
-/

private def symInvertTorus (D : PeriodicDomain) :
    SiteOf D.Torus ≃ SiteOf D.Torus where
  toFun u := (-u.1, !u.2)
  invFun u := (-u.1, !u.2)
  left_inv u := by
    rcases u with ⟨q, s⟩
    cases s <;> simp
  right_inv u := by
    rcases u with ⟨q, s⟩
    cases s <;> simp

private theorem symInvertTorus_proj (D : PeriodicDomain) (u : Site) :
    symInvertTorus D (D.proj u) = D.proj (invertSite u) := by
  change
    (-(QuotientAddGroup.mk u.1 : D.Torus), !u.2) =
      ((QuotientAddGroup.mk (-u.1) : D.Torus), !u.2)
  exact Prod.ext
    (map_neg (QuotientAddGroup.mk' D.periods) u.1).symm rfl

private theorem sym_bondTerm_flip {V : Type*} [Fintype V] [DecidableEq V]
    (Δ : ℝ) {u v : V} (hne : u ≠ v) :
    bondTerm Δ u v = bondTerm Δ v u := by
  unfold bondTerm
  rw [spin_commute (a := Axis.X) (b := Axis.X) hne,
    spin_commute (a := Axis.Y) (b := Axis.Y) hne,
    spin_commute (a := Axis.Z) (b := Axis.Z) hne]

private theorem symInvertTorus_hamiltonian (D : PeriodicDomain) (Δ : ℝ) :
    embed (symInvertTorus D) (D.hamiltonian Δ) = D.hamiltonian Δ := by
  classical
  let E : Op (SiteOf D.Torus) →⋆ₐ[ℂ] Op (SiteOf D.Torus) :=
    embedHom ⟨symInvertTorus D, (symInvertTorus D).injective⟩
  have hterm (q : D.Torus) (α : Fin 3) :
      embed (symInvertTorus D) (symTorusBond D Δ q α) =
        symTorusBond D Δ (-q - QuotientAddGroup.mk (step α)) α := by
    unfold symTorusBond
    rw [embed_bondTerm_of_injective Δ (symInvertTorus D).injective]
    let k : D.Torus := QuotientAddGroup.mk (step α)
    change
      bondTerm Δ (-q, true) (-(q + k), false) =
        bondTerm Δ (-q - k, false) ((-q - k) + k, true)
    have hne : (-q, true) ≠ (-(q + k), false) := by
      intro h
      have hs : (true : Bool) = false := congrArg Prod.snd h
      cases hs
    rw [sym_bondTerm_flip Δ hne]
    have h1 : (-(q + k), false) = (-q - k, false) := by
      apply Prod.ext
      · abel
      · rfl
    have h2 : (-q, true) = ((-q - k) + k, true) := by
      apply Prod.ext
      · abel
      · rfl
    exact congrArg₂ (bondTerm Δ) h1 h2
  change E (D.hamiltonian Δ) = D.hamiltonian Δ
  calc
    E (D.hamiltonian Δ) =
        ∑ α : Fin 3, ∑ q : D.Torus,
          embed (symInvertTorus D) (symTorusBond D Δ q α) := by
      change
        E (∑ q : D.Torus, ∑ α : Fin 3, symTorusBond D Δ q α) = _
      simp only [map_sum]
      change
        (∑ q : D.Torus, ∑ α : Fin 3,
          embed (symInvertTorus D) (symTorusBond D Δ q α)) = _
      exact Finset.sum_comm
    _ = ∑ α : Fin 3, ∑ q : D.Torus, symTorusBond D Δ q α := by
      apply Finset.sum_congr rfl
      intro α _
      simp_rw [hterm]
      let k : D.Torus := QuotientAddGroup.mk (step α)
      let e : D.Torus ≃ D.Torus :=
        { toFun := fun q => -q - k
          invFun := fun q => -q - k
          left_inv := by
            intro q
            change -(-q - k) - k = q
            simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc,
              add_neg_cancel, add_zero]
          right_inv := by
            intro q
            change -(-q - k) - k = q
            simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc,
              add_neg_cancel, add_zero] }
      change
        (∑ q : D.Torus, symTorusBond D Δ (e q) α) =
          ∑ q : D.Torus, symTorusBond D Δ q α
      refine Finset.sum_bij (fun q _ => e q) ?_ ?_ ?_ ?_
      · intro q _
        exact Finset.mem_univ _
      · intro q _ r _ hqr
        exact e.injective hqr
      · intro q _
        obtain ⟨r, hr⟩ := e.surjective q
        exact ⟨r, Finset.mem_univ _, hr⟩
      · intro q _
        rfl
    _ = D.hamiltonian Δ := by
      change
        (∑ α : Fin 3, ∑ q : D.Torus, symTorusBond D Δ q α) =
          ∑ q : D.Torus, ∑ α : Fin 3, symTorusBond D Δ q α
      exact Finset.sum_comm

private def symInvertEmbedding : Site ↪ Site :=
  ⟨invertSite, isLatticeSymmetry_invertSite.bijective.1⟩

private theorem sym_invert_ofLocal (X : Finset Site) (A : Op X) :
    relabel invertSite (ofLocal X A) =
      ofLocal (X.map symInvertEmbedding)
        (embed (mapSites symInvertEmbedding X) A) := by
  have hhom :
      HoneycombXXZ.relabel invertSite =
        LocalAlgebra.relabel symInvertEmbedding := by
    apply starAlgHom_ext
    intro ax u
    rw [HoneycombXXZ.relabel_spinAt isLatticeSymmetry_invertSite.bijective.1,
      LocalAlgebra.relabel_spinAt]
    rfl
  rw [hhom, LocalAlgebra.relabel_ofLocal]

private theorem sym_periodicLimit_invert {Δ : ℝ} {ω : State}
    (hω : IsPeriodicLimit Δ ω) (A : LocalAlgebra) :
    ω (relabel invertSite A) = ω A := by
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  let Y : Finset Site := X.map symInvertEmbedding
  let N : Op Y := embed (mapSites symInvertEmbedding X) M
  have hlocal :
      ofLocal Y N = relabel invertSite (ofLocal X M) :=
    (sym_invert_ofLocal X M).symm
  obtain ⟨D, P, hD, hP, hlim⟩ := hω
  have hI := hlim Y N
  rw [hlocal] at hI
  have heq :
      (fun n =>
        (P n * embed (fun y : Y => (D n).proj y) N).trace / (P n).trace) =ᶠ[atTop]
      (fun n =>
        (P n * embed (fun x : X => (D n).proj x) M).trace / (P n).trace) := by
    filter_upwards [eventually_injOn_proj hD Y] with n hn
    have hcompat :
        embed (fun y : Y => (D n).proj y) N =
          embed (symInvertTorus (D n))
            (embed (fun x : X => (D n).proj x) M) := by
      dsimp only [N]
      rw [embed_embed hn, embed_embed (symInvertTorus (D n)).injective]
      change
        embed (fun x : X => (D n).proj (invertSite x)) M =
          embed (fun x : X => symInvertTorus (D n) ((D n).proj x)) M
      apply congrArg (fun f : X → SiteOf (D n).Torus => embed f M)
      funext x
      exact (symInvertTorus_proj (D n) (x : Site)).symm
    have hfix :
        embed (symInvertTorus (D n)) (P n) = P n :=
      ((hP n).embed_equiv (symInvertTorus (D n))
        (symInvertTorus_hamiltonian (D n) Δ)).unique (hP n)
    calc
      (P n * embed (fun y : Y => (D n).proj y) N).trace / (P n).trace =
          (embed (symInvertTorus (D n))
            (P n * embed (fun x : X => (D n).proj x) M)).trace /
              (P n).trace := by
        rw [hcompat, embed_mul (symInvertTorus (D n)).injective, hfix]
      _ = (P n * embed (fun x : X => (D n).proj x) M).trace /
          (P n).trace := by
        rw [trace_embed_equiv]
  exact tendsto_nhds_unique hI ((hlim X M).congr' heq.symm)

/-- The outstanding change-of-centre estimate, now needed only for inversion. -/
private theorem sym_invert_ball_difference {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsPeriodicLimit Δ ω) :
    Tendsto
      (fun R =>
        (ω (relabel invertSite (symBallSquare a R)) - ω (symBallSquare a R)) /
          ((graphBall R).card : ℂ) ^ 2)
      atTop (𝓝 0) := by
  have heq :
      (fun R =>
        (ω (relabel invertSite (symBallSquare a R)) - ω (symBallSquare a R)) /
          ((graphBall R).card : ℂ) ^ 2) =
        (fun _ : ℕ => (0 : ℂ)) := by
    funext R
    rw [sym_periodicLimit_invert hω, sub_self, zero_div]
  rw [heq]
  exact tendsto_const_nhds

/-- The remaining change-of-centre estimate for graph balls. -/
private theorem symPointAverage_order {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsPeriodicLimit Δ ω) :
    ∀ m : ℝ, IsOrderParameter (symPointAverage ω) a m → IsOrderParameter ω a m := by
  intro m hm
  have hmean :
      Tendsto
        (fun R => symPointAverage ω (symBallSquare a R) /
          ((graphBall R).card : ℂ) ^ 2)
        atTop (𝓝 (m : ℂ)) :=
    hm
  have hhalf :
      Tendsto
        (fun R =>
          (1 / 2 : ℂ) *
            ((ω (relabel invertSite (symBallSquare a R)) - ω (symBallSquare a R)) /
              ((graphBall R).card : ℂ) ^ 2))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (sym_invert_ball_difference (a := a) hω).const_mul (1 / 2 : ℂ)
  have hdiff :
      Tendsto
        (fun R =>
          (symPointAverage ω (symBallSquare a R) - ω (symBallSquare a R)) /
            ((graphBall R).card : ℂ) ^ 2)
        atTop (𝓝 0) := by
    apply hhalf.congr'
    exact Filter.Eventually.of_forall (fun R => by
      change
        (1 / 2 : ℂ) *
            ((ω (relabel invertSite (symBallSquare a R)) - ω (symBallSquare a R)) /
              ((graphBall R).card : ℂ) ^ 2) =
          (symPointAverage ω (symBallSquare a R) - ω (symBallSquare a R)) /
            ((graphBall R).card : ℂ) ^ 2
      rw [symPointAverage_ballSquare]
      ring)
  have hsub :
      Tendsto
        (fun R =>
          symPointAverage ω (symBallSquare a R) / ((graphBall R).card : ℂ) ^ 2 -
            (symPointAverage ω (symBallSquare a R) - ω (symBallSquare a R)) /
              ((graphBall R).card : ℂ) ^ 2)
        atTop (𝓝 (m : ℂ)) := by
    simpa only [sub_zero] using hmean.sub hdiff
  change
    Tendsto
      (fun R => ω (symBallSquare a R) / ((graphBall R).card : ℂ) ^ 2)
      atTop (𝓝 (m : ℂ))
  apply hsub.congr'
  exact Filter.Eventually.of_forall (fun R => by ring)

/-- The energy calculation and the asymptotic change-of-centre estimate still needed for the
explicit point average. -/
private theorem symPointAverage_energy_order {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsPeriodicLimit Δ ω) :
    (∀ ε₀ : ℝ, IsGroundEnergyDensity Δ ε₀ → ∀ b,
      symPointAverage ω (bondAt Δ b) = ((2 / 3 * ε₀ : ℝ) : ℂ)) ∧
    (∀ m : ℝ, IsOrderParameter (symPointAverage ω) a m → IsOrderParameter ω a m) := by
  exact ⟨symPointAverage_energy hω, symPointAverage_order (a := a) hω⟩

/-- The remaining geometric part: reindexing the twelve point maps, counting their bond
directions, and controlling the change of centre of graph balls. -/
private theorem symPointAverage_remaining {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsPeriodicLimit Δ ω) :
    (∀ A, symPointAverage ω (relabel rotateSite A) = symPointAverage ω A) ∧
    (∀ A, symPointAverage ω (relabel reflectSite A) = symPointAverage ω A) ∧
    (∀ A, symPointAverage ω (relabel invertSite A) = symPointAverage ω A) ∧
    (∀ ε₀ : ℝ, IsGroundEnergyDensity Δ ε₀ → ∀ b,
      symPointAverage ω (bondAt Δ b) = ((2 / 3 * ε₀ : ℝ) : ℂ)) ∧
    (∀ m : ℝ, IsOrderParameter (symPointAverage ω) a m → IsOrderParameter ω a m) := by
  obtain ⟨henergy, horder⟩ := symPointAverage_energy_order (a := a) hω
  exact ⟨symPointAverage_rotate hω, symPointAverage_reflect hω,
    symPointAverage_invert hω, henergy, horder⟩

/-- **Lemma 3.2.** The average over the point symmetries has all lattice symmetries and the same
order parameter. -/
theorem exists_symmetricState {Δ : ℝ} {a : Comp} {ω : State} (hω : IsPeriodicLimit Δ ω)
    (hinf : IsInfraredState Δ a ω) :
    ∃ ω' : State, IsSymmetricState Δ a ω' ∧
      ∀ m : ℝ, IsOrderParameter ω' a m → IsOrderParameter ω a m := by
  obtain ⟨hrot, href, hinv, henergy, horder⟩ :=
    symPointAverage_remaining (a := a) hω
  refine ⟨symPointAverage ω, ?_, horder⟩
  exact
    { toIsInfraredState := symPointAverage_infrared hinf
      rotate := hrot
      reflect := href
      invert := hinv
      quarter := symPointAverage_quarter hω
      energy := henergy }

end HoneycombXXZ
