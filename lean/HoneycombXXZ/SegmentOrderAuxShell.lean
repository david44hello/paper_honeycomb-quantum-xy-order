-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SegmentOrderAuxSym
public import HoneycombXXZ.ClusterFormAux
public import HoneycombXXZ.CapBound

/-!
# Expectation values of the terms of the certificate in a symmetric state

* `clusterValue ω`: the expectation value of a real matrix of the cluster.
* `shellCorr ω b d`: the staggered correlation at squared distance `d` in the channel `b`.
* `clusterValue_staticPart`: the static functional of the cap.
* `clusterValue_averageX`, `clusterValue_averageZ`: the nearest-neighbour correlations.
* `clusterValue_pairNull`, `clusterValue_fourNull`: the observables with expectation zero.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-! ## The expectation map -/

/-- The sites of the cluster in the lattice. -/
def clusterPlace : Fin 12 ↪ Site := ⟨clusterSite, clusterSite_injective⟩

/-- The expectation value of a real matrix of the cluster. -/
def clusterValue (ω : State) : Matrix ClusterConf ClusterConf ℝ →ₗ[ℝ] ℝ where
  toFun A := (ω (siteHom clusterPlace (A.map (Complex.ofReal : ℝ → ℂ)))).re
  map_add' A B := by
    have h : (A + B).map (Complex.ofReal : ℝ → ℂ)
        = A.map (Complex.ofReal : ℝ → ℂ) + B.map (Complex.ofReal : ℝ → ℂ) := by
      ext s t; simp
    rw [h, map_add, map_add, Complex.add_re]
  map_smul' c A := by
    have h : (c • A).map (Complex.ofReal : ℝ → ℂ)
        = (c : ℂ) • A.map (Complex.ofReal : ℝ → ℂ) := by
      ext s t; simp
    rw [h, map_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rfl

theorem clusterValue_apply (ω : State) (A : Matrix ClusterConf ClusterConf ℝ) :
    clusterValue ω A = (ω (siteHom clusterPlace (A.map (Complex.ofReal : ℝ → ℂ)))).re := rfl

theorem clusterValue_one (ω : State) :
    clusterValue ω (1 : Matrix ClusterConf ClusterConf ℝ) = 1 := by
  have h : (1 : Matrix ClusterConf ClusterConf ℝ).map (Complex.ofReal : ℝ → ℂ) = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  rw [clusterValue_apply, h, map_one, ω.map_one, Complex.one_re]

/-- The expectation value of a local term. -/
def termValue (ω : State) (t : LocalTerm (Fin 12)) : ℝ := (ω (siteHom clusterPlace t.op)).re

theorem clusterValue_term (ω : State) (t : LocalTerm (Fin 12)) :
    clusterValue ω (t.matrix.map (Int.cast : ℤ → ℝ)) = termValue ω t := by
  have h : (t.matrix.map (Int.cast : ℤ → ℝ)).map (Complex.ofReal : ℝ → ℂ) = t.op := by
    ext s s'; simp [LocalTerm.op]
  rw [clusterValue_apply, h, termValue]

theorem clusterValue_termSum (ω : State) (L : List (LocalTerm (Fin 12) × Coef)) (Δ σ : ℝ) :
    clusterValue ω (SegmentRecord.termSum L Δ σ)
      = (L.map fun c => c.2.eval Δ σ * termValue ω c.1).sum := by
  rw [SegmentRecord.termSum, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  rw [Function.comp_apply, map_smul, clusterValue_term, smul_eq_mul]

theorem clusterValue_flatMap (ω : State) {ι : Type*} (l : List ι)
    (f : ι → List (LocalTerm (Fin 12) × Coef)) (Δ σ : ℝ) :
    clusterValue ω (SegmentRecord.termSum (l.flatMap f) Δ σ)
      = (l.map fun i => clusterValue ω (SegmentRecord.termSum (f i) Δ σ)).sum := by
  induction l with
  | nil => simp [SegmentRecord.termSum]
  | cons i l ih =>
    rw [List.flatMap_cons, SegmentRecord.termSum_append, map_add, ih, List.map_cons, List.sum_cons]

/-! ## Correlations of two sites -/

/-- The staggered correlation of two sites. -/
def pairCorr (ω : State) (b : Comp) (u v : Site) : ℝ := (ω (staggeredAt b u * staggeredAt b v)).re

theorem pairCorr_eq (ω : State) (b : Comp) (u v : Site) :
    pairCorr ω b u v = sublatticeSign u.2 * sublatticeSign v.2 *
      (ω (spinAt b.axis u * spinAt b.axis v)).re := by
  rw [pairCorr, staggeredAt, staggeredAt, smul_mul_smul_comm, map_smul, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]

theorem pairCorr_comm (ω : State) (b : Comp) (u v : Site) :
    pairCorr ω b u v = pairCorr ω b v u := by
  by_cases h : u = v
  · rw [h]
  · rw [pairCorr_eq, pairCorr_eq, spinAt_commute _ _ h, mul_comm (sublatticeSign u.2)]

theorem pairCorr_self (ω : State) (b : Comp) (u : Site) : pairCorr ω b u u = 1 / 4 := by
  have h : sublatticeSign u.2 * sublatticeSign u.2 = 1 := by
    cases u.2 <;> simp [sublatticeSign]
  rw [pairCorr_eq, h, spinAt_mul_self, map_smul, ω.map_one]
  norm_num

theorem LatticeSymmetry.act_snd (g : LatticeSymmetry) (u : Site) :
    (g.act u).2 = xor g.inversion u.2 := by
  rcases u with ⟨c, s⟩
  by_cases h : g.inversion <;> cases s <;> simp [LatticeSymmetry.act, h]

section Symmetric

variable {Δ : ℝ} {a : Comp} {ω : State}

theorem IsSymmetricState.pairCorr_act (hω : IsSymmetricState Δ a ω) (b : Comp)
    (g : LatticeSymmetry) (u v : Site) :
    pairCorr ω b (g.act u) (g.act v) = pairCorr ω b u v := by
  have h := (hω.keeps_act g).2 (spinAt b.axis u * spinAt b.axis v)
  rw [map_mul, HoneycombXXZ.relabel_spinAt g.act_injective,
    HoneycombXXZ.relabel_spinAt g.act_injective] at h
  have hs : sublatticeSign (g.act u).2 * sublatticeSign (g.act v).2
      = sublatticeSign u.2 * sublatticeSign v.2 := by
    rw [g.act_snd, g.act_snd]
    cases g.inversion <;> cases u.2 <;> cases v.2 <;> simp [sublatticeSign]
  rw [pairCorr_eq, pairCorr_eq, h, hs]

/-- The two components in the plane have the same correlations. -/
theorem IsSymmetricState.spin_Y_eq_X (hω : IsSymmetricState Δ a ω) (u v : Site) :
    ω (spinAt .Y u * spinAt .Y v) = ω (spinAt .X u * spinAt .X v) := by
  have h := hω.quarter (spinAt .X u * spinAt .X v)
  have hq : ∀ w, quarterTurn (spinAt .X w) = spinAt .Y w := fun w =>
    (exists_quarterTurn.choose_spec w).1
  rw [map_mul, hq, hq] at h
  exact h

theorem pairSign_cast (p : Fin 12 × Fin 12) :
    ((pairSign p : ℚ) : ℝ)
      = sublatticeSign (clusterSite p.1).2 * sublatticeSign (clusterSite p.2).2 := by
  unfold pairSign
  cases (clusterSite p.1).2 <;> cases (clusterSite p.2).2 <;> simp [sublatticeSign]

/-- The value of a pair term is four times the correlation of the two sites. -/
theorem IsSymmetricState.termValue_pair (hω : IsSymmetricState Δ a ω) (b : Comp)
    {p : Fin 12 × Fin 12} (hp : p.1 ≠ p.2) :
    ((pairSign p : ℚ) : ℝ) * termValue ω (pairTerm b p)
      = 4 * pairCorr ω b (clusterSite p.1) (clusterSite p.2) := by
  have hv : termValue ω (pairTerm b p)
      = 4 * (ω (spinAt b.axis (clusterSite p.1) * spinAt b.axis (clusterSite p.2))).re := by
    cases b with
    | X =>
      have h : (pairTerm .X p).op
          = (2 : ℂ) • (spin .X p.1 * spin .X p.2 + spin .Y p.1 * spin .Y p.2) :=
        LocalTerm.op_swap_nil hp
      rw [termValue, h, map_smul, map_add, map_mul, map_mul, siteHom_spin, siteHom_spin,
        siteHom_spin, siteHom_spin, map_smul, map_add]
      change ((2 : ℂ) • (ω (spinAt .X (clusterSite p.1) * spinAt .X (clusterSite p.2))
        + ω (spinAt .Y (clusterSite p.1) * spinAt .Y (clusterSite p.2)))).re = _
      rw [hω.spin_Y_eq_X, smul_eq_mul]
      simp only [Comp.axis, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring
    | Z =>
      have h : (pairTerm .Z p).op = (4 : ℂ) • (spin .Z p.1 * spin .Z p.2) := by
        refine (LocalTerm.op_signs [p.1, p.2]).trans ?_
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          smul_mul_smul_comm]
        norm_num
      rw [termValue, h, map_smul, map_mul, siteHom_spin, siteHom_spin, map_smul]
      change ((4 : ℂ) • ω (spinAt .Z (clusterSite p.1) * spinAt .Z (clusterSite p.2))).re = _
      rw [smul_eq_mul]
      simp only [Comp.axis, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
      ring
  rw [hv, pairCorr_eq, pairSign_cast]
  ring

/-! ## Shells -/

/-- The staggered correlation at the squared distance `d`, taken from the first pair of the
cluster with this distance. -/
def shellCorr (ω : State) (b : Comp) (d : ℤ) : ℝ :=
  match shellPairs d with
  | [] => 0
  | p :: _ => pairCorr ω b (clusterSite p.1) (clusterSite p.2)

/-- The squared distances that occur both in the cluster and for walks with at most four steps. -/
def reachedShells : List ℤ := [4, 12, 16, 28, 36, 48]

theorem reachedShells_walk : ∀ d ∈ reachedShells, ∃ j : Fin 5, ∃ v ∈ walkEnds j,
    sqDist ((0, 0), false) v = d := by
  decide +kernel

theorem shellPairs_ne_nil : ∀ d ∈ clusterShells, shellPairs d ≠ [] := by decide +kernel

theorem IsSymmetricState.pairCorr_walkEnd (hω : IsSymmetricState Δ a ω) (b : Comp) {j : ℕ}
    (hj : j ≤ 4) {v : Site} (hv : v ∈ walkEnds j) {p : Fin 12 × Fin 12}
    (hp : p ∈ shellPairs (sqDist ((0, 0), false) v)) :
    pairCorr ω b (clusterSite p.1) (clusterSite p.2) = pairCorr ω b ((0, 0), false) v := by
  rcases shellPairs_symmetry j hj v hv p hp with ⟨f, -, h⟩ | ⟨f, -, h⟩
  · have h1 := hω.pairCorr_act b (carry f (clusterSite p.1)) ((0, 0), false) v
    rw [carry_act, h] at h1
    exact h1
  · have h1 := hω.pairCorr_act b (carry f (clusterSite p.2)) ((0, 0), false) v
    rw [carry_act, h] at h1
    rw [pairCorr_comm]
    exact h1

/-- All pairs of the cluster with the same distance have the same correlation. -/
theorem IsSymmetricState.pairCorr_shell (hω : IsSymmetricState Δ a ω) (b : Comp) {d : ℤ}
    (hd : d ∈ reachedShells) {p : Fin 12 × Fin 12} (hp : p ∈ shellPairs d) :
    pairCorr ω b (clusterSite p.1) (clusterSite p.2) = shellCorr ω b d := by
  obtain ⟨j, v, hv, rfl⟩ := reachedShells_walk d hd
  have hj : (j : ℕ) ≤ 4 := by omega
  rw [hω.pairCorr_walkEnd b hj hv hp, shellCorr]
  split
  · rename_i h; rw [h] at hp; exact absurd hp List.not_mem_nil
  · rename_i q l h
    exact (hω.pairCorr_walkEnd b hj hv (by rw [h]; exact List.mem_cons_self)).symm

/-- The correlation of `A(0,0)` with the end of a walk. -/
theorem IsSymmetricState.pairCorr_walk (hω : IsSymmetricState Δ a ω) (b : Comp) {j : ℕ}
    (hj : j ≤ 4) {v : Site} (hv : v ∈ walkEnds j)
    (hd : sqDist ((0, 0), false) v ∈ clusterShells) :
    pairCorr ω b ((0, 0), false) v = shellCorr ω b (sqDist ((0, 0), false) v) := by
  rw [shellCorr]
  split
  · rename_i h; exact absurd h (shellPairs_ne_nil _ hd)
  · rename_i q l h
    exact (hω.pairCorr_walkEnd b hj hv (by rw [h]; exact List.mem_cons_self)).symm

theorem list_mean {ι : Type*} (l : List ι) (f : ι → ℝ) (x : ℝ) (hl : l ≠ [])
    (hf : ∀ i ∈ l, f i = x / l.length) : (l.map f).sum = x := by
  rw [List.map_congr_left hf, List.map_const', List.sum_replicate, nsmul_eq_mul]
  have : (l.length : ℝ) ≠ 0 := by
    exact_mod_cast fun h => hl (List.length_eq_zero_iff.mp h)
  field_simp

/-- The mean over a shell with a coefficient. -/
theorem IsSymmetricState.clusterValue_shellMean (hω : IsSymmetricState Δ a ω) (b : Comp) {d : ℤ}
    (hd : d ∈ reachedShells) (c : Coef) (x σ : ℝ) :
    clusterValue ω (SegmentRecord.termSum (shellMean b d c) x σ)
      = c.eval x σ * shellCorr ω b d := by
  have hne : shellPairs d ≠ [] := by
    refine shellPairs_ne_nil d ?_
    revert d
    decide
  rw [clusterValue_termSum, shellMean, List.map_map]
  refine list_mean _ _ _ hne fun p hp => ?_
  have h := hω.termValue_pair b (mem_shellPairs_ne hp)
  rw [hω.pairCorr_shell b hd hp] at h
  simp only [Function.comp_apply, Coef.eval_smul]
  push_cast
  linear_combination (c.eval x σ / (4 * (shellPairs d).length)) * h

/-- A mean with the coefficient zero. -/
theorem clusterValue_shellMean_zero (ω : State) (b : Comp) (d : ℤ) {c : Coef} {x σ : ℝ}
    (hc : c.eval x σ = 0) :
    clusterValue ω (SegmentRecord.termSum (shellMean b d c) x σ) = 0 := by
  rw [clusterValue_termSum, shellMean, List.map_map]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
  simp only [Function.comp_apply, Coef.eval_smul, hc, mul_zero, zero_mul]

/-! ## Walks -/

/-- The list `walkEnds` contains the ends of all walks. -/
theorem walkEnds_eq : ∀ j : Fin 5,
    (Finset.univ : Finset (Fin j → Fin 3)).val.map
        (fun w => (List.ofFn w).foldl walkStep ((0, 0), false))
      = ((walkEnds j : List Site) : Multiset Site) := by
  decide +kernel

/-- A sum over a list, ordered by the values of a function. -/
theorem list_sum_by_value {α : Type*} (l : List α) (g : α → ℤ) (h : ℤ → ℝ) (S : Finset ℤ)
    (hl : ∀ v ∈ l, g v ∈ S) :
    (l.map fun v => h (g v)).sum = ∑ d ∈ S, (l.countP (fun v => g v = d) : ℝ) * h d := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have h1 := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    have h2 : ∀ d ∈ S, ((v :: l).countP (fun v => g v = d) : ℝ) * h d
        = (l.countP (fun v => g v = d) : ℝ) * h d + if g v = d then h d else 0 := by
      intro d _
      rw [List.countP_cons]
      by_cases hd : g v = d
      · simp [hd]; ring
      · simp [hd]
    rw [List.map_cons, List.sum_cons, h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib,
      Finset.sum_ite_eq, ite_eq_left (hl v List.mem_cons_self), add_comm]

/-- The mean over the walks in terms of the shells. -/
theorem IsSymmetricState.walkMean_eq (hω : IsSymmetricState Δ a ω) (b : Comp) (j : Fin 5) :
    walkMean ω b j = ((walkCount j 0 : ℝ) * (1 / 4)
      + (clusterShells.map fun d => (walkCount j d : ℝ) * shellCorr ω b d).sum) / 3 ^ (j : ℕ) := by
  have hj : (j : ℕ) ≤ 4 := by omega
  let h : ℤ → ℝ := fun d => if d = 0 then 1 / 4 else shellCorr ω b d
  have h0 : (0 : ℤ) ∉ clusterShells := by decide
  have h1 : (∑ w : Fin j → Fin 3,
      pairCorr ω b ((0, 0), false) ((List.ofFn w).foldl walkStep ((0, 0), false)))
      = ((walkEnds j).map fun v => pairCorr ω b ((0, 0), false) v).sum := by
    have h2 := congrArg (fun M : Multiset Site =>
      (M.map fun v => pairCorr ω b ((0, 0), false) v).sum) (walkEnds_eq j)
    simp only [Multiset.map_map, Multiset.map_coe, Multiset.sum_coe] at h2
    exact h2
  have h3 : ((walkEnds j).map fun v => pairCorr ω b ((0, 0), false) v)
      = (walkEnds j).map fun v => h (sqDist ((0, 0), false) v) := by
    refine List.map_congr_left fun v hv => ?_
    rcases walkEnds_shells j hj v hv with rfl | hd
    · rw [pairCorr_self]
      have : sqDist ((0, 0), false) ((0, 0), false) = 0 := by decide
      simp [h, this]
    · rw [hω.pairCorr_walk b hj hv hd]
      have hne : sqDist ((0, 0), false) v ≠ 0 := fun h' => h0 (h' ▸ hd)
      simp [h, hne]
  have h4 : ∀ v ∈ walkEnds j, sqDist ((0, 0), false) v ∈ insert 0 clusterShells.toFinset := by
    intro v hv
    rcases walkEnds_shells j hj v hv with rfl | hd
    · exact Finset.mem_insert.mpr (Or.inl (by decide))
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hd)
  have h5 : ∑ d ∈ clusterShells.toFinset, (walkCount j d : ℝ) * h d
      = (clusterShells.map fun d => (walkCount j d : ℝ) * shellCorr ω b d).sum := by
    rw [List.sum_toFinset _ (by decide)]
    refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
    have hne : d ≠ 0 := fun h' => h0 (h' ▸ hd)
    simp [h, hne]
  have h6 : walkMean ω b j = (∑ w : Fin j → Fin 3,
      pairCorr ω b ((0, 0), false) ((List.ofFn w).foldl walkStep ((0, 0), false))) / 3 ^ (j : ℕ) :=
    rfl
  rw [h6, h1, h3, list_sum_by_value _ _ _ _ h4,
    Finset.sum_insert (fun h' => h0 (List.mem_toFinset.mp h'))]
  change ((walkCount j 0 : ℝ) * h 0 + ∑ d ∈ clusterShells.toFinset, (walkCount j d : ℝ) * h d)
    / _ = _
  rw [h5]
  simp [h]

/-- The difference of the two fourth-neighbour harmonics. -/
theorem IsSymmetricState.harmonicMean_eq (hω : IsSymmetricState Δ a ω) (b : Comp) :
    harmonicMean ω b = shellCorr ω b 48 - shellCorr ω b 36 := by
  have h48 : ∀ v ∈ ([((2, 0), false), ((0, 2), false), ((2, -2), false)] : List Site),
      v ∈ walkEnds 4 ∧ sqDist ((0, 0), false) v = 48 := by decide +kernel
  have h36 : ∀ v ∈ ([((1, 1), false), ((2, -1), false), ((1, -2), false)] : List Site),
      v ∈ walkEnds 4 ∧ sqDist ((0, 0), false) v = 36 := by decide +kernel
  have g48 : ∀ v ∈ ([((2, 0), false), ((0, 2), false), ((2, -2), false)] : List Site),
      pairCorr ω b ((0, 0), false) v = shellCorr ω b 48 := fun v hv => by
    obtain ⟨h1, h2⟩ := h48 v hv
    rw [hω.pairCorr_walk b le_rfl h1 (by rw [h2]; decide), h2]
  have g36 : ∀ v ∈ ([((1, 1), false), ((2, -1), false), ((1, -2), false)] : List Site),
      pairCorr ω b ((0, 0), false) v = shellCorr ω b 36 := fun v hv => by
    obtain ⟨h1, h2⟩ := h36 v hv
    rw [hω.pairCorr_walk b le_rfl h1 (by rw [h2]; decide), h2]
  change (pairCorr ω b ((0, 0), false) ((2, 0), false)
      + pairCorr ω b ((0, 0), false) ((0, 2), false)
      + pairCorr ω b ((0, 0), false) ((2, -2), false)) / 3
    - (pairCorr ω b ((0, 0), false) ((1, 1), false)
      + pairCorr ω b ((0, 0), false) ((2, -1), false)
      + pairCorr ω b ((0, 0), false) ((1, -2), false)) / 3 = _
  rw [g48 _ (by simp), g48 _ (by simp), g48 _ (by simp), g36 _ (by simp), g36 _ (by simp),
    g36 _ (by simp)]
  ring

/-! ## The static functional and the averages -/

theorem shellWeight_cast (r : SegmentRecord) (d : ℤ) :
    ((r.shellWeight d : ℚ) : ℝ)
      = ∑ j : Fin 5, (r.capData.weights j : ℝ) * walkCount j d / 3 ^ (j : ℕ) := by
  rw [SegmentRecord.shellWeight]
  push_cast [SegmentRecord.capData]
  rfl

theorem shellWeight_far (r : SegmentRecord) : r.shellWeight 64 = 0 := by
  have h : ∀ j : Fin 5, walkCount j 64 = 0 := by decide +kernel
  simp [SegmentRecord.shellWeight, h]

theorem eval_const (q : ℚ) (x σ : ℝ) : Coef.eval ((q, 0, 0) : Coef) x σ = q := by
  simp [Coef.eval]

/-- **The static functional.** Its expectation value is the static value of the cap. -/
theorem IsSymmetricState.clusterValue_staticPart (hω : IsSymmetricState Δ a ω) (r : SegmentRecord)
    (x σ : ℝ) :
    clusterValue ω (r.staticPart x σ) = r.capData.staticValue ω r.comp := by
  have h1 : clusterValue ω (SegmentRecord.termSum r.staticTerms x σ)
      = (clusterShells.map fun d => (r.shellWeight d : ℝ) * shellCorr ω r.comp d).sum := by
    rw [SegmentRecord.staticTerms, clusterValue_flatMap]
    refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
    have hcase : d ∈ reachedShells ∨ d = 64 := by
      revert d
      decide
    rcases hcase with hd' | rfl
    · rw [hω.clusterValue_shellMean _ hd', eval_const]
    · rw [clusterValue_shellMean_zero ω _ _ (by rw [eval_const, shellWeight_far, Rat.cast_zero]),
        shellWeight_far, Rat.cast_zero, zero_mul]
  have h2 : clusterValue ω (SegmentRecord.termSum r.angleTerms x σ)
      = (r.capData.angle : ℝ) * harmonicMean ω r.comp := by
    rw [SegmentRecord.angleTerms, SegmentRecord.termSum_append, map_add,
      hω.clusterValue_shellMean _ (by decide), hω.clusterValue_shellMean _ (by decide),
      eval_const, eval_const, hω.harmonicMean_eq]
    push_cast [SegmentRecord.capData]
    ring
  have h3 : ((r.shellWeight 0 / 4 : ℚ) : ℝ)
      + (clusterShells.map fun d => (r.shellWeight d : ℝ) * shellCorr ω r.comp d).sum
      = ∑ j : Fin 5, (r.capData.weights j : ℝ) * walkMean ω r.comp j := by
    have h4 : ∀ j : Fin 5, (r.capData.weights j : ℝ) * walkMean ω r.comp j
        = (r.capData.weights j : ℝ) * walkCount j 0 / 3 ^ (j : ℕ) / 4
          + (clusterShells.map fun d => (r.capData.weights j : ℝ) * walkCount j d / 3 ^ (j : ℕ)
            * shellCorr ω r.comp d).sum := by
      intro j
      rw [hω.walkMean_eq, mul_div_assoc', mul_add, add_div, ← List.sum_map_mul_left,
        div_eq_mul_inv (List.sum _), ← List.sum_map_mul_right]
      congr 1
      · ring
      · refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
        ring
    have h5 : ∀ D : List ℤ, (D.map fun d => (r.shellWeight d : ℝ) * shellCorr ω r.comp d).sum
        = ∑ j : Fin 5, (D.map fun d => (r.capData.weights j : ℝ) * walkCount j d / 3 ^ (j : ℕ)
            * shellCorr ω r.comp d).sum := by
      intro D
      induction D with
      | nil => simp
      | cons d D ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [Finset.sum_add_distrib, ← ih, shellWeight_cast, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_add_distrib, ← h5, ← Finset.sum_div,
      Rat.cast_div, shellWeight_cast]
    norm_num
  rw [SegmentRecord.staticPart, map_add, map_add, map_smul, clusterValue_one, h1, h2, smul_eq_mul,
    mul_one, h3, CapData.staticValue]

/-- The mean of `-(X X + Y Y)/2` over the bonds. -/
theorem IsSymmetricState.clusterValue_averageX (hω : IsSymmetricState Δ a ω) :
    clusterValue ω (averageX.map (Rat.cast : ℚ → ℝ)) = shellCorr ω .X 4 := by
  have h := hω.clusterValue_shellMean .X (d := 4) (by decide) (1, 0, 0) 0 0
  rw [SegmentRecord.termSum_bondMean, map_smul, eval_const, Rat.cast_one, one_smul, one_mul] at h
  exact h

/-- The mean of `-Z Z` over the bonds. -/
theorem IsSymmetricState.clusterValue_averageZ (hω : IsSymmetricState Δ a ω) :
    clusterValue ω (averageZ.map (Rat.cast : ℚ → ℝ)) = shellCorr ω .Z 4 := by
  have h := hω.clusterValue_shellMean .Z (d := 4) (by decide) (1, 0, 0) 0 0
  rw [SegmentRecord.termSum_bondMean, map_smul, eval_const, Rat.cast_one, one_smul, one_mul] at h
  exact h

/-- The nearest-neighbour value is minus the correlation of a bond. -/
theorem IsSymmetricState.shellCorr_four (hω : IsSymmetricState Δ a ω) (b : Comp) {c : ℝ}
    (hc : ω (spinAt b.axis ((0, 0), false) * spinAt b.axis ((0, 0) + step 0, true)) = c) :
    shellCorr ω b 4 = -c := by
  have hd : sqDist ((0, 0), false) ((0, 0) + step 0, true) = 4 := by decide
  have h := hω.pairCorr_walk b (j := 1) (by norm_num) (v := ((0, 0) + step 0, true))
    (by decide) (by rw [hd]; decide)
  rw [hd] at h
  rw [← h, pairCorr_eq, hc]
  simp [sublatticeSign]

/-! ## Observables with expectation zero -/

theorem termValue_normalForm (ω : State) (t : LocalTerm (Fin 12)) :
    termValue ω t.normalForm = termValue ω t := by
  rw [termValue, LocalTerm.op, LocalTerm.matrix_normalForm]
  rfl

/-- A term and its image under a symmetry of the lattice have the same value. -/
theorem IsSymmetricState.termValue_act (hω : IsSymmetricState Δ a ω) (g : LatticeSymmetry)
    {t t' : LocalTerm (Fin 12)} (h : (t.map clusterSite).map g.act = t'.map clusterSite) :
    termValue ω t = termValue ω t' := by
  have h1 : siteHom (clusterPlace.trans ⟨g.act, g.act_injective⟩) t.op
      = siteHom clusterPlace t'.op := by
    refine siteHom_op_congr _ _ ?_
    rw [LocalTerm.map_map] at h
    exact h
  rw [termValue, termValue, ← h1, hω.siteHom_act g]

theorem IsSymmetricState.termValue_perm (hω : IsSymmetricState Δ a ω) (g : Fin 12)
    (t : LocalTerm (Fin 12)) : termValue ω (t.map (clusterPerm g)) = termValue ω t := by
  refine (hω.termValue_act (clusterSymmetry g) ?_).symm
  rw [LocalTerm.map_map, LocalTerm.map_map]
  exact congrArg (fun f => t.map f) (funext fun i => clusterSymmetry_act g i)

/-- The mean over the cluster symmetries. -/
theorem IsSymmetricState.clusterValue_orbitMean (hω : IsSymmetricState Δ a ω)
    (t : LocalTerm (Fin 12)) (c : Coef) (x σ : ℝ) :
    clusterValue ω (SegmentRecord.termSum (orbitMean t c) x σ)
      = c.eval x σ * termValue ω t / 4 := by
  rw [clusterValue_termSum, orbitMean, List.map_map]
  refine list_mean _ _ _ (by decide) fun g _ => ?_
  simp only [Function.comp_apply, Coef.eval_smul, termValue_normalForm, hω.termValue_perm,
    List.length_finRange]
  push_cast
  ring

/-- **Pairs.** The differences of pair correlations have the value zero. -/
theorem IsSymmetricState.clusterValue_pairNull (hω : IsSymmetricState Δ a ω) (r : SegmentRecord)
    (x σ : ℝ) : clusterValue ω (SegmentRecord.termSum r.pairNullTerms x σ) = 0 := by
  have hshell : ∀ n, pairNullShell n ∈ reachedShells := by decide
  rw [SegmentRecord.pairNullTerms, clusterValue_flatMap]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hy
  rw [clusterValue_flatMap]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
  have h := hω.termValue_pair b.1 (mem_shellPairs_ne (pairNull_mem n))
  rw [hω.pairCorr_shell b.1 (hshell n) (pairNull_mem n)] at h
  rw [SegmentRecord.termSum_append, map_add, hω.clusterValue_orbitMean,
    hω.clusterValue_shellMean _ (hshell n), eval_const, eval_const]
  push_cast
  linear_combination ((r.null b.2 : ℝ) / 4) * h

/-- **Four spins.** The differences of four-spin correlations have the value zero. -/
theorem IsSymmetricState.clusterValue_fourNull (hω : IsSymmetricState Δ a ω) (r : SegmentRecord)
    (x σ : ℝ) : clusterValue ω (SegmentRecord.termSum r.fourNullTerms x σ) = 0 := by
  rw [SegmentRecord.fourNullTerms, clusterValue_flatMap]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hy
  rw [SegmentRecord.termSum_append, map_add, hω.clusterValue_orbitMean, hω.clusterValue_orbitMean,
    hω.termValue_act (fourNullSymmetry n) (fourNull_symmetry n), eval_const, eval_const]
  push_cast
  ring

end Symmetric

end HoneycombXXZ
