-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripRoundingAuxExpect

/-!
# The position lists of the strip of width ten and their finite checks
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

namespace Rounding

/-- The number of the spin that sits `q` sites behind the position `lo`, if any. -/
def idx (ps : List ℕ) (k lo n : ℕ) (q : Fin n) : Option (Fin k) :=
  (List.finRange k).find? fun j => decide (ps.getD j 0 = lo + q)

/-- The finite facts about a list `ps` of `k` positions inside the window `lo ≤ p < lo + n`. -/
def GoodList (ps : List ℕ) (k lo n : ℕ) : Prop :=
  (sortNat ps).headD 0 = lo ∧
  (sortNat ps).getLastD 0 + 1 ≤ lo + n ∧ n ≤ 50 ∧
  ((sortNat ps).take (((sortNat ps).length + 1) / 2)).getLastD 0
    ≤ (sortNat ps).getLastD 0 ∧
  lo ≤ ((sortNat ps).take
    (((sortNat ps).length + 1) / 2)).getLastD 0 ∧
  (∀ s : Fin k → Bool, readDigits ps (sortNat ps) (spinCode s)
    = List.ofFn fun q : Fin n => (idx ps k lo n q).map s) ∧
  (∀ (q : Fin n) (j : Fin k), idx ps k lo n q = some j ↔ ps.getD j 0 = lo + q) ∧
  (∀ j : Fin k, lo ≤ ps.getD j 0 ∧ ps.getD j 0 < lo + n) ∧
  (∃ j : Fin k, ps.getD j 0 = lo) ∧ ∃ j : Fin k, ps.getD j 0 + 1 = lo + n

instance (ps : List ℕ) (k lo n : ℕ) : Decidable (GoodList ps k lo n) := by
  unfold GoodList; infer_instance

theorem goodList_vertical : ∀ p < 20, GoodList [p, p + 1] 2 p 2 := by decide +kernel

theorem goodList_horizontal : ∀ p < 20, GoodList [p, p + 10] 2 p 11 := by decide +kernel

theorem goodList_side : GoodList (sideSites 10 false) 4 19 21 ∧ GoodList (sideSites 10 true) 4 10 21 := by
  decide +kernel

theorem zipModes_ofFn {k n : ℕ} (I : Fin n → Option (Fin k)) (s t : Fin k → Bool) :
    zipModes (List.ofFn fun q => (I q).map s) (List.ofFn fun q => (I q).map t)
      = List.ofFn fun q => mode s t (I q) := by
  apply List.ext_getElem
  · simp [zipModes]
  · intro j h1 h2
    simp only [zipModes, List.getElem_zipWith, List.getElem_ofFn]
    cases I _ <;> rfl

section Data

variable (D : StripInput 10)

/-- The exact density matrix of the spins at the positions of a list. -/
def exact (ps : List ℕ) (k lo n : ℕ) (s t : Fin k → Bool) : ℝ :=
  sval D (List.ofFn fun q => mode s t (idx ps k lo n q))
    (StripData.cellSite (W := 10) (by norm_num) (lo : ℤ))

/-- The bound of the error of an entry. -/
def entryBound (χ β : ℝ) : ℝ := entryErr χ ((stepErr χ β)^[50] 0)

variable {D} {χ : ℕ} {β : ℝ}

theorem entryErr_mono {χ E E' : ℝ} (h0 : 0 ≤ E) (h : E ≤ E') : entryErr χ E ≤ entryErr χ E' := by
  unfold entryErr; gcongr

/-- Every computed entry differs from the exact one at most by `entryBound`. -/
theorem abs_reduced_sub_le (hdim : ∀ i, D.dim i ≤ χ) (hb : ∀ i, D.gramBound i ≤ β) (hβ : β ≤ 3)
    {ps : List ℕ} {k lo n : ℕ} (h : GoodList ps k lo n) (s t : Fin k → Bool) :
    |(D.reduced (by norm_num) ps (spinCode s) (spinCode t) : ℝ) / 2 ^ 58 - exact D ps k lo n s t|
      ≤ entryBound χ β := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  have hχ1 : (1 : ℝ) ≤ χ := by
    have := (dim_pos D 0).trans_le (hdim 0)
    exact_mod_cast this
  have hβ0 : 0 ≤ β := (gramBound_nonneg D 0).trans (hb 0)
  have hsort : ps.mergeSort (· ≤ ·) = sortNat ps := mergeSort_eq_sortNat ps
  have key := reduced_close (siteData D) (χ := χ) (β := β) (fun _ _ => rfl)
    (fun i => by exact_mod_cast hdim i) hχ1 hb hβ0 hβ (by norm_num) hsort (n := n)
    (by rw [h1]; exact h2) h4 (by rw [h1]; exact h5) (spinCode s) (spinCode t)
  rw [h6 s, h6 t, zipModes_ofFn, h1] at key
  refine key.trans (entryErr_mono (iterate_stepErr_nonneg (by positivity) hβ0 le_rfl _) ?_)
  exact iterate_stepErr_mono (by positivity) hβ0 le_rfl h3

variable (D) in
/-- An idle strip contributes the factor one. -/
theorem sval_skip (n : ℕ) (i : Fin (2 * 10)) :
    sval D (List.ofFn fun _ : Fin n => Mode.skip) i = 1 := by
  rw [sval, ← ip_obs, obs_skip]
  have h4 : ip (refState D i) 1 = ∑ x, (D.weight i x : ℝ) / 2 ^ 58 := by
    rw [ip_comm, ip_eq_trace, transpose_one, Matrix.one_mul, refState, trace_diagonal]
  rw [h4, ← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
  exact_mod_cast D.weight_sum i

theorem trB_exact {ps : List ℕ} {k lo n : ℕ} (h : GoodList ps k lo n) :
    TrB (exact D ps k lo n) 1 := by
  obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := h
  refine trB_sval D (I := idx ps k lo n) (pos := fun j => ⟨ps.getD j 0 - lo, by
    have := h8 j; omega⟩) (fun q j => ?_) _
  rw [h7]
  have := (h8 j).1
  constructor
  · intro h; ext; simp only; omega
  · intro h; have := congrArg Fin.val h; simp only at this; omega

end Data

/-! ### The sites of a set in one strip -/

section Sides

variable {K : Type} [Fintype K] [DecidableEq K] {X : Finset BrickSite} {G : K → BrickSite}
  (hX : ∀ x, x ∈ X ↔ ∃ j, G j = x)

/-- The sites of `X` in the strip `up` are those of the list `ps`, moved by `shift`. -/
def SideOK (G : K → BrickSite) (up : Bool) (ps : List ℕ) {k : ℕ} (f : Fin k → K) (shift : ℤ) : Prop :=
  (∀ i, decide (0 ≤ (G (f i)).2) = up ∧ stripPosition 10 (G (f i)) = (ps.getD i 0 : ℕ) + shift) ∧
  ∀ j, decide (0 ≤ (G j).2) = up → ∃ i, f i = j

include hX

theorem side_window {up : Bool} {ps : List ℕ} {k lo n : ℕ} {f : Fin k → K} {shift : ℤ}
    (hs : SideOK G up ps f shift) (h : GoodList ps k lo n) :
    sInf (positions 10 X up) = lo + shift ∧ spanLength 10 X up = n := by
  obtain ⟨-, -, -, -, -, -, -, h8, ⟨i, hi⟩, i', hi'⟩ := h
  have hmem : ∀ p, p ∈ positions 10 X up ↔ ∃ i : Fin k, p = (ps.getD i 0 : ℕ) + shift := fun p => by
    constructor
    · rintro ⟨u, hu, hside, rfl⟩
      obtain ⟨j, rfl⟩ := (hX u).1 hu
      obtain ⟨i, rfl⟩ := hs.2 j hside
      exact ⟨i, (hs.1 i).2⟩
    · rintro ⟨i, rfl⟩
      exact ⟨G (f i), (hX _).2 ⟨_, rfl⟩, (hs.1 i).1, (hs.1 i).2.symm⟩
  have h1 : IsLeast (positions 10 X up) (lo + shift) := by
    refine ⟨(hmem _).2 ⟨i, by rw [hi]⟩, fun p hp => ?_⟩
    obtain ⟨j, rfl⟩ := (hmem p).1 hp
    have := (h8 j).1; omega
  have h2 : IsGreatest (positions 10 X up) (lo + n - 1 + shift) := by
    refine ⟨(hmem _).2 ⟨i', by omega⟩, fun p hp => ?_⟩
    obtain ⟨j, rfl⟩ := (hmem p).1 hp
    have := (h8 j).2; omega
  refine ⟨h1.csInf_eq, ?_⟩
  rw [spanLength, h1.csInf_eq, h2.csSup_eq]
  have := h8 i
  omega

omit [Fintype K] [DecidableEq K] hX in
theorem side_index {up : Bool} {ps : List ℕ} {k lo n : ℕ} {f : Fin k → K} {shift : ℤ}
    (hs : SideOK G up ps f shift) (h : GoodList ps k lo n) (q : Fin n) (j : K) :
    (idx ps k lo n q).map f = some j ↔
      (decide (0 ≤ (G j).2) = up ∧ stripPosition 10 (G j) = lo + shift + (q : ℕ)) := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := h
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have h1 := (h7 q i).1 hi
    refine ⟨(hs.1 i).1, ?_⟩
    rw [(hs.1 i).2, h1]; push_cast; ring
  · rintro ⟨h1, h2⟩
    obtain ⟨i, rfl⟩ := hs.2 j h1
    refine ⟨i, (h7 q i).2 ?_, rfl⟩
    rw [(hs.1 i).2] at h2; omega

omit [Fintype K] [DecidableEq K] in
theorem side_empty {up : Bool} (h : ∀ j, decide (0 ≤ (G j).2) ≠ up) :
    sInf (positions 10 X up) = 0 ∧ spanLength 10 X up = 1 := by
  have h1 : positions 10 X up = ∅ := by
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, hu, hside, -⟩
    obtain ⟨j, rfl⟩ := (hX u).1 hu
    exact h j hside
  rw [spanLength, h1]
  simp

omit [Fintype K] [DecidableEq K] in
theorem exists_numbering (hinj : Function.Injective G) : ∃ g : K ≃ X, ∀ j, (g j : BrickSite) = G j :=
  ⟨Equiv.ofBijective (fun j => ⟨G j, (hX _).2 ⟨j, rfl⟩⟩)
    ⟨fun i j h => hinj (congrArg Subtype.val h), fun x => by
      obtain ⟨j, hj⟩ := (hX x).1 x.2
      exact ⟨j, Subtype.ext hj⟩⟩, fun _ => rfl⟩

end Sides

theorem mode_map {K K' : Type*} (f : K' → K) (s t : K → Bool) (o : Option K') :
    mode s t (o.map f) = mode (s ∘ f) (t ∘ f) o := by cases o <;> rfl

/-! ### The product of two spin operators -/

theorem spin_apply {V : Type*} [DecidableEq V] [Fintype V] (a : Axis) (u : V) (σ τ : V → Bool) :
    spin a u σ τ = if ∀ w, w ≠ u → σ w = τ w then spinMatrix a (σ u) (τ u) else 0 := by
  have h : (∀ w, w ∉ Set.range (fun _ : Unit => u) → σ w = τ w) ↔ ∀ w, w ≠ u → σ w = τ w := by
    simp [eq_comm]
  by_cases h1 : ∀ w, w ≠ u → σ w = τ w
  · rw [ite_eq_left h1]; exact embed_apply_of _ _ (h.2 h1)
  · rw [ite_eq_right h1]; exact embed_apply_of_not _ _ (mt h.1 h1)

theorem frameSign_mul (a : Axis) (x y x' y' : Bool) :
    frameSign a * (spinMatrix a x y * spinMatrix a x' y')
      = ((-1 / 4 * ((realPauli a x y : ℝ) * realPauli a x' y') : ℝ) : ℂ) := by
  cases a <;> cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [frameSign, spinMatrix, realPauli] <;> ring_nf <;> simp <;> ring

/-- The factor of one site in the product of two spin operators. -/
def siteFactor (a : Axis) (inside : Prop) [Decidable inside] (x y : Bool) : ℝ :=
  if inside then (realPauli a x y : ℝ) else if x = y then 1 else 0

/-- The product of two spin operators with the sign of the frame, as a product over all sites. -/
theorem spin_pair {V : Type*} [Fintype V] [DecidableEq V] (a : Axis) {u v : V} (huv : u ≠ v)
    (σ τ : V → Bool) : (frameSign a • (spin a u * spin a v)) σ τ
      = ((-1 / 4 * ∏ w, siteFactor a (w = u ∨ w = v) (σ w) (τ w) : ℝ) : ℂ) := by
  rw [Matrix.smul_apply, mul_apply, smul_eq_mul]
  have h1 : ∑ ρ, spin a u σ ρ * spin a v ρ τ
      = if ∀ w, w ≠ u → w ≠ v → σ w = τ w then
          spinMatrix a (σ u) (τ u) * spinMatrix a (σ v) (τ v) else 0 := by
    rw [Finset.sum_eq_single (Function.update σ u (τ u))]
    · rw [spin_apply, spin_apply, ite_eq_left fun w hw => by simp [hw]]
      have h2 : (∀ w, w ≠ v → Function.update σ u (τ u) w = τ w)
          ↔ ∀ w, w ≠ u → w ≠ v → σ w = τ w := by
        constructor
        · intro h w hu hv; have := h w hv; rwa [Function.update_of_ne hu] at this
        · intro h w hv
          by_cases hu : w = u
          · subst hu; simp
          · rw [Function.update_of_ne hu]; exact h w hu hv
      simp only [h2, Function.update_self, Function.update_of_ne huv.symm]
      split_ifs <;> simp
    · intro ρ _ hρ
      rw [spin_apply, spin_apply]
      by_cases h2 : ∀ w, w ≠ u → σ w = ρ w
      · rw [ite_eq_right (c := ∀ w, w ≠ v → ρ w = τ w), mul_zero]
        intro h3
        refine hρ (funext fun w => ?_)
        by_cases hu : w = u
        · subst hu; rw [Function.update_self]; exact h3 w huv
        · rw [Function.update_of_ne hu]; exact (h2 w hu).symm
      · rw [ite_eq_right h2, zero_mul]
    · simp
  rw [h1]
  by_cases h : ∀ w, w ≠ u → w ≠ v → σ w = τ w
  · rw [ite_eq_left h, frameSign_mul, Fintype.prod_eq_mul u v huv]
    · simp [siteFactor]
    · rintro w ⟨hu, hv⟩
      simp [siteFactor, hu, hv, h w hu hv]
  · rw [ite_eq_right h, mul_zero]
    push Not at h
    obtain ⟨w, hu, hv, hw⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [siteFactor, hu, hv, hw])]
    simp

end Rounding

end HoneycombXXZ
