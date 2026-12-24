-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripRoundingAuxList

/-!
# The bonds that meet no gate
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

namespace Rounding

variable (D : StripInput 10)

theorem cellSite_add (hW : 0 < 10) (p m : ℤ) :
    StripData.cellSite (W := 10) hW (p + 20 * m) = StripData.cellSite hW p := by
  apply Fin.ext
  simp only [StripData.cellSite]
  push_cast
  omega

/-- What membership in `bareBonds` says about the coordinates. -/
theorem of_mem_bareBonds {b : BrickBond} (hb : b ∈ bareBonds 10) :
    0 ≤ b.1 ∧ b.1 < 4 ∧ 0 ≤ b.2.1 ∧ b.2.1 < 10 ∧ (b.2.2 = true → b.2.1 + 1 < 10) := by
  simp only [bareBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hb
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩, h5, -⟩ := hb
  exact ⟨h1, h2, h3, by exact_mod_cast h4, fun h => by exact_mod_cast (h5 h).2⟩

/-- The length of the window of a bond. -/
def bondLength (b : BrickBond) : ℕ := if b.2.2 then 2 else 11

/-- The first position of a bond, moved to the first two columns. -/
def bondStart (b : BrickBond) : ℕ := 10 * (b.1 % 2).toNat + b.2.1.toNat

theorem goodList_bond {b : BrickBond} (hb : b ∈ bareBonds 10) :
    GoodList (bondSites 10 b) 2 (bondStart b) (bondLength b) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := of_mem_bareBonds hb
  have hp : bondStart b < 20 := by unfold bondStart; omega
  unfold bondSites bondLength
  cases b.2.2
  · exact goodList_horizontal _ hp
  · exact goodList_vertical _ hp

/-- The exact value of a bare bond in terms of the exact density matrix. -/
theorem bareValue_eq (a : Axis) {b : BrickBond} (hb : b ∈ bareBonds 10) :
    (stripData D).bareValue (by norm_num) a b
      = ((-1 / 4 * ∑ s : Fin 2 → Bool, ∑ t : Fin 2 → Bool,
          exact D (bondSites 10 b) 2 (bondStart b) (bondLength b) s t
            * ((realPauli a (t 0) (s 0) : ℝ) * realPauli a (t 1) (s 1)) : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := of_mem_bareBonds hb
  have hgood := goodList_bond hb
  set X : Finset BrickSite := {(b.1, b.2.1), brickEnd b} with hXdef
  let G : Fin 2 → BrickSite := ![(b.1, b.2.1), brickEnd b]
  have hne : ((b.1, b.2.1) : BrickSite) ≠ brickEnd b := by
    unfold brickEnd
    split_ifs <;> simp
  have hX : ∀ x, x ∈ X ↔ ∃ j, G j = x := fun x => by
    simp [hXdef, G, Fin.exists_fin_two, eq_comm]
  have hinj : Function.Injective G := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [G]
  obtain ⟨g, hg⟩ := exists_numbering hX hinj
  have hy : ∀ j, 0 ≤ (G j).2 := fun j => by
    fin_cases j
    · exact h3
    · change 0 ≤ (brickEnd b).2
      unfold brickEnd; split_ifs <;> simp only <;> omega
  -- the two sites in the upper strip
  have hside : SideOK G true (bondSites 10 b) (id : Fin 2 → Fin 2) (20 * (b.1 / 2)) := by
    refine ⟨fun i => ⟨by simpa using hy i, ?_⟩, fun j _ => ⟨j, rfl⟩⟩
    fin_cases i
    · change stripPosition 10 (b.1, b.2.1) = ((10 * (b.1 % 2).toNat + b.2.1.toNat : ℕ) : ℤ) + _
      simp only [stripPosition]; push_cast; omega
    · change stripPosition 10 (brickEnd b) = ((if b.2.2 then 10 * (b.1 % 2).toNat + b.2.1.toNat + 1
        else 10 * (b.1 % 2).toNat + b.2.1.toNat + 10 : ℕ) : ℤ) + _
      unfold brickEnd stripPosition
      split_ifs with hv
      · have := h5 hv; simp only; push_cast; omega
      · simp only; push_cast; omega
  obtain ⟨hup, hlen⟩ := side_window hX hside hgood
  obtain ⟨hlo, hlen0⟩ := side_empty (up := false) hX fun j => by simpa using hy j
  rw [StripData.bareValue, referenceExpect_eq D (by norm_num) X _ g hlo hup hlen0 hlen
    (fun _ => none) (idx (bondSites 10 b) 2 (bondStart b) (bondLength b))
    (fun q j => by
      have := hy j; rw [← hg] at this
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; exact absurd h.1 (not_lt.2 this))
    (fun q j => by
      have := side_index hside hgood q j
      rw [Option.map_id, id] at this
      rw [this, hg, decide_eq_true_iff])
    (fun j => by
      right
      obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := hgood
      refine ⟨⟨(bondSites 10 b).getD j 0 - bondStart b, by have := h8 j; omega⟩, (h7 _ _).2 ?_⟩
      have := (h8 j).1
      simp only; omega)]
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hskip : sval D (List.ofFn fun q : Fin 1 => mode s t ((fun _ => none : Fin 1 → Option (Fin 2)) q))
      (StripData.cellSite (W := 10) (by norm_num) 0) = 1 := sval_skip D 1 _
  have hcell : StripData.cellSite (W := 10) (by norm_num) ((bondStart b : ℤ) + 20 * (b.1 / 2))
      = StripData.cellSite (by norm_num) (bondStart b : ℤ) := cellSite_add _ _ _
  have hne' : (⟨(b.1, b.2.1), by simp [hXdef]⟩ : X) ≠ ⟨brickEnd b, by simp [hXdef]⟩ := fun h =>
    hne (congrArg Subtype.val h)
  rw [hskip, hcell, spin_pair a hne', one_mul, ← Complex.ofReal_mul]
  congr 1
  have hprod : ∏ w : X, siteFactor a (w = ⟨(b.1, b.2.1), by simp [hXdef]⟩
      ∨ w = ⟨brickEnd b, by simp [hXdef]⟩) ((t ∘ g.symm) w) ((s ∘ g.symm) w)
      = (realPauli a (t 0) (s 0) : ℝ) * realPauli a (t 1) (s 1) := by
    rw [← g.prod_comp, Fin.prod_univ_two]
    have h0 : (g 0 : X) = ⟨(b.1, b.2.1), by simp [hXdef]⟩ := Subtype.ext (hg 0)
    have h1 : (g 1 : X) = ⟨brickEnd b, by simp [hXdef]⟩ := Subtype.ext (hg 1)
    simp only [Function.comp, Equiv.symm_apply_apply, siteFactor]
    rw [ite_eq_left (Or.inl h0), ite_eq_left (Or.inr h1)]
  rw [hprod]
  change _ = -1 / 4 * (exact D (bondSites 10 b) 2 (bondStart b) (bondLength b) s t * _)
  rw [exact]
  ring

/-- The matrices of a bare bond have four entries of size one. -/
theorem sum_abs_bare (a : Axis) : ∑ s : Fin 2 → Bool, ∑ t : Fin 2 → Bool,
    |realPauli a (t 0) (s 0) * realPauli a (t 1) (s 1)| = 4 := by
  cases a <;> decide +kernel

variable {D} {χ : ℕ} {β : ℝ}

/-- The error of a bare bond is at most the error of one entry. -/
theorem bare_close (hdim : ∀ i, D.dim i ≤ χ) (hβ' : ∀ i, D.gramBound i ≤ β) (hβ : β ≤ 3) (a : Axis)
    {b : BrickBond} (hb : b ∈ bareBonds 10) :
    |((stripData D).bareValue (by norm_num) a b).re
      - -(D.bareSum (by norm_num) a b : ℝ) / (4 * 2 ^ 58)| ≤ entryBound χ β := by
  have hgood := goodList_bond hb
  rw [bareValue_eq D a hb, Complex.ofReal_re]
  have h1 : -1 / 4 * ∑ s : Fin 2 → Bool, ∑ t : Fin 2 → Bool,
          exact D (bondSites 10 b) 2 (bondStart b) (bondLength b) s t
            * ((realPauli a (t 0) (s 0) : ℝ) * realPauli a (t 1) (s 1))
        - -(D.bareSum (by norm_num) a b : ℝ) / (4 * 2 ^ 58)
      = 1 / 4 * ∑ s : Fin 2 → Bool, ∑ t : Fin 2 → Bool,
          ((D.reduced (by norm_num) (bondSites 10 b) (spinCode s) (spinCode t) : ℝ) / 2 ^ 58
            - exact D (bondSites 10 b) 2 (bondStart b) (bondLength b) s t)
            * ((realPauli a (t 0) (s 0) : ℝ) * realPauli a (t 1) (s 1)) := by
    rw [StripInput.bareSum]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    have h2 : ∑ s : Fin 2 → Bool, ∑ t : Fin 2 → Bool,
        (D.reduced (by norm_num) (bondSites 10 b) (spinCode s) (spinCode t) : ℝ) / 2 ^ 58
          * ((realPauli a (t 0) (s 0) : ℝ) * realPauli a (t 1) (s 1))
        = (∑ s : Fin 2 → Bool, ∑ t : Fin 2 → Bool,
          (D.reduced (by norm_num) (bondSites 10 b) (spinCode s) (spinCode t) : ℝ)
          * ((realPauli a (t 0) (s 0) : ℝ) * realPauli a (t 1) (s 1))) / 2 ^ 58 := by
      simp only [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]; ring
  rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have h3 : |∑ s : Fin 2 → Bool, ∑ t : Fin 2 → Bool,
      ((D.reduced (by norm_num) (bondSites 10 b) (spinCode s) (spinCode t) : ℝ) / 2 ^ 58
        - exact D (bondSites 10 b) 2 (bondStart b) (bondLength b) s t)
        * ((realPauli a (t 0) (s 0) : ℝ) * realPauli a (t 1) (s 1))|
      ≤ ∑ s : Fin 2 → Bool, ∑ t : Fin 2 → Bool, entryBound χ β
        * |(realPauli a (t 0) (s 0) : ℝ) * realPauli a (t 1) (s 1)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_reduced_sub_le hdim hβ' hβ hgood s t) (abs_nonneg _)
  have h4 : ∑ s : Fin 2 → Bool, ∑ t : Fin 2 → Bool, entryBound χ β
        * |(realPauli a (t 0) (s 0) : ℝ) * realPauli a (t 1) (s 1)| = entryBound χ β * 4 := by
    simp only [← Finset.mul_sum]
    congr 1
    exact_mod_cast sum_abs_bare a
  rw [h4] at h3
  linarith

end Rounding

end HoneycombXXZ
