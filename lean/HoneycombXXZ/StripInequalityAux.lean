-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.BondReflection
public import HoneycombXXZ.Strips
public import HoneycombXXZ.TorusEnergy
public import HoneycombXY.GaussianDomination

/-!
# The reflection of the diamond domain at a pair of antipodal mirror lines

Auxiliary facts for the strip inequality: site fields on the periodic domain, the mirror map and
the left half on the periodic domain, and the action of the reflections on the words of strips.
-/

@[expose] public section

open scoped Matrix
open Filter Topology HoneycombXY

noncomputable section

namespace HoneycombXXZ

section Arithmetic

theorem emod_eq_of_dvd_sub {m x y : ℤ} (h : m ∣ y - x) : x % m = y % m :=
  Int.modEq_iff_dvd.2 h

theorem neg_one_sub_emod {m : ℤ} (hm : 0 < m) (x : ℤ) : (-1 - x) % m = m - 1 - x % m := by
  have h1 := Int.emod_nonneg x hm.ne'
  have h2 := Int.emod_lt_of_pos x hm
  have h3 : (-1 - x) % m = (m - 1 - x % m) % m := by
    apply emod_eq_of_dvd_sub
    refine ⟨x / m + 1, ?_⟩
    rw [Int.emod_def]; ring
  rw [h3, Int.emod_eq_of_lt (by omega) (by omega)]

/-- The point reflection exchanges the two halves of the residues modulo `2 n`. -/
theorem decide_half_neg {n : ℕ} (hn : 0 < n) (x : ℤ) :
    decide ((-1 - x) % (2 * n : ℤ) < n) = !decide (x % (2 * n : ℤ) < n) := by
  have hm : (0 : ℤ) < 2 * n := by omega
  rw [neg_one_sub_emod hm, ← decide_not, decide_eq_decide]
  omega

/-- Two neighbouring residues lie in different halves only at multiples of `n`. -/
theorem exists_eq_mul_of_half_ne {n : ℕ} (hn : 0 < n) (x : ℤ)
    (h : ¬ decide (x % (2 * n : ℤ) < n) = decide ((x + 1) % (2 * n : ℤ) < n)) :
    ∃ q : ℤ, x + 1 = n * q := by
  have hm : (0 : ℤ) < 2 * n := by omega
  have h1 := Int.emod_nonneg x hm.ne'
  have h2 := Int.emod_lt_of_pos x hm
  have h3 := Int.emod_def x (2 * n : ℤ)
  by_cases ha : x % (2 * n : ℤ) = n - 1
  · exact ⟨2 * (x / (2 * n)) + 1, by rw [h3] at ha; linear_combination ha⟩
  by_cases hb : x % (2 * n : ℤ) = 2 * n - 1
  · exact ⟨2 * (x / (2 * n)) + 2, by rw [h3] at hb; linear_combination hb⟩
  refine absurd ?_ h
  have h4 : (x + 1) % (2 * n : ℤ) = x % (2 * n : ℤ) + 1 := by
    rw [← Int.emod_eq_of_lt (a := x % (2 * n : ℤ) + 1) (b := 2 * n) (by omega) (by omega)]
    apply emod_eq_of_dvd_sub
    exact ⟨-(x / (2 * n)), by rw [h3]; ring⟩
  rw [h4, decide_eq_decide]
  omega

end Arithmetic

section Descend

variable (D : PeriodicDomain)

/-- A periodic site field as a field on the periodic domain, read off at representatives. -/
def descend (f : Site → ℝ) (u : SiteOf D.Torus) : ℝ := f (Quotient.out u.1, u.2)

theorem exists_out_eq (c : Cell) :
    ∃ d ∈ D.periods, Quotient.out (QuotientAddGroup.mk c : D.Torus) = c + d := by
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk_out_eq_add D.periods c
  exact ⟨d, d.2, hd⟩

theorem descend_mk {f : Site → ℝ} (hf : D.IsPeriodic f) (c : Cell) (s : Bool) :
    descend D f (QuotientAddGroup.mk c, s) = f (c, s) := by
  obtain ⟨d, hd, h⟩ := exists_out_eq D c
  simp only [descend, h]
  exact hf d hd c s

end Descend

section Mirror

variable {n : ℕ} (hn : 0 < n)

theorem mem_periods_diamondDomain {x : Cell} :
    x ∈ (diamondDomain n hn).periods ↔ (2 * n : ℤ) ∣ x.1 + x.2 ∧ (2 * n : ℤ) ∣ x.1 - x.2 :=
  Iff.rfl

theorem stripOf_add (c d : Cell) (s : Bool) :
    stripOf (c + d, s) = stripOf (c, s) + (d.1 + d.2) := by
  simp only [stripOf, Prod.fst_add, Prod.snd_add]; ring

/-- The linear part of the mirror map on the cells. -/
def flipCell : Cell →+ Cell where
  toFun c := (-c.2, -c.1)
  map_zero' := by simp
  map_add' x y := by
    ext
    · simp only [Prod.snd_add, Prod.mk_add_mk]; ring
    · simp only [Prod.fst_add, Prod.mk_add_mk]; ring

theorem flipCell_apply (c : Cell) : flipCell c = (-c.2, -c.1) := rfl

/-- The linear part of the mirror map on the periodic domain. -/
def flipTorus : (diamondDomain n hn).Torus →+ (diamondDomain n hn).Torus :=
  QuotientAddGroup.map _ _ flipCell (by
    intro x hx
    obtain ⟨h1, h2⟩ := (mem_periods_diamondDomain hn).1 hx
    refine (mem_periods_diamondDomain hn).2 ⟨?_, ?_⟩
    · rw [flipCell_apply, show -x.2 + -x.1 = -(x.1 + x.2) by ring]; exact h1.neg_right
    · rw [flipCell_apply, show -x.2 - -x.1 = x.1 - x.2 by ring]; exact h2)

theorem flipTorus_mk (c : Cell) :
    flipTorus hn (QuotientAddGroup.mk c) = QuotientAddGroup.mk (flipCell c) := rfl

/-- The mirror map on the sites of the periodic domain. -/
def torusMirror (κ : ℤ) (u : SiteOf (diamondDomain n hn).Torus) :
    SiteOf (diamondDomain n hn).Torus :=
  (QuotientAddGroup.mk (κ, κ) + flipTorus hn u.1, !u.2)

theorem torusMirror_mk (κ : ℤ) (c : Cell) (s : Bool) :
    torusMirror hn κ (QuotientAddGroup.mk c, s)
      = (QuotientAddGroup.mk (mirrorSite κ (c, s)).1, !s) := by
  simp only [torusMirror, flipTorus_mk, ← QuotientAddGroup.mk_add, flipCell_apply, mirrorSite,
    Prod.mk_add_mk, sub_eq_add_neg]

/-- The left half: the `n` strips that start with the strip `k`. -/
def torusLeft (k : ℤ) (u : SiteOf (diamondDomain n hn).Torus) : Bool :=
  decide ((stripOf (Quotient.out u.1, u.2) - k) % (2 * n : ℤ) < n)

theorem torusLeft_mk (k : ℤ) (c : Cell) (s : Bool) :
    torusLeft hn k (QuotientAddGroup.mk c, s)
      = decide ((stripOf (c, s) - k) % (2 * n : ℤ) < n) := by
  obtain ⟨d, hd, h⟩ := exists_out_eq (diamondDomain n hn) c
  obtain ⟨q, hq⟩ := ((mem_periods_diamondDomain hn).1 hd).1
  have h1 : (stripOf (c + d, s) - k) % (2 * n : ℤ) = (stripOf (c, s) - k) % (2 * n : ℤ) := by
    apply emod_eq_of_dvd_sub
    rw [stripOf_add, hq]
    exact ⟨-q, by ring⟩
  simp only [torusLeft, h, h1]

/-- The mirror exchanges the bond directions `1` and `2`. -/
def flipDir : Fin 3 → Fin 3 := ![0, 2, 1]

theorem flipDir_flipDir (α : Fin 3) : flipDir (flipDir α) = α := by
  fin_cases α <;> rfl

theorem flipCell_step (α : Fin 3) : flipCell (step α) + step (flipDir α) = 0 := by
  fin_cases α <;> simp [flipCell_apply, step, flipDir]

/-- The bonds of the diamond domain with the reflection at the mirror lines between the strips
`k - 1` and `k`, and between the strips `k - 1 + n` and `k + n`. -/
def diamondBonds (k : ℤ) :
    ReflectedBonds (diamondDomain n hn).Torus ((diamondDomain n hn).Torus × Fin 3) where
  aEnd b := (b.1, false)
  bEnd b := (b.1 + QuotientAddGroup.mk (step b.2), true)
  aEnd_snd _ := rfl
  bEnd_snd _ := rfl
  mirror := torusMirror hn (k - 1)
  mirror_mirror := by
    rintro ⟨c, s⟩
    induction c using QuotientAddGroup.induction_on with
    | H c => simp [torusMirror_mk, mirrorSite]
  mirror_snd _ := rfl
  mirrorBond b :=
    ((torusMirror hn (k - 1) (b.1 + QuotientAddGroup.mk (step b.2), true)).1, flipDir b.2)
  aEnd_mirrorBond _ := rfl
  bEnd_mirrorBond := by
    rintro ⟨c, α⟩
    induction c using QuotientAddGroup.induction_on with
    | H c =>
      simp only [torusMirror, map_add, flipTorus_mk, Bool.not_false]
      rw [add_assoc, add_assoc, ← QuotientAddGroup.mk_add _ (flipCell (step α)), flipCell_step]
      simp
  mirrorBond_mirrorBond := by
    rintro ⟨c, α⟩
    induction c using QuotientAddGroup.induction_on with
    | H c =>
      refine Prod.ext ?_ (flipDir_flipDir α)
      simp only [torusMirror, ← QuotientAddGroup.mk_add, flipTorus_mk]
      congr 1
      fin_cases α <;> ext <;> simp [flipCell_apply, step, flipDir] <;> ring
  left := torusLeft hn k
  left_mirror := by
    rintro ⟨c, s⟩
    induction c using QuotientAddGroup.induction_on with
    | H c =>
      rw [torusMirror_mk, torusLeft_mk, torusLeft_mk, ← decide_half_neg hn]
      have h := stripOf_mirrorSite (k - 1) (c, s)
      rw [show ((mirrorSite (k - 1) (c, s)).1, !s) = mirrorSite (k - 1) (c, s) from rfl, h]
      rw [show 2 * (k - 1) + 1 - stripOf (c, s) - k = -1 - (stripOf (c, s) - k) by ring]
  inside_or_crossing := by
    rintro ⟨c, α⟩
    induction c using QuotientAddGroup.induction_on with
    | H c =>
      simp only [← QuotientAddGroup.mk_add, torusLeft_mk, torusMirror_mk, stripOf_add]
      by_cases hα : α = 0
      · -- a bond of direction `0` joins two neighbouring strips
        subst hα
        have h1 : stripOf (c, true) + ((step 0).1 + (step 0).2) - k
            = (stripOf (c, false) - k) + 1 := by
          simp [stripOf, step]; ring
        rw [h1]
        refine or_iff_not_imp_left.2 fun h => ?_
        obtain ⟨q, hq⟩ := exists_eq_mul_of_half_ne hn _ h
        refine Prod.ext ?_ rfl
        refine (QuotientAddGroup.eq.2 ?_)
        have h2 : stripOf (c, false) = c.1 + c.2 := by simp [stripOf]
        rw [h2] at hq
        refine (mem_periods_diamondDomain hn).2 ⟨⟨-q, ?_⟩, ⟨0, ?_⟩⟩
        · simp only [mirrorSite, step, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
            Matrix.cons_val_zero]
          linear_combination (-2 : ℤ) * hq
        · simp only [mirrorSite, step, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
            Matrix.cons_val_zero]
          ring
      · -- the other bonds lie inside one strip
        left
        have h1 : stripOf (c, true) + ((step α).1 + (step α).2) = stripOf (c, false) := by
          fin_cases α
          · exact absurd rfl hα
          · simp [stripOf, step]
          · simp [stripOf, step]
        rw [h1]

end Mirror

section Words

variable {n : ℕ} (hn : 0 < n)

theorem stripIndex_val (u : Site) : ((stripIndex n hn u : ℕ) : ℤ) = stripOf u % (2 * n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

/-- The strip number in the coordinates that start at the strip `k`. -/
theorem shiftedIndex_val (k : Fin (2 * n)) (u : Site) :
    ((((stripIndex n hn u : ℕ) + (2 * n - (k : ℕ))) % (2 * n) : ℕ) : ℤ)
      = (stripOf u - (k : ℕ)) % (2 * n : ℤ) := by
  have hk : (k : ℕ) ≤ 2 * n := k.isLt.le
  push_cast [Nat.cast_sub hk, stripIndex_val]
  apply emod_eq_of_dvd_sub
  exact ⟨stripOf u / (2 * n) - 1, by rw [Int.emod_def]; ring⟩

/-- Shifting back gives the strip itself. -/
theorem unshift_same (k : Fin (2 * n)) (u : Site) {j : ℕ}
    (hj : (j : ℤ) = (stripOf u - (k : ℕ)) % (2 * n : ℤ)) :
    (j + (k : ℕ)) % (2 * n) = (stripIndex n hn u : ℕ) := by
  zify
  rw [stripIndex_val, hj]
  apply emod_eq_of_dvd_sub
  exact ⟨(stripOf u - (k : ℕ)) / (2 * n), by rw [Int.emod_def]; ring⟩

/-- Shifting back the reflected index gives the mirror image of the strip. -/
theorem unshift_mirror (k : Fin (2 * n)) (u : Site) {j : ℕ} (hj2 : j < 2 * n)
    (hj : (j : ℤ) = (stripOf u - (k : ℕ)) % (2 * n : ℤ)) :
    (2 * n - 1 - j + (k : ℕ)) % (2 * n)
      = (stripIndex n hn (mirrorSite ((k : ℕ) - 1) u) : ℕ) := by
  have h1 : ((2 * n - 1 - j : ℕ) : ℤ) = 2 * n - 1 - j := by omega
  refine Nat.cast_injective (R := ℤ) ?_
  rw [stripIndex_val, stripOf_mirrorSite, Int.natCast_mod, Nat.cast_add, h1, hj]
  push_cast
  apply emod_eq_of_dvd_sub
  exact ⟨-((stripOf u - (k : ℕ)) / (2 * n)) - 1, by rw [Int.emod_def]; ring⟩

/-- The word reflected from the left half: a strip of the right half gets the letter of its mirror
image. -/
theorem leftReflectAt_stripIndex {Alph : Type*} (k : Fin (2 * n)) (w : Fin (2 * n) → Alph)
    (u : Site) :
    leftReflectAt hn k w (stripIndex n hn u)
      = if (stripOf u - (k : ℕ)) % (2 * n : ℤ) < n then w (stripIndex n hn u)
        else w (stripIndex n hn (mirrorSite ((k : ℕ) - 1) u)) := by
  have hj := shiftedIndex_val hn k u
  have hj2 : ((stripIndex n hn u : ℕ) + (2 * n - (k : ℕ))) % (2 * n) < 2 * n :=
    Nat.mod_lt _ (by omega)
  rw [← hj]
  change leftReflect (cyclicShift hn k w) ⟨_, hj2⟩ = _
  unfold leftReflect cyclicShift
  by_cases h : ((stripIndex n hn u : ℕ) + (2 * n - (k : ℕ))) % (2 * n) < n
  · rw [dite_eq_left h, ite_eq_left (by exact_mod_cast h)]
    exact congrArg w (Fin.ext (unshift_same hn k u hj))
  · rw [dite_eq_right h, ite_eq_right (by exact_mod_cast h)]
    exact congrArg w (Fin.ext (unshift_mirror hn k u hj2 hj))

/-- The word reflected from the right half. -/
theorem rightReflectAt_stripIndex {Alph : Type*} (k : Fin (2 * n)) (w : Fin (2 * n) → Alph)
    (u : Site) :
    rightReflectAt hn k w (stripIndex n hn u)
      = if (stripOf u - (k : ℕ)) % (2 * n : ℤ) < n then
          w (stripIndex n hn (mirrorSite ((k : ℕ) - 1) u))
        else w (stripIndex n hn u) := by
  have hj := shiftedIndex_val hn k u
  have hj2 : ((stripIndex n hn u : ℕ) + (2 * n - (k : ℕ))) % (2 * n) < 2 * n :=
    Nat.mod_lt _ (by omega)
  rw [← hj]
  change rightReflect (cyclicShift hn k w) ⟨_, hj2⟩ = _
  unfold rightReflect cyclicShift
  by_cases h : ((stripIndex n hn u : ℕ) + (2 * n - (k : ℕ))) % (2 * n) < n
  · rw [dite_eq_left h, ite_eq_left (by exact_mod_cast h)]
    exact congrArg w (Fin.ext (unshift_mirror hn k u hj2 hj))
  · rw [dite_eq_right h, ite_eq_right (by exact_mod_cast h)]
    exact congrArg w (Fin.ext (unshift_same hn k u hj))

theorem wordField_mirrorSite (h : Site → ℝ) (w : Fin (2 * n) → Fin (2 * n)) (κ : ℤ) (u : Site) :
    wordField n hn h w (mirrorSite κ u)
      = h (unfoldSite (w (stripIndex n hn (mirrorSite κ u))) (foldSite u)) := by
  rw [wordField, foldSite_mirrorSite]

/-- The field of a word at the mirror image of a site of the periodic domain. -/
theorem descend_wordField_torusMirror {h : Site → ℝ} (hh : (diamondDomain n hn).IsPeriodic h)
    (w : Fin (2 * n) → Fin (2 * n)) (κ : ℤ) (c : Cell) (s : Bool) :
    descend (diamondDomain n hn) (wordField n hn h w)
        (torusMirror hn κ (QuotientAddGroup.mk c, s))
      = h (unfoldSite (w (stripIndex n hn (mirrorSite κ (c, s)))) (foldSite (c, s))) := by
  rw [torusMirror_mk, descend_mk _ (isPeriodic_wordField hn hh w)]
  exact wordField_mirrorSite hn h w κ (c, s)

/-- The reflected field on the periodic domain belongs to the reflected word (left half). -/
theorem descend_leftReflectAt {h : Site → ℝ} (hh : (diamondDomain n hn).IsPeriodic h)
    (w : Fin (2 * n) → Fin (2 * n)) (k : Fin (2 * n)) :
    descend (diamondDomain n hn) (wordField n hn h (leftReflectAt hn k w))
      = (diamondBonds hn (k : ℕ)).reflectLeft
          (descend (diamondDomain n hn) (wordField n hn h w)) := by
  funext u
  obtain ⟨c, s⟩ := u
  induction c using QuotientAddGroup.induction_on with
  | H c =>
    rw [descend_mk _ (isPeriodic_wordField hn hh _), ReflectedBonds.reflectLeft]
    change _ = if torusLeft hn (k : ℕ) (QuotientAddGroup.mk c, s) then _
      else descend (diamondDomain n hn) (wordField n hn h w)
        (torusMirror hn ((k : ℕ) - 1) (QuotientAddGroup.mk c, s))
    rw [descend_wordField_torusMirror hn hh, descend_mk _ (isPeriodic_wordField hn hh w),
      torusLeft_mk, wordField, leftReflectAt_stripIndex, wordField]
    by_cases hc : (stripOf (c, s) - (k : ℕ)) % (2 * n : ℤ) < n <;> simp [hc]

/-- The reflected field on the periodic domain belongs to the reflected word (right half). -/
theorem descend_rightReflectAt {h : Site → ℝ} (hh : (diamondDomain n hn).IsPeriodic h)
    (w : Fin (2 * n) → Fin (2 * n)) (k : Fin (2 * n)) :
    descend (diamondDomain n hn) (wordField n hn h (rightReflectAt hn k w))
      = (diamondBonds hn (k : ℕ)).reflectRight
          (descend (diamondDomain n hn) (wordField n hn h w)) := by
  funext u
  obtain ⟨c, s⟩ := u
  induction c using QuotientAddGroup.induction_on with
  | H c =>
    rw [descend_mk _ (isPeriodic_wordField hn hh _), ReflectedBonds.reflectRight]
    change _ = if torusLeft hn (k : ℕ) (QuotientAddGroup.mk c, s) then
        descend (diamondDomain n hn) (wordField n hn h w)
          (torusMirror hn ((k : ℕ) - 1) (QuotientAddGroup.mk c, s))
      else _
    rw [descend_wordField_torusMirror hn hh, descend_mk _ (isPeriodic_wordField hn hh w),
      torusLeft_mk, wordField, rightReflectAt_stripIndex, wordField]
    by_cases hc : (stripOf (c, s) - (k : ℕ)) % (2 * n : ℤ) < n <;> simp [hc]

/-- The bond system gives the Hamiltonian of the periodic domain. -/
theorem diamondBonds_hamiltonian (k : ℤ) (Δ : ℝ) (a : Comp)
    (f : SiteOf (diamondDomain n hn).Torus → ℝ) :
    (diamondBonds hn k).hamiltonian Δ a f
      = torusHamiltonian (QuotientAddGroup.mk' (diamondDomain n hn).periods) Δ a f := by
  rw [ReflectedBonds.hamiltonian, Fintype.sum_prod_type]
  rfl

end Words

end HoneycombXXZ
