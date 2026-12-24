-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SpinEnergy
public import HoneycombXXZ.Lattice

/-!
# Counting cells and bonds at the boundary of finite sets of cells
-/

@[expose] public section

open scoped Matrix
open Filter Topology

noncomputable section

namespace HoneycombXXZ

/-- The ground-state energy of `H_Δ(h)` on the finite set `C` of cells with open boundary. -/
def openEnergy (Δ : ℝ) (a : Comp) (h : Site → ℝ) (C : Finset Cell) : ℝ :=
  groundEnergy (openHamiltonian Δ a C h)

/-- The differences of the field along bonds are at most `M`. -/
def BondBounded (h : Site → ℝ) (M : ℝ) : Prop :=
  ∀ (c : Cell) (α : Fin 3), |h (c, false) - h (c + step α, true)| ≤ M

/-- A bound for the quadratic form of one bond term with field differences at most `M`. -/
def bondBound (Δ : ℝ) (a : Comp) (M : ℝ) : ℝ :=
  (2 + |Δ|) / 4 + |a.coupling Δ| * M + |a.coupling Δ| / 2 * M ^ 2

/-- The bonds with their `A`-site over `C` and their `B`-site not over `C`. -/
def leavingBonds (C : Finset Cell) : Finset (Cell × Fin 3) :=
  (C ×ˢ Finset.univ).filter fun b => b.1 + step b.2 ∉ C

/-- The bonds with their `B`-site over `C` and their `A`-site not over `C`. -/
def enteringBonds (C : Finset Cell) : Finset (Cell × Fin 3) :=
  (C ×ˢ Finset.univ).filter fun b => b.1 - step b.2 ∉ C

theorem card_leavingBonds_le (C : Finset Cell) :
    (leavingBonds C).card ≤ 3 * (boundaryCells C).card := by
  classical
  calc
    (leavingBonds C).card ≤
        (boundaryCells C ×ˢ (Finset.univ : Finset (Fin 3))).card := by
      apply Finset.card_le_card
      rintro ⟨c, α⟩ hb
      obtain ⟨hmem, hout⟩ := Finset.mem_filter.mp hb
      have hc : c ∈ C := (Finset.mem_product.mp hmem).1
      apply Finset.mem_product.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      apply Finset.mem_filter.mpr
      refine ⟨hc, ?_⟩
      fin_cases α
      · exfalso
        apply hout
        change c + (0 : Cell) ∈ C
        simpa only [add_zero] using hc
      · exact Or.inr (Or.inl (by simpa [step] using hout))
      · exact Or.inr (Or.inr (Or.inr (by simpa [step] using hout)))
    _ = 3 * (boundaryCells C).card := by
      simp [Finset.card_product, Nat.mul_comm]

theorem card_enteringBonds_le (C : Finset Cell) :
    (enteringBonds C).card ≤ 3 * (boundaryCells C).card := by
  classical
  calc
    (enteringBonds C).card ≤
        (boundaryCells C ×ˢ (Finset.univ : Finset (Fin 3))).card := by
      apply Finset.card_le_card
      rintro ⟨c, α⟩ hb
      obtain ⟨hmem, hout⟩ := Finset.mem_filter.mp hb
      have hc : c ∈ C := (Finset.mem_product.mp hmem).1
      apply Finset.mem_product.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      apply Finset.mem_filter.mpr
      refine ⟨hc, ?_⟩
      fin_cases α
      · exfalso
        apply hout
        change c - (0 : Cell) ∈ C
        simpa only [sub_zero] using hc
      · exact Or.inl (by simpa [step, sub_eq_add_neg] using hout)
      · exact Or.inr
          (Or.inr (Or.inl (by simpa [step, sub_eq_add_neg] using hout)))
    _ = 3 * (boundaryCells C).card := by
      simp [Finset.card_product, Nat.mul_comm]

private theorem card_filter_add_pair_notMem_le
    (C : Finset Cell) (d e : Cell) :
    (C.filter fun c => c + (d + e) ∉ C).card ≤
      (C.filter fun c => c + d ∉ C).card +
        (C.filter fun c => c + e ∉ C).card := by
  classical
  let A : Finset Cell := C.filter fun c => c + d ∉ C
  let B : Finset Cell := C.filter fun c => c + e ∉ C
  have hsub :
      (C.filter fun c => c + (d + e) ∉ C) ⊆
        A ∪ B.image (fun c => c - d) := by
    intro c hc
    obtain ⟨hc, hout⟩ := Finset.mem_filter.mp hc
    by_cases hd : c + d ∈ C
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨c + d, ?_, by simp⟩
      apply Finset.mem_filter.mpr
      exact ⟨hd, by simpa only [add_assoc] using hout⟩
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_filter.mpr ⟨hc, hd⟩
  calc
    (C.filter fun c => c + (d + e) ∉ C).card ≤
        (A ∪ B.image (fun c => c - d)).card :=
      Finset.card_le_card hsub
    _ ≤ A.card + (B.image (fun c => c - d)).card :=
      Finset.card_union_le _ _
    _ ≤ A.card + B.card :=
      Nat.add_le_add_left Finset.card_image_le _

private theorem card_filter_add_unit_notMem_le
    (C : Finset Cell) (d : Cell)
    (hd : d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1)) :
    (C.filter fun c => c + d ∉ C).card ≤ (boundaryCells C).card := by
  classical
  apply Finset.card_le_card
  intro c hc
  obtain ⟨hc, hout⟩ := Finset.mem_filter.mp hc
  apply Finset.mem_filter.mpr
  refine ⟨hc, ?_⟩
  rcases hd with rfl | rfl | rfl | rfl
  · exact Or.inl hout
  · exact Or.inr (Or.inl hout)
  · exact Or.inr (Or.inr (Or.inl hout))
  · exact Or.inr (Or.inr (Or.inr hout))

private theorem card_filter_add_nsmul_notMem_le
    (C : Finset Cell) (d : Cell)
    (hd : d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1))
    (n : ℕ) :
    (C.filter fun c => c + n • d ∉ C).card ≤ n * (boundaryCells C).card := by
  classical
  induction n with
  | zero =>
      have hz : (C.filter fun c => c ∉ C) = ∅ := by
        ext c
        simp
      simp [hz]
  | succ n ih =>
      calc
        (C.filter fun c => c + (n + 1) • d ∉ C).card =
            (C.filter fun c => c + (n • d + d) ∉ C).card := by
          rw [succ_nsmul]
        _ ≤ (C.filter fun c => c + n • d ∉ C).card +
              (C.filter fun c => c + d ∉ C).card :=
          card_filter_add_pair_notMem_le C (n • d) d
        _ ≤ n * (boundaryCells C).card + (boundaryCells C).card :=
          Nat.add_le_add ih (card_filter_add_unit_notMem_le C d hd)
        _ = (n + 1) * (boundaryCells C).card := by
          rw [Nat.add_mul, one_mul]

/-- Moving by a fixed vector leaves `C` only from cells near the boundary. -/
theorem card_filter_add_notMem_le (C : Finset Cell) (d : Cell) :
    (C.filter fun c => c + d ∉ C).card ≤ (d.1.natAbs + d.2.natAbs) * (boundaryCells C).card := by
  classical
  have hhorizontal (m : ℤ) :
      (C.filter fun c => c + (m, 0) ∉ C).card ≤
        m.natAbs * (boundaryCells C).card := by
    cases m with
    | ofNat k =>
        have hv : k • ((1, 0) : Cell) = ((k : ℤ), 0) := by
          ext <;> simp [nsmul_eq_mul]
        have ht :=
          card_filter_add_nsmul_notMem_le C (1, 0) (Or.inl rfl) k
        simpa [hv] using ht
    | negSucc k =>
        have hv : (k + 1) • ((-1, 0) : Cell) = (Int.negSucc k, 0) := by
          ext <;> simp [nsmul_eq_mul, Int.negSucc_eq]
        have ht :=
          card_filter_add_nsmul_notMem_le C (-1, 0)
            (Or.inr (Or.inl rfl)) (k + 1)
        simpa [hv] using ht
  have hvertical (m : ℤ) :
      (C.filter fun c => c + (0, m) ∉ C).card ≤
        m.natAbs * (boundaryCells C).card := by
    cases m with
    | ofNat k =>
        have hv : k • ((0, 1) : Cell) = (0, (k : ℤ)) := by
          ext <;> simp [nsmul_eq_mul]
        have ht :=
          card_filter_add_nsmul_notMem_le C (0, 1)
            (Or.inr (Or.inr (Or.inl rfl))) k
        simpa [hv] using ht
    | negSucc k =>
        have hv : (k + 1) • ((0, -1) : Cell) = (0, Int.negSucc k) := by
          ext <;> simp [nsmul_eq_mul, Int.negSucc_eq]
        have ht :=
          card_filter_add_nsmul_notMem_le C (0, -1)
            (Or.inr (Or.inr (Or.inr rfl))) (k + 1)
        simpa [hv] using ht
  have hsplit : (d.1, 0) + (0, d.2) = d := by
    ext <;> simp
  calc
    (C.filter fun c => c + d ∉ C).card ≤
        (C.filter fun c => c + (d.1, 0) ∉ C).card +
          (C.filter fun c => c + (0, d.2) ∉ C).card := by
      simpa only [hsplit] using
        card_filter_add_pair_notMem_le C (d.1, 0) (0, d.2)
    _ ≤ d.1.natAbs * (boundaryCells C).card +
          d.2.natAbs * (boundaryCells C).card :=
      Nat.add_le_add (hhorizontal d.1) (hvertical d.2)
    _ = (d.1.natAbs + d.2.natAbs) * (boundaryCells C).card := by
      rw [Nat.add_mul]

/-- Boxes `[0, n) × [0, n)` of cells. -/
def box (n : ℕ) : Finset Cell := Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n

theorem card_box (n : ℕ) : (box n).card = n ^ 2 := by
  simp [box, Finset.card_product, Int.card_Ico, pow_two]

theorem card_boundaryCells_box_le (n : ℕ) : (boundaryCells (box n)).card ≤ 4 * n := by
  classical
  let I : Finset ℤ := Finset.Ico 0 (n : ℤ)
  let L : Finset Cell := {0} ×ˢ I
  let R : Finset Cell := {(n : ℤ) - 1} ×ˢ I
  let B : Finset Cell := I ×ˢ {0}
  let T : Finset Cell := I ×ˢ {(n : ℤ) - 1}
  have hsub : boundaryCells (box n) ⊆ L ∪ R ∪ B ∪ T := by
    rintro ⟨i, j⟩ hc
    obtain ⟨hc, hb⟩ := Finset.mem_filter.mp hc
    have hi : i ∈ I := (Finset.mem_product.mp hc).1
    have hj : j ∈ I := (Finset.mem_product.mp hc).2
    have hij :
        (0 ≤ i ∧ i < (n : ℤ)) ∧ (0 ≤ j ∧ j < (n : ℤ)) := by
      simpa only [box, Finset.mem_product, Finset.mem_Ico] using hc
    have hedge :
        i = 0 ∨ i = (n : ℤ) - 1 ∨ j = 0 ∨ j = (n : ℤ) - 1 := by
      rcases hb with h | h | h | h <;> simp [box] at h <;> omega
    simp only [L, R, B, T, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton]
    rcases hedge with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h, hj⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h, hj⟩))
    · exact Or.inl (Or.inr ⟨hi, h⟩)
    · exact Or.inr ⟨hi, h⟩
  have hLR := Finset.card_union_le L R
  have hLRB := Finset.card_union_le (L ∪ R) B
  have hLRBT := Finset.card_union_le (L ∪ R ∪ B) T
  calc
    (boundaryCells (box n)).card ≤ (L ∪ R ∪ B ∪ T).card :=
      Finset.card_le_card hsub
    _ ≤ L.card + R.card + B.card + T.card := by omega
    _ = 4 * n := by
      simp [L, R, B, T, I, Finset.card_product, Int.card_Ico] <;> omega

theorem isFolner_box : IsFolner fun n => box (n + 1) := by
  constructor
  · intro n
    refine ⟨(0, 0), ?_⟩
    have hn : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.succ_pos n
    simpa [box] using hn
  · have htop :
        Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop.2 ?_
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt b
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show N ≤ n + 1 by omega)
      exact le_trans (le_of_lt hN) hle
    have hlim :
        Tendsto (fun n : ℕ => (4 : ℝ) / ((n + 1 : ℕ) : ℝ))
          atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htop
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
    · positivity
    · have hB :
          ((boundaryCells (box (n + 1))).card : ℝ) ≤
            4 * ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast card_boundaryCells_box_le (n + 1)
      rw [card_box, Nat.cast_pow]
      calc
        ((boundaryCells (box (n + 1))).card : ℝ) /
              ((n + 1 : ℕ) : ℝ) ^ 2 ≤
            (4 * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hB (sq_nonneg _)
        _ = 4 / ((n + 1 : ℕ) : ℝ) := by
          have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne] <;> ring

/-- The field `h` is periodic with respect to the periods of the domain `D`. -/
def PeriodicDomain.IsPeriodic (D : PeriodicDomain) (h : Site → ℝ) : Prop :=
  ∀ d ∈ D.periods, ∀ c s, h (c + d, s) = h (c, s)

/-- The square domain with periods `n ℤ × n ℤ`. -/
def squareDomain (n : ℕ) (hn : 0 < n) : PeriodicDomain where
  periods := AddSubgroup.prod (AddSubgroup.zmultiples (n : ℤ)) (AddSubgroup.zmultiples (n : ℤ))
  cells := box n
  existsUnique := by
    intro x
    have hnz : (0 : ℤ) < n := by exact_mod_cast hn
    have hmod (a : ℤ) :
        0 ≤ a % (n : ℤ) ∧ a % (n : ℤ) < (n : ℤ) :=
      ⟨Int.emod_nonneg _ (ne_of_gt hnz), Int.emod_lt_of_pos _ hnz⟩
    have hperiod (a : ℤ) :
        a - a % (n : ℤ) ∈ AddSubgroup.zmultiples (n : ℤ) := by
      rw [Int.mem_zmultiples_iff]
      refine ⟨a / (n : ℤ), ?_⟩
      have he := Int.emod_add_ediv_mul a (n : ℤ)
      nlinarith only [he]
    have huniq (a r : ℤ) (hr0 : 0 ≤ r) (hrn : r < (n : ℤ))
        (hp : a - r ∈ AddSubgroup.zmultiples (n : ℤ)) :
        r = a % (n : ℤ) := by
      rw [Int.mem_zmultiples_iff] at hp
      obtain ⟨k, hk⟩ := hp
      have ha : a = r + (n : ℤ) * k := by linarith
      rw [ha]
      simp [Int.add_emod, Int.mul_emod, Int.emod_eq_of_lt hr0 hrn]
    refine ⟨(x.1 % (n : ℤ), x.2 % (n : ℤ)), ?_, ?_⟩
    · constructor
      · apply Finset.mem_product.mpr
        exact ⟨Finset.mem_Ico.mpr (hmod x.1), Finset.mem_Ico.mpr (hmod x.2)⟩
      · change
          (x.1 - x.1 % (n : ℤ) ∈ AddSubgroup.zmultiples (n : ℤ)) ∧
            (x.2 - x.2 % (n : ℤ) ∈ AddSubgroup.zmultiples (n : ℤ))
        exact ⟨hperiod x.1, hperiod x.2⟩
    · intro c hc
      obtain ⟨hc, hp⟩ := hc
      have hc' :
          (0 ≤ c.1 ∧ c.1 < (n : ℤ)) ∧
            (0 ≤ c.2 ∧ c.2 < (n : ℤ)) := by
        simpa only [box, Finset.mem_product, Finset.mem_Ico] using hc
      change
        (x.1 - c.1 ∈ AddSubgroup.zmultiples (n : ℤ)) ∧
          (x.2 - c.2 ∈ AddSubgroup.zmultiples (n : ℤ)) at hp
      apply Prod.ext
      · exact huniq x.1 c.1 hc'.1.1 hc'.1.2 hp.1
      · exact huniq x.2 c.2 hc'.2.1 hc'.2.2 hp.2

/-- A periodic field has bounded differences along bonds. -/
theorem IsPeriodicField.exists_bondBounded {h : Site → ℝ} (hh : IsPeriodicField h) :
    ∃ M : ℝ, 0 ≤ M ∧ BondBounded h M := by
  classical
  obtain ⟨P, hP, hper⟩ := hh
  have hPz : (0 : ℤ) < P := by exact_mod_cast hP
  let r : Cell → Cell := fun c => (c.1 % (P : ℤ), c.2 % (P : ℤ))
  let q : Cell → Cell := fun c => (c.1 / (P : ℤ), c.2 / (P : ℤ))
  have hdecomp (c : Cell) : r c + (P : ℤ) • q c = c := by
    apply Prod.ext
    · change c.1 % (P : ℤ) + (P : ℤ) • (c.1 / (P : ℤ)) = c.1
      simpa [zsmul_eq_mul, mul_comm] using
        Int.emod_add_ediv_mul c.1 (P : ℤ)
    · change c.2 % (P : ℤ) + (P : ℤ) • (c.2 / (P : ℤ)) = c.2
      simpa [zsmul_eq_mul, mul_comm] using
        Int.emod_add_ediv_mul c.2 (P : ℤ)
  have hred (c : Cell) (s : Bool) : h (c, s) = h (r c, s) := by
    simpa only [hdecomp c] using hper (r c) (q c) s
  have hrmem (c : Cell) : r c ∈ box P := by
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_Ico.mpr
      exact ⟨Int.emod_nonneg _ (ne_of_gt hPz), Int.emod_lt_of_pos _ hPz⟩
    · apply Finset.mem_Ico.mpr
      exact ⟨Int.emod_nonneg _ (ne_of_gt hPz), Int.emod_lt_of_pos _ hPz⟩
  let T : Finset Site := box P ×ˢ Finset.univ
  let S : ℝ := T.sum (fun u => |h u|)
  have hS : 0 ≤ S :=
    Finset.sum_nonneg fun u _ => abs_nonneg (h u)
  have habs (c : Cell) (s : Bool) : |h (c, s)| ≤ S := by
    rw [hred c s]
    apply Finset.single_le_sum (fun u _ => abs_nonneg (h u))
    change (r c, s) ∈ box P ×ˢ (Finset.univ : Finset Bool)
    exact Finset.mem_product.mpr ⟨hrmem c, Finset.mem_univ s⟩
  refine ⟨2 * S, by positivity, ?_⟩
  intro c α
  calc
    |h (c, false) - h (c + step α, true)| ≤
        |h (c, false)| + |h (c + step α, true)| := by
      simpa only [sub_eq_add_neg, Real.norm_eq_abs, abs_neg] using
        norm_add_le (h (c, false)) (-h (c + step α, true))
    _ ≤ S + S := add_le_add (habs c false) (habs (c + step α) true)
    _ = 2 * S := by ring

end HoneycombXXZ
