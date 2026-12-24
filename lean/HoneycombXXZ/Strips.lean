-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.EnergyGeometry

/-!
# Strips between the mirror lines, and fields that are given by a word of strips

The mirror lines orthogonal to the bonds of direction `0` cut the lattice into strips. The strip
`s` contains the sites `A(i, j)` with `i + j = s` and `B(i, j)` with `i + j + 1 = s`. The mirror
line between the strips `k` and `k + 1` exchanges `A(i, j)` and `B(k - j, k - i)`.
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

/-- `omega`, if necessary after reducing projections of pairs. -/
local macro "pair_omega" : tactic => `(tactic| first | omega | (dsimp only; omega) | (simp only []; omega))

/-- The number of the strip that contains a site. -/
def stripOf (u : Site) : ℤ := u.1.1 + u.1.2 + if u.2 then 1 else 0

/-- The reflection at the mirror line between the strips `k` and `k + 1`. -/
def mirrorSite (k : ℤ) (u : Site) : Site := ((k - u.1.2, k - u.1.1), !u.2)

/-- The site of strip `s` that corresponds to the site `v` of strip `0` (translate for even `s`,
reflect and translate for odd `s`). -/
def unfoldSite (s : ℤ) (v : Site) : Site :=
  if s % 2 = 0 then ((v.1.1 + s / 2, v.1.2 + s / 2), v.2)
  else ((s / 2 - v.1.2, s / 2 - v.1.1), !v.2)

/-- The site of strip `0` that corresponds to the site `u`. -/
def foldSite (u : Site) : Site :=
  if stripOf u % 2 = 0 then ((u.1.1 - stripOf u / 2, u.1.2 - stripOf u / 2), u.2)
  else ((stripOf u / 2 - u.1.2, stripOf u / 2 - u.1.1), !u.2)

private lemma eq_of_dvd_sub_of_bounds {m a b : ℤ} (hm : 0 < m)
    (ha0 : 0 ≤ a) (ha1 : a < m) (hb0 : 0 ≤ b) (hb1 : b < m)
    (h : m ∣ a - b) : a = b := by
  rcases h with ⟨k, hk⟩
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk1 : k ≤ -1 := by omega
      have : m * k ≤ -m := by nlinarith
      omega
    · have hk1 : 1 ≤ k := by omega
      have : m ≤ m * k := by nlinarith
      omega
  subst hk0
  omega

private lemma zsmul_cell (k : ℤ) (d : Cell) : k • d = (k * d.1, k * d.2) := by
  have h1 : (k • d).1 = k * d.1 := by
    simpa [zsmul_eq_mul] using map_zsmul (AddMonoidHom.fst ℤ ℤ) k d
  have h2 : (k • d).2 = k * d.2 := by
    simpa [zsmul_eq_mul] using map_zsmul (AddMonoidHom.snd ℤ ℤ) k d
  exact Prod.ext h1 h2

theorem unfoldSite_foldSite (u : Site) : unfoldSite (stripOf u) (foldSite u) = u := by
  rcases u with ⟨⟨i, j⟩, b⟩
  dsimp only [unfoldSite, foldSite]
  by_cases h : stripOf ((i, j), b) % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]
    dsimp only
    exact Prod.ext (Prod.ext (by pair_omega) (by pair_omega)) rfl
  · rw [ite_eq_right h, ite_eq_right h]
    dsimp only
    exact Prod.ext (Prod.ext (by pair_omega) (by pair_omega)) (Bool.not_not b)

theorem foldSite_mirrorSite (k : ℤ) (u : Site) : foldSite (mirrorSite k u) = foldSite u := by
  rcases u with ⟨⟨i, j⟩, b⟩
  have hs : stripOf (mirrorSite k ((i, j), b)) = 2 * k + 1 - stripOf ((i, j), b) := by
    cases b <;> simp [stripOf, mirrorSite] <;> omega
  dsimp only [foldSite]
  rw [hs]
  dsimp only [mirrorSite]
  by_cases h : stripOf ((i, j), b) % 2 = 0
  · have h' : (2 * k + 1 - stripOf ((i, j), b)) % 2 ≠ 0 := by omega
    rw [ite_eq_right h', ite_eq_left h]
    exact Prod.ext (Prod.ext (by pair_omega) (by pair_omega)) (Bool.not_not b)
  · have h' : (2 * k + 1 - stripOf ((i, j), b)) % 2 = 0 := by omega
    rw [ite_eq_left h', ite_eq_right h]
    exact Prod.ext (Prod.ext (by pair_omega) (by pair_omega)) rfl

theorem stripOf_mirrorSite (k : ℤ) (u : Site) : stripOf (mirrorSite k u) = 2 * k + 1 - stripOf u := by
  rcases u with ⟨⟨i, j⟩, b⟩
  cases b <;> simp [stripOf, mirrorSite] <;> omega

/-- The domain with the periods `(n, n)` and `(n, -n)`; it consists of `2 n` strips. -/
def diamondDomain (n : ℕ) (hn : 0 < n) : PeriodicDomain where
  periods :=
    { carrier := {x | (2 * n : ℤ) ∣ x.1 + x.2 ∧ (2 * n : ℤ) ∣ x.1 - x.2}
      add_mem' := by
        rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
        exact ⟨by rw [show a1 + b1 + (a2 + b2) = (a1 + a2) + (b1 + b2) by ring]; exact dvd_add ha1 hb1,
          by rw [show a1 + b1 - (a2 + b2) = (a1 - a2) + (b1 - b2) by ring]; exact dvd_add ha2 hb2⟩
      zero_mem' := by
        simp
      neg_mem' := by
        rintro ⟨a1, a2⟩ ⟨ha1, ha2⟩
        simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg]
        exact ⟨by rw [show -a1 + -a2 = -(a1 + a2) by ring]; exact dvd_neg.mpr ha1,
          by rw [show -a1 - -a2 = -(a1 - a2) by ring]; exact dvd_neg.mpr ha2⟩ }
  cells := (Finset.Ico (0 : ℤ) (2 * n) ×ˢ Finset.Ico (-n : ℤ) n).filter fun x =>
    0 ≤ x.1 + x.2 ∧ x.1 + x.2 < 2 * n ∧ 0 ≤ x.1 - x.2 ∧ x.1 - x.2 < 2 * n
  existsUnique := by
    rintro ⟨x1, x2⟩
    set m : ℤ := 2 * (n : ℤ)
    have hm : 0 < m := by omega
    set σ : ℤ := (x1 + x2) % m
    set δ : ℤ := (x1 - x2) % m
    have hσ0 : 0 ≤ σ := Int.emod_nonneg _ (by pair_omega)
    have hσ1 : σ < m := Int.emod_lt_of_pos _ hm
    have hδ0 : 0 ≤ δ := Int.emod_nonneg _ (by pair_omega)
    have hδ1 : δ < m := Int.emod_lt_of_pos _ hm
    have hpar : σ % 2 = δ % 2 := by
      have h1 : σ % 2 = (x1 + x2) % 2 := Int.emod_emod_of_dvd (x1 + x2) (dvd_mul_right 2 (n : ℤ))
      have h2 : δ % 2 = (x1 - x2) % 2 := Int.emod_emod_of_dvd (x1 - x2) (dvd_mul_right 2 (n : ℤ))
      omega
    refine ⟨((σ + δ) / 2, (σ - δ) / 2), ⟨?_, ?_⟩, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      omega
    · refine ⟨?_, ?_⟩
      · refine ⟨(x1 + x2) / m, ?_⟩
        have hdiv : m * ((x1 + x2) / m) + σ = x1 + x2 := Int.mul_ediv_add_emod (x1 + x2) m
        have hdiv' : (2 * (n : ℤ)) * ((x1 + x2) / m) + σ = x1 + x2 := hdiv
        simp only [Prod.fst_sub, Prod.snd_sub]
        omega
      · refine ⟨(x1 - x2) / m, ?_⟩
        have hdiv : m * ((x1 - x2) / m) + δ = x1 - x2 := Int.mul_ediv_add_emod (x1 - x2) m
        have hdiv' : (2 * (n : ℤ)) * ((x1 - x2) / m) + δ = x1 - x2 := hdiv
        simp only [Prod.fst_sub, Prod.snd_sub]
        omega
    · rintro ⟨c1, c2⟩ ⟨hc, hx⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hc
      rcases hc with ⟨_, hcs0, hcs1, hcd0, hcd1⟩
      have hx1 : m ∣ (x1 - c1) + (x2 - c2) := hx.1
      have hx2 : m ∣ (x1 - c1) - (x2 - c2) := hx.2
      have h1 : m ∣ (c1 + c2) - σ := by
        have hsub : m ∣ ((x1 + x2) - σ) - ((x1 - c1) + (x2 - c2)) := by
          refine dvd_sub ⟨(x1 + x2) / m, ?_⟩ hx1
          have hdiv : m * ((x1 + x2) / m) + σ = x1 + x2 := Int.mul_ediv_add_emod (x1 + x2) m
          have hdiv' : (2 * (n : ℤ)) * ((x1 + x2) / m) + σ = x1 + x2 := hdiv
          omega
        rw [show (c1 + c2) - σ = ((x1 + x2) - σ) - ((x1 - c1) + (x2 - c2)) by ring]
        exact hsub
      have h2 : m ∣ (c1 - c2) - δ := by
        have hsub : m ∣ ((x1 - x2) - δ) - ((x1 - c1) - (x2 - c2)) := by
          refine dvd_sub ⟨(x1 - x2) / m, ?_⟩ hx2
          have hdiv : m * ((x1 - x2) / m) + δ = x1 - x2 := Int.mul_ediv_add_emod (x1 - x2) m
          have hdiv' : (2 * (n : ℤ)) * ((x1 - x2) / m) + δ = x1 - x2 := hdiv
          omega
        rw [show (c1 - c2) - δ = ((x1 - x2) - δ) - ((x1 - c1) - (x2 - c2)) by ring]
        exact hsub
      have hs : c1 + c2 = σ := eq_of_dvd_sub_of_bounds hm hcs0 hcs1 hσ0 hσ1 h1
      have hd : c1 - c2 = δ := eq_of_dvd_sub_of_bounds hm hcd0 hcd1 hδ0 hδ1 h2
      exact Prod.ext (by pair_omega) (by pair_omega)

private lemma mem_diamondDomain_cells_iff (n : ℕ) (hn : 0 < n) (x : Cell) :
    x ∈ (diamondDomain n hn).cells ↔
      0 ≤ x.1 + x.2 ∧ x.1 + x.2 < 2 * (n : ℤ) ∧ 0 ≤ x.1 - x.2 ∧ x.1 - x.2 < 2 * (n : ℤ) := by
  simp only [diamondDomain, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  exact ⟨fun h => h.2, fun h => ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h⟩⟩

private lemma mem_diamondDomain_periods_iff (n : ℕ) (hn : 0 < n) (x : Cell) :
    x ∈ (diamondDomain n hn).periods ↔
      (2 * (n : ℤ)) ∣ x.1 + x.2 ∧ (2 * (n : ℤ)) ∣ x.1 - x.2 := Iff.rfl

theorem card_diamondDomain (n : ℕ) (hn : 0 < n) : (diamondDomain n hn).cells.card = 2 * n ^ 2 := by
  have hcard : (Finset.univ : Finset (Fin n × Fin n × Bool)).card = (diamondDomain n hn).cells.card := by
    refine Finset.card_bij
      (fun a _ => ((a.1 : ℤ) + (a.2.1 : ℤ) + (if a.2.2 then 1 else 0), (a.1 : ℤ) - (a.2.1 : ℤ)))
      ?_ ?_ ?_
    · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩, ε⟩ _
      rw [mem_diamondDomain_cells_iff]
      cases ε
      · dsimp only
        rw [ite_eq_right Bool.false_ne_true]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · dsimp only
        rw [ite_eq_left rfl]
        exact ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨⟨p1, hp1⟩, ⟨q1, hq1⟩, ε1⟩ _ ⟨⟨p2, hp2⟩, ⟨q2, hq2⟩, ε2⟩ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      cases ε1 <;> cases ε2
      · rw [ite_eq_right Bool.false_ne_true] at h1
        exact Prod.ext (Fin.ext (by pair_omega)) (Prod.ext (Fin.ext (by pair_omega)) rfl)
      · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl] at h1
        omega
      · rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true] at h1
        omega
      · rw [ite_eq_left rfl] at h1
        exact Prod.ext (Fin.ext (by pair_omega)) (Prod.ext (Fin.ext (by pair_omega)) rfl)
    · rintro ⟨x1, x2⟩ hx
      rw [mem_diamondDomain_cells_iff] at hx
      by_cases hpar : (x1 + x2) % 2 = 0
      · refine ⟨(⟨((x1 + x2) / 2).toNat, by omega⟩, ⟨((x1 - x2) / 2).toNat, by omega⟩, false),
          Finset.mem_univ _, ?_⟩
        dsimp only
        rw [ite_eq_right Bool.false_ne_true]
        exact Prod.ext (by pair_omega) (by pair_omega)
      · refine ⟨(⟨((x1 + x2) / 2).toNat, by omega⟩, ⟨((x1 - x2) / 2).toNat, by omega⟩, true),
          Finset.mem_univ _, ?_⟩
        dsimp only
        rw [ite_eq_left rfl]
        exact Prod.ext (by pair_omega) (by pair_omega)
  rw [← hcard]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_leavingBonds_diamondDomain_le (n : ℕ) (hn : 0 < n) :
    (leavingBonds (diamondDomain n hn).cells).card ≤ 24 * n := by
  set C := (diamondDomain n hn).cells
  set I : Finset ℤ := Finset.Ico (0 : ℤ) (2 * (n : ℤ))
  have hI : I.card = 2 * n := by
    dsimp only [I]
    rw [Int.card_Ico]
    omega
  set L1 := I.image fun i => (i, -i)
  set L2 := I.image fun i => (i, 2 * (n : ℤ) - 1 - i)
  set L3 := I.image fun i => (i, i)
  set L4 := I.image fun i => (i, i - (2 * (n : ℤ) - 1))
  have hsub : boundaryCells C ⊆ L1 ∪ L2 ∪ L3 ∪ L4 := by
    rintro ⟨i, j⟩ h
    simp only [boundaryCells, Finset.mem_filter] at h
    rcases h with ⟨hc, hb⟩
    simp only [C, mem_diamondDomain_cells_iff] at hc
    simp only [C, mem_diamondDomain_cells_iff, Prod.fst_add, Prod.snd_add] at hb
    have hi : i ∈ I := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hcase : i + j = 0 ∨ i + j = 2 * (n : ℤ) - 1 ∨
        i - j = 0 ∨ i - j = 2 * (n : ℤ) - 1 := by omega
    simp only [L1, L2, L3, L4, Finset.mem_union, Finset.mem_image]
    rcases hcase with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl ⟨i, hi, Prod.ext rfl (by pair_omega)⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, hi, Prod.ext rfl (by pair_omega)⟩))
    · exact Or.inl (Or.inr ⟨i, hi, Prod.ext rfl (by pair_omega)⟩)
    · exact Or.inr ⟨i, hi, Prod.ext rfl (by pair_omega)⟩
  have hle := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (L1 ∪ L2 ∪ L3) L4
  have hu2 := Finset.card_union_le (L1 ∪ L2) L3
  have hu3 := Finset.card_union_le L1 L2
  have hc1 : L1.card ≤ I.card := Finset.card_image_le
  have hc2 : L2.card ≤ I.card := Finset.card_image_le
  have hc3 : L3.card ≤ I.card := Finset.card_image_le
  have hc4 : L4.card ≤ I.card := Finset.card_image_le
  have hlb := card_leavingBonds_le C
  omega

/-- A field with period `P` is periodic on the diamond domain if `P` divides `n`. -/
theorem isPeriodic_diamondDomain {h : Site → ℝ} {P n : ℕ} (hn : 0 < n) (hPn : P ∣ n)
    (hP : ∀ (c d : Cell) (s : Bool), h (c + (P : ℤ) • d, s) = h (c, s)) :
    (diamondDomain n hn).IsPeriodic h := by
  rcases hPn with ⟨k, rfl⟩
  rintro ⟨d1, d2⟩ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ c s
  have hd : (d1, d2) = (P : ℤ) • ((k : ℤ) * (a + b), (k : ℤ) * (a - b)) := by
    rw [zsmul_cell]
    dsimp only at ha hb
    push_cast at ha hb
    refine Prod.ext ?_ ?_
    · have h2 : 2 * d1 = 2 * ((P : ℤ) * ((k : ℤ) * (a + b))) := by
        calc 2 * d1 = (d1 + d2) + (d1 - d2) := by ring
          _ = 2 * ((P : ℤ) * (k : ℤ)) * a + 2 * ((P : ℤ) * (k : ℤ)) * b := by rw [ha, hb]
          _ = 2 * ((P : ℤ) * ((k : ℤ) * (a + b))) := by ring
      pair_omega
    · have h2 : 2 * d2 = 2 * ((P : ℤ) * ((k : ℤ) * (a - b))) := by
        calc 2 * d2 = (d1 + d2) - (d1 - d2) := by ring
          _ = 2 * ((P : ℤ) * (k : ℤ)) * a - 2 * ((P : ℤ) * (k : ℤ)) * b := by rw [ha, hb]
          _ = 2 * ((P : ℤ) * ((k : ℤ) * (a - b))) := by ring
      pair_omega
  rw [hd]
  exact hP c ((k : ℤ) * (a + b), (k : ℤ) * (a - b)) s

/-- The strip number modulo `2 n`. -/
def stripIndex (n : ℕ) (hn : 0 < n) (u : Site) : Fin (2 * n) :=
  ⟨(stripOf u % (2 * n)).toNat, by
    have h1 := Int.emod_nonneg (stripOf u) (show (2 * n : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (stripOf u) (show (0 : ℤ) < 2 * n by omega)
    omega⟩

/-- The field whose strip number `s` carries (in alternating reflected coordinates) the values of
`h` on the strip `w s`. -/
def wordField (n : ℕ) (hn : 0 < n) (h : Site → ℝ) (w : Fin (2 * n) → Fin (2 * n)) (u : Site) : ℝ :=
  h (unfoldSite (w (stripIndex n hn u)) (foldSite u))

private lemma unfoldSite_add_two_mul (s k : ℤ) (v : Site) :
    unfoldSite (s + 2 * k) v = ((unfoldSite s v).1 + (k, k), (unfoldSite s v).2) := by
  rcases v with ⟨⟨i, j⟩, b⟩
  dsimp only [unfoldSite]
  by_cases h : s % 2 = 0
  · have h' : (s + 2 * k) % 2 = 0 := by omega
    rw [ite_eq_left h', ite_eq_left h]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  · have h' : (s + 2 * k) % 2 ≠ 0 := by omega
    rw [ite_eq_right h', ite_eq_right h]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

private lemma unfoldSite_add_anti (r k : ℤ) (v : Site) :
    unfoldSite r (v.1 + (k, -k), v.2) = ((unfoldSite r v).1 + (k, -k), (unfoldSite r v).2) := by
  rcases v with ⟨⟨i, j⟩, b⟩
  dsimp only [unfoldSite]
  by_cases h : r % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  · rw [ite_eq_right h, ite_eq_right h]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

private lemma foldSite_add_even (c d : Cell) (s : Bool) (p q : ℤ)
    (hp : d.1 + d.2 = 2 * p) (hq : d.1 - d.2 = 2 * q) :
    foldSite (c + d, s) = ((foldSite (c, s)).1 + (q, -q), (foldSite (c, s)).2) := by
  rcases c with ⟨i, j⟩
  rcases d with ⟨d1, d2⟩
  dsimp only at hp hq
  have hs : stripOf ((i, j) + (d1, d2), s) = stripOf ((i, j), s) + 2 * p := by
    cases s <;> simp [stripOf] <;> omega
  dsimp only [foldSite]
  rw [hs]
  by_cases h : stripOf ((i, j), s) % 2 = 0
  · have h' : (stripOf ((i, j), s) + 2 * p) % 2 = 0 := by omega
    rw [ite_eq_left h', ite_eq_left h]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  · have h' : (stripOf ((i, j), s) + 2 * p) % 2 ≠ 0 := by omega
    rw [ite_eq_right h', ite_eq_right h]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

theorem wordField_id {n : ℕ} (hn : 0 < n) {h : Site → ℝ} (hh : (diamondDomain n hn).IsPeriodic h) :
    wordField n hn h id = h := by
  funext u
  dsimp only [wordField, id]
  have h0 : 0 ≤ stripOf u % (2 * (n : ℤ)) := Int.emod_nonneg _ (by pair_omega)
  have hr : ((stripIndex n hn u : ℕ) : ℤ) = stripOf u % (2 * (n : ℤ)) := by
    dsimp only [stripIndex]
    omega
  set q : ℤ := stripOf u / (2 * (n : ℤ))
  have hstrip : stripOf u = ((stripIndex n hn u : ℕ) : ℤ) + 2 * ((n : ℤ) * q) := by
    have hdiv : 2 * (n : ℤ) * q + stripOf u % (2 * (n : ℤ)) = stripOf u :=
      Int.mul_ediv_add_emod (stripOf u) (2 * (n : ℤ))
    rw [hr]
    linarith [mul_assoc (2 : ℤ) (n : ℤ) q]
  set v : Site := unfoldSite ((stripIndex n hn u : ℕ) : ℤ) (foldSite u)
  have hu : u = (v.1 + ((n : ℤ) * q, (n : ℤ) * q), v.2) := by
    calc u = unfoldSite (stripOf u) (foldSite u) := (unfoldSite_foldSite u).symm
      _ = unfoldSite (((stripIndex n hn u : ℕ) : ℤ) + 2 * ((n : ℤ) * q)) (foldSite u) := by
          rw [hstrip]
      _ = (v.1 + ((n : ℤ) * q, (n : ℤ) * q), v.2) := unfoldSite_add_two_mul _ _ _
  have hd : ((n : ℤ) * q, (n : ℤ) * q) ∈ (diamondDomain n hn).periods := by
    rw [mem_diamondDomain_periods_iff]
    exact ⟨⟨q, by ring⟩, ⟨0, by ring⟩⟩
  conv_rhs => rw [hu]
  exact (hh _ hd v.1 v.2).symm

theorem isPeriodic_wordField {n : ℕ} (hn : 0 < n) {h : Site → ℝ}
    (hh : (diamondDomain n hn).IsPeriodic h) (w : Fin (2 * n) → Fin (2 * n)) :
    (diamondDomain n hn).IsPeriodic (wordField n hn h w) := by
  rintro ⟨d1, d2⟩ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ c s
  dsimp only at ha hb
  dsimp only [wordField]
  have hsi : stripIndex n hn (c + (d1, d2), s) = stripIndex n hn (c, s) := by
    apply Fin.ext
    dsimp only [stripIndex]
    have ha' : d1 + d2 = a * (2 * (n : ℤ)) := by rw [ha, mul_comm]
    have hst : stripOf (c + (d1, d2), s) = stripOf (c, s) + a * (2 * (n : ℤ)) := by
      rcases c with ⟨i, j⟩
      cases s <;> simp [stripOf] <;> linarith
    rw [hst, Int.add_mul_emod_self_right]
  have hfold : foldSite (c + (d1, d2), s) =
      ((foldSite (c, s)).1 + ((n : ℤ) * b, -((n : ℤ) * b)), (foldSite (c, s)).2) :=
    foldSite_add_even c (d1, d2) s ((n : ℤ) * a) ((n : ℤ) * b)
      (by dsimp only; linarith [mul_assoc (2 : ℤ) (n : ℤ) a])
      (by dsimp only; linarith [mul_assoc (2 : ℤ) (n : ℤ) b])
  rw [hsi, hfold, unfoldSite_add_anti]
  have hper : ((n : ℤ) * b, -((n : ℤ) * b)) ∈ (diamondDomain n hn).periods := by
    rw [mem_diamondDomain_periods_iff]
    exact ⟨⟨0, by ring⟩, ⟨b, by ring⟩⟩
  exact hh _ hper _ _

/-- The field whose strips are all copies of the strip `s` of `h`. -/
def stripField (h : Site → ℝ) (s : ℤ) (u : Site) : ℝ := h (unfoldSite s (foldSite u))

theorem wordField_const (n : ℕ) (hn : 0 < n) (h : Site → ℝ) (s : Fin (2 * n)) :
    wordField n hn h (fun _ => s) = stripField h (s : ℕ) := rfl

theorem stripField_add_period {h : Site → ℝ} {P : ℕ}
    (hP : ∀ (c d : Cell) (s : Bool), h (c + (P : ℤ) • d, s) = h (c, s)) (s : ℤ) :
    stripField h (s + 2 * P) = stripField h s := by
  funext u
  dsimp only [stripField]
  rw [unfoldSite_add_two_mul]
  have hd : ((P : ℤ), (P : ℤ)) = (P : ℤ) • ((1, 1) : Cell) := by
    rw [zsmul_cell]
    simp
  rw [hd]
  exact hP _ _ _

theorem isPeriodicField_stripField {h : Site → ℝ} (hh : IsPeriodicField h) (s : ℤ) :
    IsPeriodicField (stripField h s) := by
  rcases hh with ⟨P, hPpos, hP⟩
  refine ⟨2 * P, by omega, ?_⟩
  intro c d b
  dsimp only [stripField]
  have he : ((2 * P : ℕ) : ℤ) • d = (2 * (P : ℤ) * d.1, 2 * (P : ℤ) * d.2) := by
    rw [zsmul_cell]
    push_cast
    exact Prod.ext (by ring) (by ring)
  have hfold : foldSite (c + ((2 * P : ℕ) : ℤ) • d, b) =
      ((foldSite (c, b)).1 + ((P : ℤ) * (d.1 - d.2), -((P : ℤ) * (d.1 - d.2))),
        (foldSite (c, b)).2) := by
    rw [he]
    exact foldSite_add_even c _ b ((P : ℤ) * (d.1 + d.2)) ((P : ℤ) * (d.1 - d.2))
      (by dsimp only; ring) (by dsimp only; ring)
  rw [hfold, unfoldSite_add_anti]
  have hshift : ((P : ℤ) * (d.1 - d.2), -((P : ℤ) * (d.1 - d.2))) =
      (P : ℤ) • ((d.1 - d.2, -(d.1 - d.2)) : Cell) := by
    rw [zsmul_cell]
    exact Prod.ext rfl (by ring)
  rw [hshift]
  exact hP _ _ _

/-- The differences along the bonds of direction `0` vanish for a strip field. -/
theorem stripField_bond_zero (h : Site → ℝ) (s : ℤ) (c : Cell) :
    stripField h s (c, false) = stripField h s (c + step 0, true) := by
  dsimp only [stripField]
  have hstep : step 0 = 0 := rfl
  have hm : (c + step 0, true) = mirrorSite (c.1 + c.2) (c, false) := by
    rw [hstep, add_zero]
    rcases c with ⟨i, j⟩
    dsimp only [mirrorSite]
    exact Prod.ext (Prod.ext (by pair_omega) (by pair_omega)) rfl
  rw [hm, foldSite_mirrorSite]

end HoneycombXXZ
