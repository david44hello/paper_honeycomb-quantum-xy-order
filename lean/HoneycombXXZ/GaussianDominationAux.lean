-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Strips
public import HoneycombXXZ.BondMean
public import HoneycombXXZ.RotatedEnergy
public import HoneycombXXZ.OpenEnergy

/-!
# Bond means of strip fields and of rotated fields, and the energy of an open box with a field

Auxiliary facts for bulk Gaussian domination.
-/

@[expose] public section

open scoped Matrix
open Filter Topology

noncomputable section

namespace HoneycombXXZ

section StripMeans

/-- The sum of a periodic function over one period does not depend on the starting point. -/
theorem sum_range_add_period {P : ℕ} {f : ℤ → ℝ} (hf : ∀ i, f (i + P) = f i) (t : ℤ) :
    ∑ i ∈ Finset.range P, f (i + t) = ∑ i ∈ Finset.range P, f i := by
  have hstep : ∀ t : ℤ,
      ∑ i ∈ Finset.range P, f (i + (t + 1)) = ∑ i ∈ Finset.range P, f (i + t) := by
    intro t
    have h1 := Finset.sum_range_succ (fun i : ℕ => f (i + t)) P
    have h2 := Finset.sum_range_succ' (fun i : ℕ => f (i + t)) P
    have h3 : f ((P : ℤ) + t) = f (((0 : ℕ) : ℤ) + t) := by
      rw [add_comm, hf]; simp
    have h4 : ∀ i : ℕ, f (((i + 1 : ℕ) : ℤ) + t) = f (i + (t + 1)) := by
      intro i; congr 1; push_cast; ring
    simp only [h4] at h2
    linarith
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih => rw [hstep, ih]
  | pred t ih =>
    rw [← ih, ← hstep]
    simp

/-- The domain with the periods of the diamond domain whose cells are listed strip by strip. -/
def stripDomain (P : ℕ) (hP : 0 < P) : PeriodicDomain where
  periods := (diamondDomain P hP).periods
  cells := (Finset.range (2 * P) ×ˢ Finset.range P).image
    fun x => ((x.2 : ℤ), (x.1 : ℤ) - x.2)
  existsUnique := by
    intro x
    have hm : (0 : ℤ) < 2 * P := by omega
    have hP' : (0 : ℤ) < P := by omega
    have h1 := Int.emod_nonneg (x.1 + x.2) hm.ne'
    have h2 := Int.emod_lt_of_pos (x.1 + x.2) hm
    have h3 := Int.emod_nonneg x.1 hP'.ne'
    have h4 := Int.emod_lt_of_pos x.1 hP'
    refine ⟨(x.1 % P, (x.1 + x.2) % (2 * P) - x.1 % P), ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_image.2 ⟨(((x.1 + x.2) % (2 * P)).toNat, (x.1 % P).toNat), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]; omega
      · simp only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3]
    · refine ⟨⟨(x.1 + x.2) / (2 * P), ?_⟩, ⟨x.1 / P - (x.1 + x.2) / (2 * P), ?_⟩⟩
      · simp only [Prod.fst_sub, Prod.snd_sub, Int.emod_def]; ring
      · simp only [Prod.fst_sub, Prod.snd_sub, Int.emod_def]; ring
    · rintro y ⟨hy, ⟨q, hq⟩, ⟨r, hr⟩⟩
      obtain ⟨⟨σ, i⟩, hσ, rfl⟩ := Finset.mem_image.1 hy
      simp only [Finset.mem_product, Finset.mem_range] at hσ
      simp only [Prod.fst_sub, Prod.snd_sub] at hq hr
      have h5 : x.1 % P = i := by
        rw [← Int.emod_eq_of_lt (a := (i : ℤ)) (b := P) (by omega) (by omega)]
        refine Int.modEq_iff_dvd.2 ⟨-(q + r), ?_⟩
        have h : 2 * ((i : ℤ) - x.1) = 2 * (P * -(q + r)) := by linear_combination -hq - hr
        omega
      have h6 : (x.1 + x.2) % (2 * P) = σ := by
        rw [← Int.emod_eq_of_lt (a := (σ : ℤ)) (b := 2 * P) (by omega) (by omega)]
        refine Int.modEq_iff_dvd.2 ⟨-q, ?_⟩
        linear_combination -hq
      rw [h5, h6]

theorem sum_stripDomain (P : ℕ) (hP : 0 < P) (F : Cell → ℝ) :
    ∑ c ∈ (stripDomain P hP).cells, F c
      = ∑ σ ∈ Finset.range (2 * P), ∑ i ∈ Finset.range P, F ((i : ℤ), (σ : ℤ) - i) := by
  rw [stripDomain, Finset.sum_image, Finset.sum_product]
  rintro ⟨σ, i⟩ _ ⟨τ, j⟩ _ h
  simp only [Prod.mk.injEq] at h ⊢
  omega

/-- The sites of an even translate of a strip. -/
theorem stripField_even (h : Site → ℝ) (t : ℤ) (u : Site) :
    stripField h (stripOf u + 2 * t) u = h ((u.1.1 + t, u.1.2 + t), u.2) := by
  have h1 : (stripOf u + 2 * t) % 2 = stripOf u % 2 := by omega
  have h2 : (stripOf u + 2 * t) / 2 = stripOf u / 2 + t := by omega
  unfold stripField unfoldSite foldSite
  rw [h1, h2]
  by_cases hu : stripOf u % 2 = 0
  · simp only [hu, ite_true]
    congr 3 <;> ring
  · simp only [hu, ite_false, Bool.not_not]
    congr 3 <;> ring

/-- The sites of a mirror image of a strip. -/
theorem stripField_odd (h : Site → ℝ) (m : ℤ) (u : Site) :
    stripField h (2 * m + 1 - stripOf u) u = h (mirrorSite m u) := by
  unfold stripField unfoldSite foldSite mirrorSite
  by_cases hu : stripOf u % 2 = 0
  · have h1 : ¬ (2 * m + 1 - stripOf u) % 2 = 0 := by omega
    have h2 : (2 * m + 1 - stripOf u) / 2 = m - stripOf u / 2 := by omega
    simp only [hu, h1, h2, ite_true, ite_false]
    congr 3 <;> ring
  · have h1 : (2 * m + 1 - stripOf u) % 2 = 0 := by omega
    have h2 : (2 * m + 1 - stripOf u) / 2 = m - stripOf u / 2 := by omega
    simp only [hu, h1, h2, ite_true, ite_false]
    congr 3 <;> ring

/-- The strip `σ` of a strip field is a translate of the strip `s` if `s - σ` is even. -/
theorem bondDiffSq_stripField_even (h : Site → ℝ) {α : Fin 3} (hα : α ≠ 0) (σ t i : ℤ) :
    bondDiffSq (stripField h (σ + 2 * t)) α (i, σ - i)
      = bondDiffSq h α (i + t, σ + 2 * t - (i + t)) := by
  have h1 : stripOf ((i, σ - i), false) = σ := by simp [stripOf]
  have h2 : stripOf ((i, σ - i) + step α, true) = σ := by
    fin_cases α
    · exact absurd rfl hα
    · simp [stripOf, step]; ring
    · simp [stripOf, step]; ring
  have h3 := stripField_even h t ((i, σ - i), false)
  have h4 := stripField_even h t ((i, σ - i) + step α, true)
  rw [h1] at h3
  rw [h2] at h4
  rw [bondDiffSq, bondDiffSq, h3, h4]
  congr 4
  · congr 1; ring
  · ext
    · simp only [Prod.fst_add]; ring
    · simp only [Prod.snd_add]; ring

/-- The strip `σ` of a strip field is a mirror image of the strip `s` if `s - σ` is odd; the bond
directions `1` and `2` are exchanged. -/
theorem bondDiffSq_stripField_odd_one (h : Site → ℝ) (σ m i : ℤ) :
    bondDiffSq (stripField h (2 * m + 1 - σ)) 1 (i, σ - i)
      = bondDiffSq h 2 (i + (m - σ), 2 * m + 1 - σ - (i + (m - σ))) := by
  have h1 : stripOf ((i, σ - i), false) = σ := by simp [stripOf]
  have h2 : stripOf ((i, σ - i) + step 1, true) = σ := by simp [stripOf, step]; ring
  have h3 := stripField_odd h m ((i, σ - i), false)
  have h4 := stripField_odd h m ((i, σ - i) + step 1, true)
  rw [h1] at h3
  rw [h2] at h4
  rw [bondDiffSq, bondDiffSq, h3, h4, ← neg_sub, neg_sq]
  congr 4
  · ext <;> simp [mirrorSite, step] <;> ring
  · ext <;> simp [mirrorSite, step] <;> ring

theorem bondDiffSq_stripField_odd_two (h : Site → ℝ) (σ m i : ℤ) :
    bondDiffSq (stripField h (2 * m + 1 - σ)) 2 (i, σ - i)
      = bondDiffSq h 1 (i + (m - σ + 1), 2 * m + 1 - σ - (i + (m - σ + 1))) := by
  have h1 : stripOf ((i, σ - i), false) = σ := by simp [stripOf]
  have h2 : stripOf ((i, σ - i) + step 2, true) = σ := by simp [stripOf, step]; ring
  have h3 := stripField_odd h m ((i, σ - i), false)
  have h4 := stripField_odd h m ((i, σ - i) + step 2, true)
  rw [h1] at h3
  rw [h2] at h4
  rw [bondDiffSq, bondDiffSq, h3, h4, ← neg_sub, neg_sq]
  congr 4
  · ext <;> simp [mirrorSite, step] <;> ring
  · ext <;> simp [mirrorSite, step] <;> ring

/-- The squared differences along the bonds of direction `α` on the diagonal `σ`, over one
period. -/
def diagonalSum (h : Site → ℝ) (P : ℕ) (α : Fin 3) (σ : ℤ) : ℝ :=
  ∑ i ∈ Finset.range P, bondDiffSq h α ((i : ℤ), σ - i)

theorem bondDiffSq_periodic {h : Site → ℝ} {P : ℕ}
    (hh : ∀ (c d : Cell) (s : Bool), h (c + (P : ℤ) • d, s) = h (c, s)) (α : Fin 3) (σ i : ℤ) :
    bondDiffSq h α (i + P, σ - (i + P)) = bondDiffSq h α (i, σ - i) := by
  have h0 : ((i + P, σ - (i + P)) : Cell) = (i, σ - i) + (P : ℤ) • ((1, -1) : Cell) := by
    ext <;> simp; ring
  rw [h0, bondDiffSq, bondDiffSq, add_right_comm, hh, hh]

/-- Shifted sums along a diagonal. -/
theorem sum_shift_diagonal {h : Site → ℝ} {P : ℕ}
    (hh : ∀ (c d : Cell) (s : Bool), h (c + (P : ℤ) • d, s) = h (c, s)) (α : Fin 3) (σ t : ℤ) :
    ∑ i ∈ Finset.range P, bondDiffSq h α ((i : ℤ) + t, σ - (i + t)) = diagonalSum h P α σ :=
  sum_range_add_period (f := fun i => bondDiffSq h α (i, σ - i))
    (fun i => bondDiffSq_periodic hh α σ i) t

/-- Every strip of a strip field carries the squared differences of the strip `s`. -/
theorem diagonalSum_stripField {h : Site → ℝ} {P : ℕ}
    (hh : ∀ (c d : Cell) (s : Bool), h (c + (P : ℤ) • d, s) = h (c, s)) (s σ : ℤ) :
    diagonalSum (stripField h s) P 1 σ + diagonalSum (stripField h s) P 2 σ
      = diagonalSum h P 1 s + diagonalSum h P 2 s := by
  rcases Int.even_or_odd' (s - σ) with ⟨t, ht | ht⟩
  · obtain rfl : s = σ + 2 * t := by omega
    have h1 : ∀ α : Fin 3, α ≠ 0 →
        diagonalSum (stripField h (σ + 2 * t)) P α σ = diagonalSum h P α (σ + 2 * t) := by
      intro α hα
      rw [← sum_shift_diagonal hh α (σ + 2 * t) t, diagonalSum]
      exact Finset.sum_congr rfl fun i _ => bondDiffSq_stripField_even h hα σ t i
    rw [h1 1 (by decide), h1 2 (by decide)]
  · obtain rfl : s = 2 * (t + σ) + 1 - σ := by omega
    have h1 : diagonalSum (stripField h (2 * (t + σ) + 1 - σ)) P 1 σ
        = diagonalSum h P 2 (2 * (t + σ) + 1 - σ) := by
      rw [← sum_shift_diagonal hh 2 _ (t + σ - σ), diagonalSum]
      exact Finset.sum_congr rfl fun i _ => bondDiffSq_stripField_odd_one h σ (t + σ) i
    have h2 : diagonalSum (stripField h (2 * (t + σ) + 1 - σ)) P 2 σ
        = diagonalSum h P 1 (2 * (t + σ) + 1 - σ) := by
      rw [← sum_shift_diagonal hh 1 _ (t + σ - σ + 1), diagonalSum]
      exact Finset.sum_congr rfl fun i _ => bondDiffSq_stripField_odd_two h σ (t + σ) i
    rw [h1, h2, add_comm]

/-- The mean over the periodic domain, strip by strip. -/
theorem bondMean_eq_diagonalSum {h : Site → ℝ} {P : ℕ} (hP : 0 < P)
    (hh : (diamondDomain P hP).IsPeriodic h) (α : Fin 3) :
    bondMean h α = (∑ σ ∈ Finset.range (2 * P), diagonalSum h P α σ)
      / (2 * (stripDomain P hP).cells.card) := by
  rw [bondMean_eq (stripDomain P hP) hh α, sum_stripDomain]
  rfl

end StripMeans

section Rotation

/-- The rotation by 120 degrees moves the bonds of direction `α` to those of direction `α + 1`. -/
theorem bondDiffSq_comp_rotateSite (h : Site → ℝ) (α : Fin 3) (i j : ℤ) :
    bondDiffSq (h ∘ rotateSite) α (i, j) = bondDiffSq h (α + 1) (-i - j, i) := by
  fin_cases α
  · simp [bondDiffSq, rotateSite, step, sub_eq_add_neg]
  · simp [bondDiffSq, rotateSite, step, sub_eq_add_neg]
    ring_nf
  · simp [bondDiffSq, rotateSite, step, sub_eq_add_neg]
    ring_nf

theorem bondMean_comp_rotateSite {h : Site → ℝ} (hh : IsPeriodicField h) (α : Fin 3) :
    bondMean (h ∘ rotateSite) α = bondMean h (α + 1) :=
  bondMean_comp_rotate hh (isPeriodicField_comp_rotateSite hh) α (α + 1)
    (bondDiffSq_comp_rotateSite h α)

/-- Three rotations by 120 degrees give the identity. -/
theorem rotateSite_rotateSite_rotateSite (u : Site) :
    rotateSite (rotateSite (rotateSite u)) = u := by
  obtain ⟨⟨i, j⟩, s⟩ := u
  cases s
  · simp [rotateSite]
    ring
  · simp only [rotateSite, ite_true, Prod.mk.injEq, and_true]
    constructor <;> ring

end Rotation

section FieldBound

variable {n : Type*} [Fintype n]

theorem energy_add' (A B : Matrix n n ℂ) (v : n → ℂ) :
    energy (A + B) v = energy A v + energy B v := by
  simp [energy, Matrix.add_mulVec, dotProduct_add]

theorem energy_sub' (A B : Matrix n n ℂ) (v : n → ℂ) :
    energy (A - B) v = energy A v - energy B v := by
  simp [energy, Matrix.sub_mulVec, dotProduct_sub]

theorem energy_smul' (c : ℝ) (A : Matrix n n ℂ) (v : n → ℂ) :
    energy ((c : ℂ) • A) v = c * energy A v := by
  simp [energy, Matrix.smul_mulVec, dotProduct_smul]

theorem energy_one' [DecidableEq n] (v : n → ℂ) : energy (1 : Matrix n n ℂ) v = normSq v := by
  simp [energy, normSq]

theorem energy_zero' (v : n → ℂ) : energy (0 : Matrix n n ℂ) v = 0 := by
  simp [energy]

theorem energy_sum' {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) (v : n → ℂ) :
    energy (∑ i ∈ s, A i) v = ∑ i ∈ s, energy (A i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [energy_zero']
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, energy_add', ih]

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem abs_energy_staggered_le (a : Comp) (u : SiteOf G) (x : (SiteOf G → Bool) → ℂ) :
    |energy (staggered a u) x| ≤ 1 / 2 * normSq x := by
  rw [staggered, energy_smul', abs_mul]
  have h1 : |sublatticeSign u.2| = 1 := by
    unfold sublatticeSign; split <;> simp
  rw [h1, one_mul]
  exact abs_energy_spin_le _ _ _

/-- One bond: the linear term costs at most `g |d|`, the quadratic term gains `g/2 d²`. -/
theorem energy_fieldBondTerm_ge {Δ : ℝ} {a : Comp} (hg : 0 ≤ a.coupling Δ) (h : SiteOf G → ℝ)
    (u v : SiteOf G) (x : (SiteOf G → Bool) → ℂ) :
    energy (fieldBondTerm Δ a (fun _ => 0) u v) x
        + (a.coupling Δ / 2 * (h u - h v) ^ 2 - a.coupling Δ * |h u - h v|) * normSq x
      ≤ energy (fieldBondTerm Δ a h u v) x := by
  have h0 : fieldBondTerm Δ a (fun _ => 0) u v = bondTerm Δ u v := by
    simp [fieldBondTerm]
  have h1 := abs_le.1 (abs_energy_staggered_le a u x)
  have h2 := abs_le.1 (abs_energy_staggered_le a v x)
  have h3 : |energy (staggered a u - staggered a v) x| ≤ normSq x := by
    rw [energy_sub']
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : (h u - h v) * energy (staggered a u - staggered a v) x ≤ |h u - h v| * normSq x := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left h4 hg
  rw [h0, fieldBondTerm, energy_add', energy_sub', energy_smul', energy_smul', energy_one']
  linarith

/-- The gain and the cost of the field along the bond `(c, α)`. -/
def fieldGain (Δ : ℝ) (a : Comp) (h : Site → ℝ) (c : Cell) (α : Fin 3) : ℝ :=
  a.coupling Δ / 2 * bondDiffSq h α c - a.coupling Δ * |h (c, false) - h (c + step α, true)|

/-- The energy of a finite piece with a field, bond by bond. -/
theorem openEnergy_add_fieldGain_le {Δ : ℝ} {a : Comp} (hg : 0 ≤ a.coupling Δ) (h : Site → ℝ)
    (C : Finset Cell) :
    openEnergy Δ a (fun _ => 0) C
        + ∑ c ∈ C, ∑ α : Fin 3, (if c + step α ∈ C then fieldGain Δ a h c α else 0)
      ≤ openEnergy Δ a h C := by
  refine le_groundEnergy _ _ fun x => ?_
  have h0 := groundEnergy_mul_le (openHamiltonian Δ a C fun _ => 0) x
  rw [add_mul]
  refine (add_le_add_left h0 _).trans ?_
  rw [← Finset.sum_coe_sort C, openHamiltonian, openHamiltonian, energy_sum', energy_sum',
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [energy_sum', energy_sum', Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  by_cases hc : (c : Cell) + step α ∈ C
  · simp only [hc, dite_true, ite_true]
    exact energy_fieldBondTerm_ge hg (fun u : SiteOf C => h (u.1, u.2)) (c, false)
      (⟨c + step α, hc⟩, true) x
  · simp [hc, energy_zero']

/-- The energy of a finite piece with a field, in terms of the sum `S` of the squared
differences. -/
theorem openEnergy_field_ge {Δ : ℝ} {a : Comp} (hg : 0 ≤ a.coupling Δ) {h : Site → ℝ} {M : ℝ}
    (hM : BondBounded h M) (C : Finset Cell) {S : ℝ}
    (hS : S = ∑ c ∈ C, ∑ α : Fin 3, bondDiffSq h α c) :
    openEnergy Δ a (fun _ => 0) C - a.coupling Δ * Real.sqrt (3 * C.card * S)
        + a.coupling Δ / 2 * (S - M ^ 2 * (leavingBonds C).card)
      ≤ openEnergy Δ a h C := by
  refine le_trans ?_ (openEnergy_add_fieldGain_le hg h C)
  rw [← Finset.sum_product (f := fun b : Cell × Fin 3 =>
    if b.1 + step b.2 ∈ C then fieldGain Δ a h b.1 b.2 else 0)]
  set d : Cell × Fin 3 → ℝ := fun b => |h (b.1, false) - h (b.1 + step b.2, true)| with hd
  have hS' : S = ∑ b ∈ C ×ˢ (Finset.univ : Finset (Fin 3)), d b ^ 2 := by
    rw [hS, Finset.sum_product]
    simp only [hd, sq_abs, bondDiffSq]
  -- Cauchy-Schwarz over the bonds
  have h1 : ∑ b ∈ C ×ˢ (Finset.univ : Finset (Fin 3)), d b ≤ Real.sqrt (3 * C.card * S) := by
    refine Real.le_sqrt_of_sq_le ?_
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [← hS', Finset.card_product]
    simp [mul_comm]
  -- the bonds that leave the piece
  have h2 : ∑ b ∈ C ×ˢ (Finset.univ : Finset (Fin 3)),
      (if b.1 + step b.2 ∈ C then 0 else M ^ 2) = M ^ 2 * (leavingBonds C).card := by
    rw [leavingBonds, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b.1 + step b.2 ∈ C <;> simp [hb]
  have h3 : ∀ b ∈ C ×ˢ (Finset.univ : Finset (Fin 3)),
      a.coupling Δ / 2 * d b ^ 2 - a.coupling Δ * d b
          - a.coupling Δ / 2 * (if b.1 + step b.2 ∈ C then 0 else M ^ 2)
        ≤ if b.1 + step b.2 ∈ C then fieldGain Δ a h b.1 b.2 else 0 := by
    intro b _
    by_cases hb : b.1 + step b.2 ∈ C
    · simp only [hb, ite_true, fieldGain, hd, sq_abs, bondDiffSq]
      linarith
    · simp only [hb, ite_false]
      have h4 : 0 ≤ d b := abs_nonneg _
      have h5 : d b ≤ M := hM b.1 b.2
      have h6 : d b ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h4 h5 2
      have h7 := mul_le_mul_of_nonneg_left h6 (div_nonneg hg zero_le_two)
      have h8 := mul_nonneg hg h4
      linarith
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h2, ← hS'] at h4
  have h5 := mul_le_mul_of_nonneg_left h1 hg
  linarith

end FieldBound

end HoneycombXXZ
