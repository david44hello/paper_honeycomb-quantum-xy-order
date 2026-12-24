-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripInequality
public import HoneycombXXZ.RotatedEnergy
public import HoneycombXXZ.BondMean
public import HoneycombXXZ.StatementsA
public import HoneycombXXZ.GaussianDominationAux

/-!
# Theorem 2.2: bulk Gaussian domination
-/

@[expose] public section

open scoped Matrix
open Filter Topology HoneycombXY

noncomputable section

namespace HoneycombXXZ

/-- The mean squared differences of the strip fields: direction `0` disappears, the sum over the
other two directions is kept on average. -/
theorem sum_bondMean_stripField {P : ℕ} (hP : 0 < P) {h : Site → ℝ}
    (hh : ∀ (c d : Cell) (s : Bool), h (c + (P : ℤ) • d, s) = h (c, s)) :
    ∑ s : Fin (2 * P), (bondMean (stripField h (s : ℕ)) 1 + bondMean (stripField h (s : ℕ)) 2)
      = 2 * P * (bondMean h 1 + bondMean h 2) := by
  have hD : (diamondDomain P hP).IsPeriodic h := isPeriodic_diamondDomain hP dvd_rfl hh
  have hs : ∀ s : Fin (2 * P), (diamondDomain P hP).IsPeriodic (stripField h (s : ℕ)) :=
    fun s => isPeriodic_wordField hP hD fun _ => s
  set N : ℝ := 2 * (stripDomain P hP).cells.card
  -- all `2 P` strips of a strip field carry the same sum
  have key : ∀ s : Fin (2 * P),
      bondMean (stripField h (s : ℕ)) 1 + bondMean (stripField h (s : ℕ)) 2
        = 2 * P * (diagonalSum h P 1 (s : ℕ) + diagonalSum h P 2 (s : ℕ)) / N := by
    intro s
    rw [bondMean_eq_diagonalSum hP (hs s), bondMean_eq_diagonalSum hP (hs s), ← add_div,
      ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun (σ : ℕ) _ => diagonalSum_stripField hh (s : ℕ) σ,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun s _ => key s,
    Fin.sum_univ_eq_sum_range
      (fun s : ℕ => 2 * P * (diagonalSum h P 1 (s : ℕ) + diagonalSum h P 2 (s : ℕ)) / N) (2 * P),
    bondMean_eq_diagonalSum hP hD, bondMean_eq_diagonalSum hP hD, ← add_div,
    ← Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]

theorem bondMean_stripField_zero (h : Site → ℝ) (s : ℤ) : bondMean (stripField h s) 0 = 0 := by
  have h0 : ∀ c, bondDiffSq (stripField h s) 0 c = 0 := by
    intro c
    rw [bondDiffSq, ← stripField_bond_zero, sub_self]
    norm_num
  unfold bondMean
  split
  · rw [Finset.sum_eq_zero fun c _ => h0 c, zero_div]
  · rfl

/-- A field with period `P` is periodic on the square domain if `P` divides `n`. -/
theorem isPeriodic_squareDomain {h : Site → ℝ} {P n : ℕ} (hn : 0 < n) (hPn : P ∣ n)
    (hh : ∀ (c d : Cell) (s : Bool), h (c + (P : ℤ) • d, s) = h (c, s)) :
    (squareDomain n hn).IsPeriodic h := by
  rintro d ⟨h1, h2⟩ c s
  have hPn' : (P : ℤ) ∣ n := by exact_mod_cast hPn
  obtain ⟨x, hx⟩ := hPn'.trans (Int.mem_zmultiples_iff.1 h1)
  obtain ⟨y, hy⟩ := hPn'.trans (Int.mem_zmultiples_iff.1 h2)
  have hd : d = (P : ℤ) • ((x, y) : Cell) := by
    ext
    · simpa using hx
    · simpa using hy
  rw [hd, hh]

/-- The energy estimate for a box that is a fundamental cell of the field. -/
theorem box_energy_ge {Δ : ℝ} {a : Comp} (hg : 0 < a.coupling Δ) {h : Site → ℝ} {M : ℝ}
    (hM : BondBounded h M) {n : ℕ} (hn : 0 < n) (hh : (squareDomain n hn).IsPeriodic h) {D : ℝ}
    (hD : D = bondMean h 0 + bondMean h 1 + bondMean h 2) :
    openEnergy Δ a (fun _ => 0) (box n) / (2 * (box n).card)
        - a.coupling Δ * Real.sqrt (3 / 2 * D) + a.coupling Δ / 2 * D
        - a.coupling Δ / 2 * M ^ 2 * (6 / n)
      ≤ openEnergy Δ a h (box n) / (2 * (box n).card) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ((box n).card : ℝ) = (n : ℝ) ^ 2 := by rw [card_box]; push_cast; rfl
  have hcpos : (0 : ℝ) < (box n).card := by rw [hc]; positivity
  -- the sum of the squared differences over the box
  have hS : 2 * (box n).card * D = ∑ c ∈ box n, ∑ α : Fin 3, bondDiffSq h α c := by
    have h1 : ∀ α, ∑ c ∈ box n, bondDiffSq h α c = 2 * (box n).card * bondMean h α := by
      intro α
      rw [bondMean_eq (squareDomain n hn) hh α]
      change _ = _ * ((∑ c ∈ box n, bondDiffSq h α c) / (2 * (box n).card))
      field_simp
    rw [Finset.sum_comm, Fin.sum_univ_three, h1, h1, h1, hD]
    ring
  have key := openEnergy_field_ge hg.le hM (box n) hS
  have hsqrt : Real.sqrt (3 * (box n).card * (2 * (box n).card * D))
      = 2 * (box n).card * Real.sqrt (3 / 2 * D) := by
    rw [show 3 * ((box n).card : ℝ) * (2 * (box n).card * D)
        = (2 * (box n).card) ^ 2 * (3 / 2 * D) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hL : ((leavingBonds (box n)).card : ℝ) ≤ 6 / n * (2 * (box n).card) := by
    have h1 := (card_leavingBonds_le (box n)).trans
      (Nat.mul_le_mul_left 3 (card_boundaryCells_box_le n))
    have h2 : ((leavingBonds (box n)).card : ℝ) ≤ 3 * (4 * n) := by exact_mod_cast h1
    refine h2.trans_eq ?_
    rw [hc]
    field_simp
    norm_num
  have hL' := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ a.coupling Δ / 2 * M ^ 2)
  rw [hsqrt] at key
  rw [le_div_iff₀ (by positivity)]
  have h0 : openEnergy Δ a (fun _ => 0) (box n) / (2 * (box n).card) * (2 * (box n).card)
      = openEnergy Δ a (fun _ => 0) (box n) := div_mul_cancel₀ _ (by positivity)
  linarith

/-- The upper bound for the pressure `-e₀(h)` by the mean squared differences. -/
theorem neg_energyDensity_le {Δ : ℝ} {a : Comp} (hg : 0 < a.coupling Δ) {h : Site → ℝ}
    (hh : IsPeriodicField h) {e₀ e : ℝ} (he₀ : IsEnergyDensity Δ a (fun _ => 0) e₀)
    (he : IsEnergyDensity Δ a h e) :
    let D := bondMean h 0 + bondMean h 1 + bondMean h 2
    e₀ - e ≤ a.coupling Δ * Real.sqrt (3 / 2 * D) - a.coupling Δ / 2 * D := by
  intro D
  obtain ⟨P, hP, hh'⟩ := hh
  obtain ⟨M, -, hM⟩ := IsPeriodicField.exists_bondBounded ⟨P, hP, hh'⟩
  -- the boxes with side `P (m + 1)`
  set φ : ℕ → ℕ := fun m => P * (m + 1) - 1
  have hφ1 : ∀ m, φ m + 1 = P * (m + 1) := fun m =>
    Nat.sub_add_cancel (Nat.mul_pos hP m.succ_pos)
  have hφ2 : ∀ m, m + 1 ≤ φ m + 1 := fun m => by
    rw [hφ1]; exact Nat.le_mul_of_pos_left _ hP
  have hφ : Tendsto φ atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_of_succ_le_succ (hφ2 m)) tendsto_id
  have hlim0 := (he₀ _ isFolner_box).comp hφ
  have hlim := (he _ isFolner_box).comp hφ
  have herr : Tendsto (fun m : ℕ => a.coupling Δ / 2 * M ^ 2 * (6 * (1 / ((m : ℝ) + 1))))
      atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 6 |>.const_mul
      (a.coupling Δ / 2 * M ^ 2)
  have key := le_of_tendsto_of_tendsto'
    (((hlim0.sub_const (a.coupling Δ * Real.sqrt (3 / 2 * D))).add_const
      (a.coupling Δ / 2 * D)).sub herr) hlim (fun m => ?_)
  · linarith
  · have h1 := box_energy_ge hg hM (φ m).succ_pos
      (isPeriodic_squareDomain _ (by rw [Nat.succ_eq_add_one, hφ1]; exact Dvd.intro _ rfl) hh')
      (D := D) rfl
    have h2 : (6 : ℝ) / ((φ m).succ : ℕ) ≤ 6 * (1 / ((m : ℝ) + 1)) := by
      rw [mul_one_div]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact_mod_cast hφ2 m
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a.coupling Δ / 2 * M ^ 2)
    refine le_trans ?_ h1
    exact sub_le_sub_left h3 _

section BulkSystem

/-- The periodic real site fields. -/
abbrev PeriodicSiteField := {h : Site → ℝ // IsPeriodicField h}

/-- The pressure `-e₀(h)` of a periodic field. -/
def pressure (Δ : ℝ) (a : Comp) (f : PeriodicSiteField) : ℝ :=
  -Classical.choose (exists_isEnergyDensity Δ a f.2)

theorem isEnergyDensity_pressure (Δ : ℝ) (a : Comp) (f : PeriodicSiteField) :
    IsEnergyDensity Δ a f.1 (-pressure Δ a f) := by
  rw [pressure, neg_neg]
  exact Classical.choose_spec (exists_isEnergyDensity Δ a f.2)

/-- The mean squared bond difference per site. -/
def totalMean (f : PeriodicSiteField) : ℝ := bondMean f.1 0 + bondMean f.1 1 + bondMean f.1 2

/-- The strip inequality for the bond direction `α`, in the form of the abstract argument. -/
def StripProperty (Δ : ℝ) (a : Comp) (α : Fin 3) (f : PeriodicSiteField) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (refls : Fin n → PeriodicSiteField),
    pressure Δ a f ≤ (∑ j : Fin n, pressure Δ a (refls j)) / (n : ℝ) ∧
    (∀ j : Fin n, bondMean (refls j).1 α = 0) ∧
    (∑ j : Fin n, totalMean (refls j)) / (n : ℝ) = totalMean f - bondMean f.1 α

/-- The strip inequality for the bond direction `0`. -/
theorem stripProperty_zero {Δ : ℝ} (hΔ : 0 ≤ Δ) (a : Comp) (f : PeriodicSiteField) :
    StripProperty Δ a 0 f := by
  obtain ⟨P, hP, hh⟩ := f.2
  have hpos : (0 : ℝ) < ((2 * P : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * P)
  refine ⟨2 * P, by omega,
    fun s => ⟨stripField f.1 (s : ℕ), isPeriodicField_stripField f.2 _⟩, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hpos]
    have h1 := sum_energyDensity_stripField_le hΔ a hP hh (isEnergyDensity_pressure Δ a f)
      (e' := fun s => -pressure Δ a ⟨stripField f.1 (s : ℕ), isPeriodicField_stripField f.2 _⟩)
      fun s => isEnergyDensity_pressure Δ a ⟨stripField f.1 (s : ℕ), _⟩
    rw [Finset.sum_neg_distrib] at h1
    push_cast
    linarith
  · intro s
    exact bondMean_stripField_zero _ _
  · rw [div_eq_iff hpos.ne']
    have h1 := sum_bondMean_stripField hP hh
    simp only [totalMean, bondMean_stripField_zero, zero_add]
    rw [h1]
    push_cast
    ring

/-- The rotated field. -/
def rotateField (f : PeriodicSiteField) : PeriodicSiteField :=
  ⟨f.1 ∘ rotateSite, isPeriodicField_comp_rotateSite f.2⟩

theorem pressure_rotateField (Δ : ℝ) (a : Comp) (f : PeriodicSiteField) :
    pressure Δ a (rotateField f) = pressure Δ a f := by
  have h1 := isEnergyDensity_comp_rotateSite f.2 (isEnergyDensity_pressure Δ a f)
  exact neg_injective ((isEnergyDensity_pressure Δ a (rotateField f)).unique h1)

theorem bondMean_rotateField (f : PeriodicSiteField) (α : Fin 3) :
    bondMean (rotateField f).1 α = bondMean f.1 (α + 1) :=
  bondMean_comp_rotateSite f.2 α

theorem totalMean_rotateField (f : PeriodicSiteField) : totalMean (rotateField f) = totalMean f := by
  have h0 : (0 : Fin 3) + 1 = 1 := rfl
  have h1 : (1 : Fin 3) + 1 = 2 := rfl
  have h2 : (2 : Fin 3) + 1 = 0 := rfl
  rw [totalMean, bondMean_rotateField, bondMean_rotateField, bondMean_rotateField, h0, h1, h2,
    totalMean]
  ring

/-- The strip inequality passes from one bond direction to the next one by the rotation. -/
theorem StripProperty.of_rotateField {Δ : ℝ} {a : Comp} {α : Fin 3} {f : PeriodicSiteField}
    (H : StripProperty Δ a α (rotateField f)) : StripProperty Δ a (α + 1) f := by
  obtain ⟨n, hn, refls, h1, h2, h3⟩ := H
  refine ⟨n, hn, fun j => rotateField (rotateField (refls j)), ?_, ?_, ?_⟩
  · simpa only [pressure_rotateField] using h1
  · intro j
    have hα : α + 1 + 1 + 1 = α := by fin_cases α <;> rfl
    rw [bondMean_rotateField, bondMean_rotateField, hα, h2]
  · simpa only [totalMean_rotateField, bondMean_rotateField] using h3

/-- The strip inequality for all three bond directions. -/
theorem stripProperty {Δ : ℝ} (hΔ : 0 ≤ Δ) (a : Comp) (α : Fin 3) (f : PeriodicSiteField) :
    StripProperty Δ a α f := by
  fin_cases α
  · exact stripProperty_zero hΔ a f
  · exact (stripProperty_zero hΔ a (rotateField f)).of_rotateField
  · exact (stripProperty_zero hΔ a (rotateField (rotateField f))).of_rotateField.of_rotateField

theorem isPeriodicField_zero : IsPeriodicField fun _ => 0 := ⟨1, one_pos, fun _ _ _ => rfl⟩

theorem bondMean_zero_field (α : Fin 3) : bondMean (fun _ => 0) α = 0 := by
  unfold bondMean
  split
  · simp [bondDiffSq]
  · rfl

/-- The periodic fields with the bulk energy density form a system as in the abstract
argument. -/
def bulkSystem {Δ : ℝ} (hΔ : 0 ≤ Δ) (a : Comp) (hg : 0 < a.coupling Δ) :
    BulkFieldSystem PeriodicSiteField where
  zero := ⟨fun _ => 0, isPeriodicField_zero⟩
  g := a.coupling Δ
  hg_pos := hg
  p := pressure Δ a
  D α f := bondMean f.1 α
  hD_nonneg α f := bondMean_nonneg f.1 α
  hD_zero := bondMean_zero_field
  hCS f := by
    have h1 := neg_energyDensity_le hg f.2
      (isEnergyDensity_pressure Δ a ⟨fun _ => 0, isPeriodicField_zero⟩)
      (isEnergyDensity_pressure Δ a f)
    simp only at h1 ⊢
    linarith
  hStrip α f := stripProperty hΔ a α f

end BulkSystem

/-- **Theorem 2.2.** -/
theorem gaussianDomination : Statement22 := by
  intro Δ a hΔ hg h hh
  exact ⟨_, _, isEnergyDensity_pressure Δ a ⟨fun _ => 0, isPeriodicField_zero⟩,
    isEnergyDensity_pressure Δ a ⟨h, hh⟩, thm_2_2_bulk_gdom_proof (bulkSystem hΔ a hg) ⟨h, hh⟩⟩

end HoneycombXXZ
