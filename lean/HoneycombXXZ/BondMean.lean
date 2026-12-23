-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.EnergyGeometry

/-!
# Averages of periodic functions over fundamental cells
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

private theorem periodicDomain_cell_eq (D : PeriodicDomain) {a b : Cell}
    (ha : a ∈ D.cells) (hb : b ∈ D.cells) (hab : a - b ∈ D.periods) :
    a = b := by
  obtain ⟨c, _, hu⟩ := D.existsUnique a
  exact (hu a ⟨ha, by simp⟩).trans (hu b ⟨hb, hab⟩).symm

/-- The sum of a function over a fundamental cell does not change under translations. -/
theorem PeriodicDomain.sum_add_right (D : PeriodicDomain) {f : Cell → ℝ}
    (hf : ∀ d ∈ D.periods, ∀ c, f (c + d) = f c) (x : Cell) :
    ∑ c ∈ D.cells, f (c + x) = ∑ c ∈ D.cells, f c := by
  classical
  let r : Cell → Cell := fun y => (D.existsUnique y).choose
  have hr (y : Cell) : r y ∈ D.cells ∧ y - r y ∈ D.periods :=
    (D.existsUnique y).choose_spec.1
  refine Finset.sum_bij (fun c _ => r (c + x)) ?_ ?_ ?_ ?_
  · intro c hc
    exact (hr (c + x)).1
  · intro c hc c' hc' heq
    have hm := D.periods.sub_mem (hr (c + x)).2 (hr (c' + x)).2
    have he :
        (c + x - r (c + x)) - (c' + x - r (c' + x)) = c - c' := by
      rw [heq]
      abel
    rw [he] at hm
    exact periodicDomain_cell_eq D hc hc' hm
  · intro b hb
    refine ⟨r (b - x), (hr (b - x)).1, ?_⟩
    have hp : r (b - x) + x - b ∈ D.periods := by
      have he : r (b - x) + x - b = -(b - x - r (b - x)) := by
        abel
      rw [he]
      exact D.periods.neg_mem (hr (b - x)).2
    exact
      ((D.existsUnique (r (b - x) + x)).choose_spec.2 b ⟨hb, hp⟩).symm
  · intro c hc
    calc
      f (c + x) = f (r (c + x) + (c + x - r (c + x))) := by
        congr 1
        abel
      _ = f (r (c + x)) := hf _ (hr (c + x)).2 _

/-- The average of a periodic function is the same over every fundamental cell. -/
theorem PeriodicDomain.card_mul_sum_eq (D E : PeriodicDomain) {f : Cell → ℝ}
    (hD : ∀ d ∈ D.periods, ∀ c, f (c + d) = f c) (hE : ∀ d ∈ E.periods, ∀ c, f (c + d) = f c) :
    (E.cells.card : ℝ) * ∑ c ∈ D.cells, f c = D.cells.card * ∑ c ∈ E.cells, f c := by
  have hinner (c : Cell) :
      (∑ y ∈ E.cells, f (c + y)) = ∑ y ∈ E.cells, f y := by
    simpa only [add_comm] using E.sum_add_right hE c
  calc
    (E.cells.card : ℝ) * ∑ c ∈ D.cells, f c =
        ∑ y ∈ E.cells, ∑ c ∈ D.cells, f (c + y) := by
      simp_rw [D.sum_add_right hD]
      simp [nsmul_eq_mul]
    _ = ∑ c ∈ D.cells, ∑ y ∈ E.cells, f (c + y) := Finset.sum_comm
    _ = D.cells.card * ∑ y ∈ E.cells, f y := by
      simp_rw [hinner]
      simp [nsmul_eq_mul]

theorem PeriodicDomain.card_pos (D : PeriodicDomain) : 0 < D.cells.card := by
  obtain ⟨c, ⟨hc, _⟩, _⟩ := D.existsUnique 0
  exact Finset.card_pos.mpr ⟨c, hc⟩

private theorem periodicDomain_average_eq (D E : PeriodicDomain) {f : Cell → ℝ}
    (hD : ∀ d ∈ D.periods, ∀ c, f (c + d) = f c)
    (hE : ∀ d ∈ E.periods, ∀ c, f (c + d) = f c) :
    (∑ c ∈ D.cells, f c) / (2 * D.cells.card) =
      (∑ c ∈ E.cells, f c) / (2 * E.cells.card) := by
  have hDpos : (0 : ℝ) < (D.cells.card : ℝ) := by
    exact_mod_cast D.card_pos
  have hEpos : (0 : ℝ) < (E.cells.card : ℝ) := by
    exact_mod_cast E.card_pos
  have hnD : (2 * (D.cells.card : ℝ)) ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) hDpos)
  have hnE : (2 * (E.cells.card : ℝ)) ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) hEpos)
  apply (div_eq_div_iff hnD hnE).2
  have he := D.card_mul_sum_eq E hD hE
  nlinarith only [he]

/-- The squared field difference along the bond `(c, α)`. -/
def bondDiffSq (h : Site → ℝ) (α : Fin 3) (c : Cell) : ℝ :=
  (h (c, false) - h (c + step α, true)) ^ 2

private theorem bondDiffSq_periodic {h : Site → ℝ} (D : PeriodicDomain)
    (hD : D.IsPeriodic h) (α : Fin 3) :
    ∀ d ∈ D.periods, ∀ c, bondDiffSq h α (c + d) = bondDiffSq h α c := by
  intro d hd c
  unfold bondDiffSq
  rw [hD d hd c false,
    show c + d + step α = c + step α + d by abel,
    hD d hd (c + step α) true]

/-- The mean squared field difference per site in the bond direction `α`. -/
def bondMean (h : Site → ℝ) (α : Fin 3) : ℝ := by
  classical
  exact if H : ∃ D : PeriodicDomain, D.IsPeriodic h then
    (∑ c ∈ H.choose.cells, bondDiffSq h α c) / (2 * H.choose.cells.card) else 0

theorem bondMean_eq {h : Site → ℝ} (D : PeriodicDomain) (hD : D.IsPeriodic h) (α : Fin 3) :
    bondMean h α = (∑ c ∈ D.cells, bondDiffSq h α c) / (2 * D.cells.card) := by
  classical
  have H : ∃ E : PeriodicDomain, E.IsPeriodic h := ⟨D, hD⟩
  rw [bondMean, dif_pos H]
  exact periodicDomain_average_eq H.choose D
    (bondDiffSq_periodic H.choose H.choose_spec α)
    (bondDiffSq_periodic D hD α)

theorem bondMean_nonneg (h : Site → ℝ) (α : Fin 3) : 0 ≤ bondMean h α := by
  classical
  unfold bondMean
  split_ifs with H
  · apply div_nonneg
    · apply Finset.sum_nonneg
      intro c hc
      exact sq_nonneg (h (c, false) - h (c + step α, true))
    · positivity
  · exact le_rfl

private theorem exists_periodicDomain {h : Site → ℝ} (hh : IsPeriodicField h) :
    ∃ D : PeriodicDomain, D.IsPeriodic h := by
  obtain ⟨P, hP, hper⟩ := hh
  refine ⟨squareDomain P hP, ?_⟩
  intro d hd c s
  change d.1 ∈ AddSubgroup.zmultiples (P : ℤ) ∧
    d.2 ∈ AddSubgroup.zmultiples (P : ℤ) at hd
  obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.mp hd.1
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hd.2
  have he : d = (P : ℤ) • (i, j) := by
    apply Prod.ext
    · change d.1 = (P : ℤ) • i
      simpa [zsmul_eq_mul, mul_comm] using hi.symm
    · change d.2 = (P : ℤ) • j
      simpa [zsmul_eq_mul, mul_comm] using hj.symm
  rw [he]
  exact hper c (i, j) s

private def mapPeriodicDomain (D : PeriodicDomain) (e : Cell ≃+ Cell) :
    PeriodicDomain where
  periods := D.periods.comap e.symm.toAddMonoidHom
  cells := D.cells.image e
  existsUnique := by
    intro x
    obtain ⟨c, ⟨hc, hp⟩, hu⟩ := D.existsUnique (e.symm x)
    refine ⟨e c, ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
    · change e.symm (x - e c) ∈ D.periods
      simpa only [map_sub, AddEquiv.symm_apply_apply] using hp
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy.1
      apply congrArg e
      apply hu b
      refine ⟨hb, ?_⟩
      have hp' : e.symm (x - e b) ∈ D.periods := hy.2
      simpa only [map_sub, AddEquiv.symm_apply_apply] using hp'

private def rotateCell : Cell ≃+ Cell where
  toFun c := (-c.1 - c.2, c.1)
  invFun c := (c.2, -c.1 - c.2)
  left_inv := by
    rintro ⟨i, j⟩
    apply Prod.ext <;> dsimp <;> ring
  right_inv := by
    rintro ⟨i, j⟩
    apply Prod.ext <;> dsimp <;> ring
  map_add' := by
    rintro ⟨i, j⟩ ⟨k, l⟩
    apply Prod.ext <;> dsimp <;> ring

/-- The rotation by 120 degrees permutes the bond directions, so it permutes the means. Here `φ` is
the additive bijection `(i, j) ↦ (-i-j, i)` of the cells. -/
theorem bondMean_comp_rotate {h h' : Site → ℝ} (hh : IsPeriodicField h) (hh' : IsPeriodicField h')
    (α β : Fin 3) (H : ∀ i j : ℤ, bondDiffSq h' α (i, j) = bondDiffSq h β (-i - j, i)) :
    bondMean h' α = bondMean h β := by
  classical
  obtain ⟨D, hD⟩ := exists_periodicDomain hh
  obtain ⟨E, hE⟩ := exists_periodicDomain hh'
  let R : PeriodicDomain := mapPeriodicDomain E rotateCell
  have hrel (c : Cell) :
      bondDiffSq h' α c = bondDiffSq h β (rotateCell c) := by
    obtain ⟨i, j⟩ := c
    exact H i j
  have hR :
      ∀ d ∈ R.periods, ∀ c,
        bondDiffSq h β (c + d) = bondDiffSq h β c := by
    intro d hd c
    have hdE : rotateCell.symm d ∈ E.periods := hd
    calc
      bondDiffSq h β (c + d) =
          bondDiffSq h' α (rotateCell.symm (c + d)) := by
        simpa using (hrel (rotateCell.symm (c + d))).symm
      _ = bondDiffSq h' α (rotateCell.symm c + rotateCell.symm d) := by
        rw [map_add]
      _ = bondDiffSq h' α (rotateCell.symm c) :=
        bondDiffSq_periodic E hE α _ hdE _
      _ = bondDiffSq h β c := by
        simpa using hrel (rotateCell.symm c)
  have hcard : R.cells.card = E.cells.card := by
    change (E.cells.image rotateCell).card = E.cells.card
    exact Finset.card_image_of_injective _ rotateCell.injective
  have hsum :
      (∑ c ∈ R.cells, bondDiffSq h β c) =
        ∑ c ∈ E.cells, bondDiffSq h' α c := by
    change (∑ c ∈ E.cells.image rotateCell, bondDiffSq h β c) = _
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun c _ => (hrel c).symm)
    · intro a ha b hb hab
      exact rotateCell.injective hab
  calc
    bondMean h' α =
        (∑ c ∈ E.cells, bondDiffSq h' α c) / (2 * E.cells.card) :=
      bondMean_eq E hE α
    _ = (∑ c ∈ R.cells, bondDiffSq h β c) / (2 * R.cells.card) := by
      rw [hsum, hcard]
    _ = (∑ c ∈ D.cells, bondDiffSq h β c) / (2 * D.cells.card) :=
      periodicDomain_average_eq R D hR (bondDiffSq_periodic D hD β)
    _ = bondMean h β := (bondMean_eq D hD β).symm

end HoneycombXXZ
