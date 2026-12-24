-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.OpenEnergy

/-!
# The thermodynamic limit of the ground-state energy with a periodic site field
-/

@[expose] public section

open scoped Matrix BigOperators
open Filter Topology

noncomputable section

namespace HoneycombXXZ

private def energyTileRep (D : PeriodicDomain) (x : Cell) : Cell :=
  Classical.choose ((D.existsUnique x).exists)

private theorem energyTileRep_spec (D : PeriodicDomain) (x : Cell) :
    energyTileRep D x ∈ D.cells ∧ x - energyTileRep D x ∈ D.periods :=
  Classical.choose_spec ((D.existsUnique x).exists)

private def energyTileShift (D : PeriodicDomain) (x : Cell) : Cell :=
  x - energyTileRep D x

private theorem energyTileShift_mem (D : PeriodicDomain) (x : Cell) :
    energyTileShift D x ∈ D.periods :=
  (energyTileRep_spec D x).2

private theorem energyTileShift_add (D : PeriodicDomain) {t d : Cell}
    (ht : t ∈ D.cells) (hd : d ∈ D.periods) :
    energyTileShift D (t + d) = d := by
  have hr : energyTileRep D (t + d) = t := by
    apply (D.existsUnique (t + d)).unique (energyTileRep_spec D (t + d))
    refine ⟨ht, ?_⟩
    have heq : t + d - t = d := by abel
    simpa only [heq] using hd
  change t + d - energyTileRep D (t + d) = d
  rw [hr]
  abel

private def energyTileFull (D : PeriodicDomain) (F : Finset Cell) (d : Cell) : Prop :=
  ∀ t ∈ D.cells, t + d ∈ F

private def energyInnerShifts (D : PeriodicDomain) (F : Finset Cell) : Finset Cell := by
  classical
  exact (F.image (energyTileShift D)).filter (energyTileFull D F)

private def energyBadCells (D : PeriodicDomain) (F : Finset Cell) : Finset Cell := by
  classical
  exact F.filter fun x => ¬energyTileFull D F (energyTileShift D x)

private def energyTileDifferences (D : PeriodicDomain) : Finset Cell :=
  (D.cells ×ˢ D.cells).image fun p => p.2 - p.1

private def energyTileBoundaryCoeff (D : PeriodicDomain) : ℕ :=
  ∑ d ∈ energyTileDifferences D, (d.1.natAbs + d.2.natAbs)

private theorem energyInnerShifts_mem_periods (D : PeriodicDomain) (F : Finset Cell)
    {d : Cell} (hd : d ∈ energyInnerShifts D F) :
    d ∈ D.periods := by
  classical
  have hd' : d ∈ F.image (energyTileShift D) :=
    (Finset.mem_filter.mp hd).1
  obtain ⟨x, _, hxd⟩ := Finset.mem_image.mp hd'
  rw [← hxd]
  exact energyTileShift_mem D x

/-- The full tiles and the remaining cells partition a finite set. -/
private theorem energy_tile_card_identity (D : PeriodicDomain) (F : Finset Cell) :
    (energyInnerShifts D F).card * D.cells.card + (energyBadCells D F).card = F.card := by
  classical
  let G : Finset Cell := F.filter fun x => energyTileFull D F (energyTileShift D x)
  have hcards :
      (energyInnerShifts D F ×ˢ D.cells).card = G.card := by
    apply Finset.card_bij (fun z _ => z.2 + z.1)
    · intro z hz
      obtain ⟨hzd, hzt⟩ := Finset.mem_product.mp hz
      have hfull : energyTileFull D F z.1 :=
        (Finset.mem_filter.mp hzd).2
      have hshift : energyTileShift D (z.2 + z.1) = z.1 :=
        energyTileShift_add D hzt (energyInnerShifts_mem_periods D F hzd)
      apply Finset.mem_filter.mpr
      refine ⟨hfull z.2 hzt, ?_⟩
      rw [hshift]
      exact hfull
    · intro z hz w hw heq
      obtain ⟨hzd, hzt⟩ := Finset.mem_product.mp hz
      obtain ⟨hwd, hwt⟩ := Finset.mem_product.mp hw
      have hzshift : energyTileShift D (z.2 + z.1) = z.1 :=
        energyTileShift_add D hzt (energyInnerShifts_mem_periods D F hzd)
      have hwshift : energyTileShift D (w.2 + w.1) = w.1 :=
        energyTileShift_add D hwt (energyInnerShifts_mem_periods D F hwd)
      have hd : z.1 = w.1 := by
        calc
          z.1 = energyTileShift D (z.2 + z.1) := hzshift.symm
          _ = energyTileShift D (w.2 + w.1) := congrArg (energyTileShift D) heq
          _ = w.1 := hwshift
      have ht : z.2 = w.2 := by
        have heq' : z.2 + w.1 = w.2 + w.1 := by
          simpa only [hd] using heq
        exact add_right_cancel heq'
      exact Prod.ext hd ht
    · intro x hx
      change x ∈ F.filter (fun x => energyTileFull D F (energyTileShift D x)) at hx
      obtain ⟨hxF, hxfull⟩ := Finset.mem_filter.mp hx
      refine ⟨(energyTileShift D x, energyTileRep D x), ?_, ?_⟩
      · apply Finset.mem_product.mpr
        constructor
        · apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_image.mpr ⟨x, hxF, rfl⟩, hxfull⟩
        · exact (energyTileRep_spec D x).1
      · change energyTileRep D x + energyTileShift D x = x
        dsimp only [energyTileShift]
        abel
  have hdisj : Disjoint G (energyBadCells D F) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxfull : energyTileFull D F (energyTileShift D x) :=
      (Finset.mem_filter.mp hx).2
    have hxnot : ¬energyTileFull D F (energyTileShift D x) :=
      (Finset.mem_filter.mp hy).2
    exact hxnot hxfull
  have hunion : G ∪ energyBadCells D F = F := by
    ext x
    simp only [G, energyBadCells, Finset.mem_union, Finset.mem_filter]
    tauto
  calc
    (energyInnerShifts D F).card * D.cells.card + (energyBadCells D F).card =
        (energyInnerShifts D F ×ˢ D.cells).card + (energyBadCells D F).card := by
      rw [Finset.card_product]
    _ = G.card + (energyBadCells D F).card := by rw [hcards]
    _ = (G ∪ energyBadCells D F).card :=
      (Finset.card_union_of_disjoint hdisj).symm
    _ = F.card := by rw [hunion]

/-- A cell in a non-full tile can be moved out of `F` by a difference of tile cells. -/
private theorem energyBadCells_card_le (D : PeriodicDomain) (F : Finset Cell) :
    (energyBadCells D F).card ≤
      energyTileBoundaryCoeff D * (boundaryCells F).card := by
  classical
  have hsub :
      energyBadCells D F ⊆
        (energyTileDifferences D).biUnion
          (fun d => F.filter fun x => x + d ∉ F) := by
    intro x hx
    have hx' : x ∈ F ∧ ¬energyTileFull D F (energyTileShift D x) :=
      Finset.mem_filter.mp hx
    obtain ⟨hxF, hxnot⟩ := hx'
    change ¬∀ t ∈ D.cells, t + energyTileShift D x ∈ F at hxnot
    push_neg at hxnot
    obtain ⟨t, ht, htout⟩ := hxnot
    have hd : t - energyTileRep D x ∈ energyTileDifferences D := by
      apply Finset.mem_image.mpr
      refine ⟨(energyTileRep D x, t), ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨(energyTileRep_spec D x).1, ht⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨t - energyTileRep D x, hd, Finset.mem_filter.mpr ⟨hxF, ?_⟩⟩
    have heq :
        x + (t - energyTileRep D x) = t + energyTileShift D x := by
      dsimp only [energyTileShift]
      abel
    rw [heq]
    exact htout
  calc
    (energyBadCells D F).card ≤
        ((energyTileDifferences D).biUnion
          (fun d => F.filter fun x => x + d ∉ F)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ d ∈ energyTileDifferences D, (F.filter fun x => x + d ∉ F).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ d ∈ energyTileDifferences D,
        (d.1.natAbs + d.2.natAbs) * (boundaryCells F).card :=
      Finset.sum_le_sum fun d _ => card_filter_add_notMem_le F d
    _ = energyTileBoundaryCoeff D * (boundaryCells F).card := by
      simp only [energyTileBoundaryCoeff, Finset.sum_mul]

private theorem energy_full_tile_fiber (D : PeriodicDomain) (F : Finset Cell)
    {d : Cell} (hd : d ∈ D.periods) (hfull : energyTileFull D F d) :
    (F.filter fun x => energyTileShift D x = d) =
      D.cells.map (Equiv.addRight d).toEmbedding := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨_, hshift⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_map.mpr
    refine ⟨energyTileRep D x, (energyTileRep_spec D x).1, ?_⟩
    change energyTileRep D x + d = x
    rw [← hshift]
    dsimp only [energyTileShift]
    abel
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hx
    apply Finset.mem_filter.mpr
    exact ⟨hfull t ht, energyTileShift_add D ht hd⟩

private theorem energyTileRep_step_not_mem (D : PeriodicDomain) (x : Cell) (α : Fin 3)
    (hneq : energyTileShift D x ≠ energyTileShift D (x + step α)) :
    energyTileRep D x + step α ∉ D.cells := by
  intro ht
  have heq :
      x + step α = (energyTileRep D x + step α) + energyTileShift D x := by
    dsimp only [energyTileShift]
    abel
  have hshift :
      energyTileShift D (x + step α) = energyTileShift D x := by
    rw [heq]
    exact energyTileShift_add D ht (energyTileShift_mem D x)
  exact hneq hshift.symm

/-- Encode a cut bond either by a full tile and one of its leaving bonds,
or by its initial bad cell and its direction. -/
private theorem energy_cross_label_bonds_card_le (D : PeriodicDomain) (F : Finset Cell) :
    ((F ×ˢ Finset.univ).filter fun b : Cell × Fin 3 =>
      b.1 + step b.2 ∈ F ∧
        energyTileShift D b.1 ≠ energyTileShift D (b.1 + step b.2)).card
      ≤ (energyInnerShifts D F).card * (leavingBonds D.cells).card
        + (energyBadCells D F).card * 3 := by
  classical
  let X : Finset (Cell × Fin 3) :=
    (F ×ˢ Finset.univ).filter fun b =>
      b.1 + step b.2 ∈ F ∧
        energyTileShift D b.1 ≠ energyTileShift D (b.1 + step b.2)
  let Y : Type :=
    ((energyInnerShifts D F) × (leavingBonds D.cells)) ⊕
      ((energyBadCells D F) × Fin 3)
  let f : X → Y := fun b => by
    have hbF : b.1.1 ∈ F :=
      (Finset.mem_product.mp (Finset.mem_filter.mp b.2).1).1
    have hbneq :
        energyTileShift D b.1.1 ≠ energyTileShift D (b.1.1 + step b.1.2) :=
      (Finset.mem_filter.mp b.2).2.2
    by_cases hb : energyTileFull D F (energyTileShift D b.1.1)
    · exact Sum.inl
        (⟨energyTileShift D b.1.1,
            Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨b.1.1, hbF, rfl⟩, hb⟩⟩,
          ⟨(energyTileRep D b.1.1, b.1.2),
            Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr
                  ⟨(energyTileRep_spec D b.1.1).1, Finset.mem_univ _⟩,
                energyTileRep_step_not_mem D b.1.1 b.1.2 hbneq⟩⟩)
    · exact Sum.inr
        (⟨b.1.1, Finset.mem_filter.mpr ⟨hbF, hb⟩⟩, b.1.2)
  let g : Y → Cell × Fin 3 :=
    Sum.elim
      (fun z =>
        ((z.2 : Cell × Fin 3).1 + (z.1 : Cell), (z.2 : Cell × Fin 3).2))
      (fun z => ((z.1 : Cell), z.2))
  have hgf (b : X) : g (f b) = (b : Cell × Fin 3) := by
    by_cases hb : energyTileFull D F (energyTileShift D b.1.1)
    · have heq :
          (energyTileRep D b.1.1 + energyTileShift D b.1.1, b.1.2) =
            (b : Cell × Fin 3) := by
        apply Prod.ext
        · change
            energyTileRep D b.1.1 + (b.1.1 - energyTileRep D b.1.1) = b.1.1
          abel
        · rfl
      simpa [f, g, hb] using heq
    · simp [f, g, hb]
  have hf : Function.Injective f := by
    intro b c hbc
    apply Subtype.ext
    exact (hgf b).symm.trans ((congrArg g hbc).trans (hgf c))
  have hcard := Fintype.card_le_of_injective f hf
  simpa [X, Y] using hcard

/-- Cutting off the full tiles leaves an energy error controlled by their leaving bonds
and by the number of cells in non-full tiles. -/
private theorem openEnergy_inner_tiles_estimate
    {Δ : ℝ} {a : Comp} {h : Site → ℝ} {M : ℝ}
    (hM : BondBounded h M) (D : PeriodicDomain) (hD : D.IsPeriodic h)
    (F : Finset Cell) :
    |openEnergy Δ a h F -
        ((energyInnerShifts D F).card : ℝ) * openEnergy Δ a h D.cells|
      ≤ bondBound Δ a M * (energyInnerShifts D F).card * (leavingBonds D.cells).card
        + 6 * bondBound Δ a M * (energyBadCells D F).card := by
  classical
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM (0 : Cell) (0 : Fin 3))
  have hK : 0 ≤ bondBound Δ a M := by
    unfold bondBound
    positivity
  let I : Finset Cell := F.image (energyTileShift D)
  let J : Finset Cell := I.filter fun d => ¬energyTileFull D F d
  let E : Cell → ℝ := fun d =>
    openEnergy Δ a h (F.filter fun x => energyTileShift D x = d)
  let q : ℝ := openEnergy Δ a h D.cells
  let X : Finset (Cell × Fin 3) :=
    (F ×ˢ Finset.univ).filter fun b =>
      b.1 + step b.2 ∈ F ∧
        energyTileShift D b.1 ≠ energyTileShift D (b.1 + step b.2)
  have hfullEnergy :
      ∀ d ∈ energyInnerShifts D F, E d = q := by
    intro d hd
    change
      openEnergy Δ a h (F.filter fun x => energyTileShift D x = d) =
        openEnergy Δ a h D.cells
    rw [energy_full_tile_fiber D F
      (energyInnerShifts_mem_periods D F hd) (Finset.mem_filter.mp hd).2]
    exact openEnergy_translate Δ a h d
      (hD d (energyInnerShifts_mem_periods D F hd)) D.cells
  have hsplit :
      (∑ d ∈ I, E d) =
        ((energyInnerShifts D F).card : ℝ) * q + (∑ d ∈ J, E d) := by
    have hpoint :
        (∑ d ∈ I, E d) =
          (∑ d ∈ energyInnerShifts D F, E d) + (∑ d ∈ J, E d) := by
      change
        (∑ d ∈ I, E d) =
          (∑ d ∈ I.filter (energyTileFull D F), E d) +
            (∑ d ∈ I.filter (fun d => ¬energyTileFull D F d), E d)
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hf : energyTileFull D F d <;> simp [hf]
    rw [hpoint]
    congr 1
    calc
      (∑ d ∈ energyInnerShifts D F, E d) =
          ∑ d ∈ energyInnerShifts D F, q :=
        Finset.sum_congr rfl hfullEnergy
      _ = ((energyInnerShifts D F).card : ℝ) * q := by
        simp [nsmul_eq_mul]
  have hbadcount :
      (∑ d ∈ J, (F.filter fun x => energyTileShift D x = d).card) =
        (energyBadCells D F).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext x
    simp only [energyBadCells, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxJ⟩
      exact ⟨hx, (Finset.mem_filter.mp hxJ).2⟩
    · rintro ⟨hx, hxnot⟩
      refine ⟨hx, Finset.mem_filter.mpr ⟨?_, hxnot⟩⟩
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hbadenergy :
      |∑ d ∈ J, E d| ≤
        3 * bondBound Δ a M * (energyBadCells D F).card := by
    calc
      |∑ d ∈ J, E d| ≤ ∑ d ∈ J, |E d| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ J,
          3 * bondBound Δ a M *
            ((F.filter fun x => energyTileShift D x = d).card : ℝ) :=
        Finset.sum_le_sum fun d _ =>
          abs_openEnergy_le (Δ := Δ) (a := a) hM _
      _ = 3 * bondBound Δ a M * (energyBadCells D F).card := by
        rw [← Finset.mul_sum]
        congr 1
        exact_mod_cast hbadcount
  have hcut :
      |openEnergy Δ a h F - (∑ d ∈ I, E d)| ≤
        bondBound Δ a M * X.card :=
    abs_openEnergy_sub_sum_le (Δ := Δ) (a := a) hM F (energyTileShift D)
  have hcross :
      (X.card : ℝ) ≤
        ((energyInnerShifts D F).card : ℝ) * (leavingBonds D.cells).card +
          ((energyBadCells D F).card : ℝ) * 3 := by
    exact_mod_cast energy_cross_label_bonds_card_le D F
  calc
    |openEnergy Δ a h F - ((energyInnerShifts D F).card : ℝ) * q| =
        |(openEnergy Δ a h F - (∑ d ∈ I, E d)) + (∑ d ∈ J, E d)| := by
      congr 1
      rw [hsplit]
      ring
    _ ≤ |openEnergy Δ a h F - (∑ d ∈ I, E d)| + |∑ d ∈ J, E d| :=
      abs_add_le _ _
    _ ≤ bondBound Δ a M * X.card +
        3 * bondBound Δ a M * (energyBadCells D F).card :=
      add_le_add hcut hbadenergy
    _ ≤ bondBound Δ a M *
          (((energyInnerShifts D F).card : ℝ) * (leavingBonds D.cells).card +
            ((energyBadCells D F).card : ℝ) * 3) +
        3 * bondBound Δ a M * (energyBadCells D F).card :=
      add_le_add (mul_le_mul_of_nonneg_left hcross hK) le_rfl
    _ = bondBound Δ a M * (energyInnerShifts D F).card *
          (leavingBonds D.cells).card +
        6 * bondBound Δ a M * (energyBadCells D F).card := by
      ring

/-- The finite combinatorial estimate needed for the Følner-limit argument. -/
private theorem openEnergy_tile_boundary_estimate
    {Δ : ℝ} {a : Comp} {h : Site → ℝ} {M : ℝ}
    (hM : BondBounded h M) (D : PeriodicDomain) (hD : D.IsPeriodic h) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ F : Finset Cell, F.Nonempty →
        |openEnergy Δ a h F / F.card - openEnergy Δ a h D.cells / D.cells.card|
          ≤ bondBound Δ a M * (leavingBonds D.cells).card / D.cells.card
            + L * ((boundaryCells F).card : ℝ) / F.card := by
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM (0 : Cell) (0 : Fin 3))
  have hK : 0 ≤ bondBound Δ a M := by
    unfold bondBound
    positivity
  have hTcard : (0 : ℝ) < D.cells.card := by
    obtain ⟨c, hc, _⟩ := D.existsUnique (0 : Cell)
    exact_mod_cast (Finset.card_pos.mpr ⟨c, hc.1⟩)
  let A : ℝ :=
    6 * bondBound Δ a M + |openEnergy Δ a h D.cells| / D.cells.card
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  refine ⟨A * (energyTileBoundaryCoeff D : ℝ),
    mul_nonneg hA (Nat.cast_nonneg _), ?_⟩
  intro F hF
  have hFcard : (0 : ℝ) < F.card := by
    exact_mod_cast (Finset.card_pos.mpr hF)
  have hB0 : (0 : ℝ) ≤ (energyBadCells D F).card := by positivity
  have hcount :
      ((energyInnerShifts D F).card : ℝ) * (D.cells.card : ℝ) +
        ((energyBadCells D F).card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast (energy_tile_card_identity D F)
  have hN :
      ((energyInnerShifts D F).card : ℝ) =
        ((F.card : ℝ) - (energyBadCells D F).card) / (D.cells.card : ℝ) := by
    apply (eq_div_iff (ne_of_gt hTcard)).2
    linarith
  have hNratio :
      ((energyInnerShifts D F).card : ℝ) / (F.card : ℝ) ≤
        1 / (D.cells.card : ℝ) := by
    apply (div_le_div_iff₀ hFcard hTcard).2
    nlinarith [hcount]
  have hbad :
      ((energyBadCells D F).card : ℝ) ≤
        (energyTileBoundaryCoeff D : ℝ) * ((boundaryCells F).card : ℝ) := by
    exact_mod_cast (energyBadCells_card_le D F)
  have hbadRatio :
      ((energyBadCells D F).card : ℝ) / (F.card : ℝ) ≤
        (energyTileBoundaryCoeff D : ℝ) * ((boundaryCells F).card : ℝ) / F.card :=
    div_le_div_of_nonneg_right hbad hFcard.le
  have henergy := openEnergy_inner_tiles_estimate (Δ := Δ) (a := a) hM D hD F
  calc
    |openEnergy Δ a h F / F.card - openEnergy Δ a h D.cells / D.cells.card| =
        |(openEnergy Δ a h F -
              ((energyInnerShifts D F).card : ℝ) * openEnergy Δ a h D.cells) / F.card -
          (openEnergy Δ a h D.cells / D.cells.card) *
            (((energyBadCells D F).card : ℝ) / F.card)| := by
      congr 1
      rw [hN]
      field_simp [ne_of_gt hFcard, ne_of_gt hTcard] <;> ring
    _ ≤ |(openEnergy Δ a h F -
              ((energyInnerShifts D F).card : ℝ) * openEnergy Δ a h D.cells) / F.card| +
          |(openEnergy Δ a h D.cells / D.cells.card) *
            (((energyBadCells D F).card : ℝ) / F.card)| :=
      abs_sub _ _
    _ = |openEnergy Δ a h F -
              ((energyInnerShifts D F).card : ℝ) * openEnergy Δ a h D.cells| / F.card +
          (|openEnergy Δ a h D.cells| / D.cells.card) *
            (((energyBadCells D F).card : ℝ) / F.card) := by
      simp only [abs_div, abs_mul, abs_of_pos hFcard, abs_of_pos hTcard,
        abs_of_nonneg hB0]
    _ ≤ (bondBound Δ a M * (energyInnerShifts D F).card *
              (leavingBonds D.cells).card +
            6 * bondBound Δ a M * (energyBadCells D F).card) / F.card +
          (|openEnergy Δ a h D.cells| / D.cells.card) *
            (((energyBadCells D F).card : ℝ) / F.card) :=
      add_le_add (div_le_div_of_nonneg_right henergy hFcard.le) le_rfl
    _ = bondBound Δ a M * (leavingBonds D.cells).card *
          (((energyInnerShifts D F).card : ℝ) / F.card) +
        A * (((energyBadCells D F).card : ℝ) / F.card) := by
      dsimp only [A]
      ring
    _ ≤ bondBound Δ a M * (leavingBonds D.cells).card *
          (1 / (D.cells.card : ℝ)) +
        A * (((energyBadCells D F).card : ℝ) / F.card) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hNratio
          (mul_nonneg hK (Nat.cast_nonneg _))) le_rfl
    _ = bondBound Δ a M * (leavingBonds D.cells).card / D.cells.card +
        A * (((energyBadCells D F).card : ℝ) / F.card) := by ring
    _ ≤ bondBound Δ a M * (leavingBonds D.cells).card / D.cells.card +
        A * ((energyTileBoundaryCoeff D : ℝ) *
          ((boundaryCells F).card : ℝ) / F.card) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hbadRatio hA)
    _ = bondBound Δ a M * (leavingBonds D.cells).card / D.cells.card +
        (A * (energyTileBoundaryCoeff D : ℝ)) *
          ((boundaryCells F).card : ℝ) / F.card := by ring

/-- The energy per site of a large Følner set is close to that of one tile. -/
theorem eventually_abs_openEnergy_sub_le {Δ : ℝ} {a : Comp} {h : Site → ℝ} {M : ℝ}
    (hM : BondBounded h M) (D : PeriodicDomain) (hD : D.IsPeriodic h) {C : ℕ → Finset Cell}
    (hC : IsFolner C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, |openEnergy Δ a h (C n) / (C n).card - openEnergy Δ a h D.cells / D.cells.card|
      ≤ bondBound Δ a M * (leavingBonds D.cells).card / D.cells.card + ε := by
  obtain ⟨L, _, hL⟩ :=
    openEnergy_tile_boundary_estimate (Δ := Δ) (a := a) hM D hD
  have hlim :
      Tendsto
        (fun n => L * ((boundaryCells (C n)).card : ℝ) / (C n).card)
        atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hC.2.const_mul L
  have hsmall :
      ∀ᶠ n in atTop,
        L * ((boundaryCells (C n)).card : ℝ) / (C n).card < ε :=
    (tendsto_order.1 hlim).2 ε hε
  filter_upwards [hsmall] with n hn
  exact (hL (C n) (hC.1 n)).trans
    (add_le_add le_rfl (le_of_lt hn))

/-- Periodic square domains can have arbitrarily small boundary error. -/
private theorem exists_periodicDomain_small_boundary
    (Δ : ℝ) (a : Comp) {h : Site → ℝ} (hh : IsPeriodicField h)
    {M : ℝ} (hM0 : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : PeriodicDomain, D.IsPeriodic h ∧
      bondBound Δ a M * (leavingBonds D.cells).card / D.cells.card < ε := by
  obtain ⟨P, hP, hperiod⟩ := hh
  have hK : 0 ≤ bondBound Δ a M := by
    unfold bondBound
    positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (12 * bondBound Δ a M / ε)
  let n : ℕ := P * (m + 1)
  have hn : 0 < n := Nat.mul_pos hP (Nat.succ_pos m)
  have hside : m + 1 ≤ n := by
    dsimp only [n]
    simpa only [one_mul] using
      (Nat.mul_le_mul_right (m + 1) (show 1 ≤ P by omega))
  refine ⟨squareDomain n hn, ?_, ?_⟩
  · intro d hd c s
    change
      d.1 ∈ AddSubgroup.zmultiples (n : ℤ) ∧
        d.2 ∈ AddSubgroup.zmultiples (n : ℤ) at hd
    obtain ⟨u, hu⟩ := Int.mem_zmultiples_iff.mp hd.1
    obtain ⟨v, hv⟩ := Int.mem_zmultiples_iff.mp hd.2
    have hd' :
        d = (P : ℤ) •
          ((((m + 1 : ℕ) : ℤ) * u), (((m + 1 : ℕ) : ℤ) * v)) := by
      ext <;> simp [hu, hv, n, smul_eq_mul, mul_assoc]
    rw [hd']
    exact hperiod c _ s
  · have hnR : (0 : ℝ) < n := by
      exact_mod_cast hn
    have hcard :
        (((squareDomain n hn).cells).card : ℝ) = (n : ℝ) ^ 2 := by
      change ((box n).card : ℝ) = (n : ℝ) ^ 2
      exact_mod_cast card_box n
    have hleaveNat : (leavingBonds (box n)).card ≤ 12 * n := by
      have h₁ := card_leavingBonds_le (box n)
      have h₂ := card_boundaryCells_box_le n
      omega
    have hleave :
        ((leavingBonds (squareDomain n hn).cells).card : ℝ) ≤ 12 * (n : ℝ) := by
      change ((leavingBonds (box n)).card : ℝ) ≤ 12 * (n : ℝ)
      exact_mod_cast hleaveNat
    have hmR : (m : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_trans (Nat.le_succ m) hside)
    have hthreshold :
        12 * bondBound Δ a M < (n : ℝ) * ε :=
      (div_lt_iff₀ hε).mp (lt_of_lt_of_le hm hmR)
    rw [hcard]
    apply (div_lt_iff₀ (pow_pos hnR 2)).2
    have hmul := mul_le_mul_of_nonneg_left hleave hK
    have hstrict := mul_lt_mul_of_pos_right hthreshold hnR
    nlinarith

/-- **The thermodynamic limit exists** along every Følner sequence, with the same value. -/
theorem exists_isEnergyDensity (Δ : ℝ) (a : Comp) {h : Site → ℝ} (hh : IsPeriodicField h) :
    ∃ e : ℝ, IsEnergyDensity Δ a h e := by
  obtain ⟨M, hM0, hM⟩ := hh.exists_bondBounded
  have happrox :
      ∀ η : ℝ, 0 < η →
        ∃ q : ℝ, ∀ C : ℕ → Finset Cell, IsFolner C →
          ∀ᶠ n in atTop, |openEnergy Δ a h (C n) / (C n).card - q| < η := by
    intro η hη
    obtain ⟨D, hD, hsmall⟩ :=
      exists_periodicDomain_small_boundary Δ a hh hM0 (half_pos hη)
    refine ⟨openEnergy Δ a h D.cells / D.cells.card, ?_⟩
    intro C hC
    filter_upwards
      [eventually_abs_openEnergy_sub_le
        (Δ := Δ) (a := a) hM D hD hC (half_pos hη)] with n hn
    linarith
  let u : ℕ → ℝ :=
    fun n => openEnergy Δ a h (box (n + 1)) / (box (n + 1)).card
  have hcu : CauchySeq u := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨q, hq⟩ := happrox (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ :=
      eventually_atTop.1 (hq (fun n => box (n + 1)) isFolner_box)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hm' : |u m - q| < ε / 2 := hN m hm
    have hn' : |u n - q| < ε / 2 := hN n hn
    calc
      dist (u m) (u n) ≤ dist (u m) q + dist (u n) q :=
        dist_triangle_right _ _ _
      _ < ε := by
        simp only [Real.dist_eq]
        linarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcu
  have hClim :
      ∀ C : ℕ → Finset Cell, IsFolner C →
        Tendsto
          (fun n => openEnergy Δ a h (C n) / (C n).card)
          atTop (𝓝 l) := by
    intro C hC
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨q, hq⟩ := happrox (ε / 2) (half_pos hε)
    have hlq : |l - q| ≤ ε / 2 := by
      apply le_of_tendsto ((hl.sub_const q).abs)
      filter_upwards [hq (fun n => box (n + 1)) isFolner_box] with n hn
      exact le_of_lt hn
    filter_upwards [hq C hC] with n hn
    calc
      dist (openEnergy Δ a h (C n) / (C n).card) l
          ≤ dist (openEnergy Δ a h (C n) / (C n).card) q + dist l q :=
        dist_triangle_right _ _ _
      _ < ε := by
        simp only [Real.dist_eq]
        linarith
  refine ⟨l / 2, ?_⟩
  intro C hC
  change
    Tendsto
      (fun n => openEnergy Δ a h (C n) / (2 * (C n).card))
      atTop (𝓝 (l / 2))
  convert (hClim C hC).div_const (2 : ℝ) using 1
  funext n
  simp only [div_div, mul_comm]

theorem IsEnergyDensity.unique {Δ : ℝ} {a : Comp} {h : Site → ℝ} {e e' : ℝ}
    (he : IsEnergyDensity Δ a h e) (he' : IsEnergyDensity Δ a h e') : e = e' := by
  exact tendsto_nhds_unique
    (he (fun n => box (n + 1)) isFolner_box)
    (he' (fun n => box (n + 1)) isFolner_box)

/-- The bulk energy density and the energy of one tile with open boundary. -/
theorem abs_energyDensity_sub_openEnergy_le {Δ : ℝ} {a : Comp} {h : Site → ℝ} {M e : ℝ}
    (hM : BondBounded h M) (he : IsEnergyDensity Δ a h e) (D : PeriodicDomain)
    (hD : D.IsPeriodic h) :
    |2 * D.cells.card * e - openEnergy Δ a h D.cells|
      ≤ bondBound Δ a M * (leavingBonds D.cells).card := by
  have hcard : (0 : ℝ) < D.cells.card := by
    obtain ⟨c, hc, _⟩ := D.existsUnique (0 : Cell)
    exact_mod_cast (Finset.card_pos.mpr ⟨c, hc.1⟩)
  have hE :
      Tendsto
        (fun n => openEnergy Δ a h (box (n + 1)) / (box (n + 1)).card)
        atTop (𝓝 (2 * e)) := by
    convert
      (he (fun n => box (n + 1)) isFolner_box).const_mul (2 : ℝ)
      using 1
    funext n
    change
      openEnergy Δ a h (box (n + 1)) / (box (n + 1)).card =
        2 * (openEnergy Δ a h (box (n + 1)) /
          (2 * (box (n + 1)).card))
    have hc : (0 : ℝ) < (box (n + 1)).card := by
      exact_mod_cast (Finset.card_pos.mpr (isFolner_box.1 n))
    field_simp [ne_of_gt hc] <;> ring
  have hratio :
      |2 * e - openEnergy Δ a h D.cells / D.cells.card|
        ≤ bondBound Δ a M * (leavingBonds D.cells).card / D.cells.card := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hlim :
        Tendsto
          (fun n =>
            |openEnergy Δ a h (box (n + 1)) / (box (n + 1)).card -
              openEnergy Δ a h D.cells / D.cells.card|)
          atTop
          (𝓝 |2 * e - openEnergy Δ a h D.cells / D.cells.card|) :=
      (hE.sub_const (openEnergy Δ a h D.cells / D.cells.card)).abs
    exact le_of_tendsto hlim
      (eventually_abs_openEnergy_sub_le
        (Δ := Δ) (a := a) hM D hD isFolner_box hε)
  calc
    |2 * D.cells.card * e - openEnergy Δ a h D.cells| =
        |(2 * e - openEnergy Δ a h D.cells / D.cells.card) *
          (D.cells.card : ℝ)| := by
      congr 1
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hcard)]
      ring
    _ = |2 * e - openEnergy Δ a h D.cells / D.cells.card| *
        (D.cells.card : ℝ) := by
      rw [abs_mul, abs_of_pos hcard]
    _ ≤ (bondBound Δ a M * (leavingBonds D.cells).card / D.cells.card) *
        (D.cells.card : ℝ) :=
      mul_le_mul_of_nonneg_right hratio hcard.le
    _ = bondBound Δ a M * (leavingBonds D.cells).card :=
      div_mul_cancel₀ _ (ne_of_gt hcard)

end HoneycombXXZ
