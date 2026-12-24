-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.State

/-!
# The graph balls are Følner sets
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

private def gbNeighbor (u : Site) (α : Fin 3) : Site :=
  if u.2 then (u.1 - step α, false) else (u.1 + step α, true)

private def gbTranslate (d : Cell) (u : Site) : Site :=
  (u.1 + d, u.2)

private def gbFlip (u : Site) : Site :=
  (u.1, !u.2)

private lemma gb_subset_succ (R : ℕ) :
    graphBall R ⊆ graphBall (R + 1) := by
  intro u hu
  change u ∈ graphBall R ∪ _
  exact Finset.mem_union_left _ hu

private lemma gb_mono : Monotone graphBall :=
  monotone_nat_of_le_succ gb_subset_succ

private lemma gb_nonempty (R : ℕ) : (graphBall R).Nonempty := by
  refine ⟨((0, 0), false), gb_mono (Nat.zero_le R) ?_⟩
  simp [graphBall]

private lemma gb_card_pos_real (R : ℕ) :
    0 < ((graphBall R).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr (gb_nonempty R)

private lemma gb_neighbor_mem {R : ℕ} {u : Site}
    (hu : u ∈ graphBall R) (α : Fin 3) :
    gbNeighbor u α ∈ graphBall (R + 1) := by
  change gbNeighbor u α ∈ graphBall R ∪
    (graphBall R).biUnion (fun v => Finset.univ.image (gbNeighbor v))
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨u, hu, Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩⟩)

private lemma gb_translate_neighbor (d : Cell) (u : Site) (α : Fin 3) :
    gbTranslate d (gbNeighbor u α) =
      gbNeighbor (gbTranslate d u) α := by
  rcases u with ⟨c, b⟩
  cases b <;>
    simp [gbTranslate, gbNeighbor, sub_eq_add_neg,
      add_assoc, add_left_comm, add_comm]

private lemma gb_translate_mem {k : ℕ} (d : Cell)
    (hd : (d, false) ∈ graphBall k) :
    ∀ (R : ℕ) (u : Site), u ∈ graphBall R →
      gbTranslate d u ∈ graphBall (R + k) := by
  intro R
  induction R with
  | zero =>
      intro u hu
      have hu' : u = ((0, 0), false) := by
        simpa only [graphBall, Finset.mem_singleton] using hu
      subst u
      change ((0 : Cell) + d, false) ∈ graphBall (0 + k)
      simpa only [zero_add] using hd
  | succ R ih =>
      intro u hu
      change u ∈ graphBall R ∪
        (graphBall R).biUnion (fun v => Finset.univ.image (gbNeighbor v)) at hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact gb_mono (by omega : R + k ≤ (R + 1) + k) (ih u hu)
      · rcases Finset.mem_biUnion.mp hu with ⟨v, hv, hu⟩
        rcases Finset.mem_image.mp hu with ⟨α, _, rfl⟩
        have h := gb_neighbor_mem (ih v hv) α
        rw [← gb_translate_neighbor d v α] at h
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc,
          Nat.add_left_comm, Nat.add_comm] using h

private lemma gb_two_step {R : ℕ} {c : Cell}
    (hc : (c, false) ∈ graphBall R) (α β : Fin 3) :
    (c + step α - step β, false) ∈ graphBall (R + 2) := by
  have h := gb_neighbor_mem (gb_neighbor_mem hc α) β
  simpa [gbNeighbor, Nat.add_assoc] using h

private def gbReachable (c : Cell) : Prop :=
  ∃ R, (c, false) ∈ graphBall R

private lemma gb_reachable_zero : gbReachable 0 := by
  refine ⟨0, ?_⟩
  change ((0, 0), false) ∈ graphBall 0
  exact Finset.mem_singleton_self _

private lemma gb_reachable_add {c d : Cell}
    (hc : gbReachable c) (hd : gbReachable d) :
    gbReachable (c + d) := by
  rcases hc with ⟨R, hR⟩
  rcases hd with ⟨S, hS⟩
  refine ⟨R + S, ?_⟩
  exact gb_translate_mem d hS R (c, false) hR

private lemma gb_reachable_diff (α β : Fin 3) :
    gbReachable (step α - step β) := by
  refine ⟨2, ?_⟩
  have hzero : ((0 : Cell), false) ∈ graphBall 0 := by
    change ((0, 0), false) ∈ graphBall 0
    exact Finset.mem_singleton_self _
  simpa only [zero_add, Nat.zero_add] using gb_two_step hzero α β

private lemma gb_reachable_nat_mul (a b : ℤ)
    (h : gbReachable (a, b)) (n : ℕ) :
    gbReachable ((n : ℤ) * a, (n : ℤ) * b) := by
  induction n with
  | zero =>
      simpa only [Nat.cast_zero, zero_mul] using
        (show gbReachable ((0 : ℤ), (0 : ℤ)) from gb_reachable_zero)
  | succ n ih =>
      have hh := gb_reachable_add ih h
      change gbReachable ((n : ℤ) * a + a, (n : ℤ) * b + b) at hh
      simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul] using hh

private lemma gb_reachable_int_mul (a b : ℤ)
    (hp : gbReachable (a, b)) (hn : gbReachable (-a, -b)) (i : ℤ) :
    gbReachable (i * a, i * b) := by
  cases i with
  | ofNat n =>
      exact gb_reachable_nat_mul a b hp n
  | negSucc n =>
      have hh := gb_reachable_nat_mul (-a) (-b) hn (n + 1)
      have heq : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by
        omega
      simpa only [heq, mul_neg, neg_mul] using hh

private lemma gb_reachable_cell (d : Cell) : gbReachable d := by
  rcases d with ⟨i, j⟩
  have hx : gbReachable (i, 0) := by
    have hp : gbReachable ((1 : ℤ), 0) := by
      simpa [step] using gb_reachable_diff (0 : Fin 3) (1 : Fin 3)
    have hn : gbReachable (-(1 : ℤ), -(0 : ℤ)) := by
      simpa [step] using gb_reachable_diff (1 : Fin 3) (0 : Fin 3)
    simpa only [mul_one, mul_zero] using
      gb_reachable_int_mul 1 0 hp hn i
  have hy : gbReachable (0, j) := by
    have hp : gbReachable ((0 : ℤ), 1) := by
      simpa [step] using gb_reachable_diff (0 : Fin 3) (2 : Fin 3)
    have hn : gbReachable (-(0 : ℤ), -(1 : ℤ)) := by
      simpa [step] using gb_reachable_diff (2 : Fin 3) (0 : Fin 3)
    simpa only [mul_zero, mul_one] using
      gb_reachable_int_mul 0 1 hp hn j
  have hh := gb_reachable_add hx hy
  change gbReachable (i + 0, 0 + j) at hh
  simpa only [add_zero, zero_add] using hh

private lemma gb_translate_injective (d : Cell) :
    Function.Injective (gbTranslate d) := by
  intro u v h
  apply Prod.ext
  · exact add_right_cancel (congrArg (fun w : Site => w.1) h)
  · simpa only [gbTranslate] using congrArg (fun w : Site => w.2) h

private lemma gb_flip_injective : Function.Injective gbFlip := by
  intro u v h
  have hh := congrArg gbFlip h
  simpa [gbFlip] using hh

private lemma gb_flip_mem {R : ℕ} {u : Site}
    (hu : u ∈ graphBall R) :
    gbFlip u ∈ graphBall (R + 1) := by
  have hh := gb_neighbor_mem hu (0 : Fin 3)
  have hzero : step (0 : Fin 3) = (0 : Cell) := rfl
  rcases u with ⟨c, b⟩
  cases b <;> simpa [gbFlip, gbNeighbor, hzero] using hh

private lemma gb_bool_partition (S : Finset Site) (s : Bool) :
    (S.filter fun u => u.2 = s).card +
      (S.filter fun u => u.2 = !s).card = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp
  | @insert u S hu ih =>
      cases s <;> cases h : u.2 <;>
        simp_all [Finset.filter_insert, Nat.add_assoc,
          Nat.add_left_comm, Nat.add_comm]

private lemma gb_double_count (R : ℕ) (s : Bool) :
    2 * ((graphBall R).filter fun u => u.2 = s).card ≤
      (graphBall (R + 1)).card := by
  classical
  let S := (graphBall R).filter fun u => u.2 = s
  have hdisj : Disjoint S (S.image gbFlip) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hu'
    rcases Finset.mem_image.mp hu' with ⟨v, hv, hvu⟩
    have hs : u.2 = s := (Finset.mem_filter.mp hu).2
    have hvs : v.2 = s := (Finset.mem_filter.mp hv).2
    have hb := congrArg (fun w : Site => w.2) hvu
    change (!v.2) = u.2 at hb
    cases s <;> simp_all
  have hsub : S ∪ S.image gbFlip ⊆ graphBall (R + 1) := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact gb_subset_succ R (Finset.mem_filter.mp hu).1
    · rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      exact gb_flip_mem (Finset.mem_filter.mp hv).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective S gb_flip_injective] at hcard
  change 2 * S.card ≤ _
  omega

private lemma gb_boundary_card_le {k : ℕ} (d : Cell)
    (hd : (d, false) ∈ graphBall k) (s : Bool) (R : ℕ) :
    ((graphBall R).filter fun u =>
      u.2 = s ∧ (u.1 + d, u.2) ∉ graphBall R).card +
      (graphBall R).card ≤ (graphBall (R + k)).card := by
  classical
  let S := (graphBall R).filter fun u =>
    u.2 = s ∧ gbTranslate d u ∉ graphBall R
  have hdisj : Disjoint (graphBall R) (S.image (gbTranslate d)) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hu'
    rcases Finset.mem_image.mp hu' with ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.mp hv).2.2 hu
  have hsub :
      graphBall R ∪ S.image (gbTranslate d) ⊆ graphBall (R + k) := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact gb_mono (by omega : R ≤ R + k) hu
    · rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      exact gb_translate_mem d hd R v (Finset.mem_filter.mp hv).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective S (gb_translate_injective d)] at hcard
  change S.card + (graphBall R).card ≤ _
  omega

/-- Six linear bounds describing a graph ball without recursion. -/
private def gbBounds (R : ℕ) (u : Site) : Prop :=
  let t : ℤ := if u.2 then 1 else 0
  2 * u.1.1 ≤ (R : ℤ) - t ∧
    -(R : ℤ) - t ≤ 2 * u.1.1 ∧
    2 * u.1.2 ≤ (R : ℤ) - t ∧
    -(R : ℤ) - t ≤ 2 * u.1.2 ∧
    2 * (u.1.1 + u.1.2) ≤ (R : ℤ) - t ∧
    -(R : ℤ) - t ≤ 2 * (u.1.1 + u.1.2)

private lemma gb_bounds_mono {R : ℕ} {u : Site}
    (h : gbBounds R u) : gbBounds (R + 1) u := by
  rcases u with ⟨⟨i, j⟩, s⟩
  cases s <;> simp [gbBounds] at h ⊢ <;> omega

private lemma gb_bounds_neighbor {R : ℕ} {u : Site}
    (h : gbBounds R u) (α : Fin 3) :
    gbBounds (R + 1) (gbNeighbor u α) := by
  rcases u with ⟨⟨i, j⟩, s⟩
  fin_cases α <;> cases s <;>
    simp [gbBounds, gbNeighbor, step] at h ⊢ <;> omega

private lemma gb_neighbor_twice (u : Site) (α : Fin 3) :
    gbNeighbor (gbNeighbor u α) α = u := by
  rcases u with ⟨c, b⟩
  cases b <;> simp [gbNeighbor]

set_option maxHeartbeats 2000000 in
private lemma gb_bounds_predecessor {R : ℕ} {u : Site}
    (h : gbBounds (R + 1) u) :
    gbBounds R u ∨
      gbBounds R (gbNeighbor u 0) ∨
      gbBounds R (gbNeighbor u 1) ∨
      gbBounds R (gbNeighbor u 2) := by
  rcases u with ⟨⟨i, j⟩, s⟩
  cases s <;> simp [gbBounds, gbNeighbor, step] at h ⊢ <;> omega

private lemma gb_mem_iff_bounds (R : ℕ) (u : Site) :
    u ∈ graphBall R ↔ gbBounds R u := by
  induction R generalizing u with
  | zero =>
      rcases u with ⟨⟨i, j⟩, s⟩
      cases s <;> simp [graphBall, gbBounds] <;> omega
  | succ R ih =>
      constructor
      · intro hu
        change u ∈ graphBall R ∪
          (graphBall R).biUnion (fun v => Finset.univ.image (gbNeighbor v)) at hu
        rcases Finset.mem_union.mp hu with hu | hu
        · exact gb_bounds_mono ((ih u).mp hu)
        · rcases Finset.mem_biUnion.mp hu with ⟨v, hv, hu⟩
          rcases Finset.mem_image.mp hu with ⟨α, _, rfl⟩
          exact gb_bounds_neighbor ((ih v).mp hv) α
      · intro hu
        have hneighbor (α : Fin 3) (h : gbBounds R (gbNeighbor u α)) :
            u ∈ graphBall (R + 1) := by
          simpa only [gb_neighbor_twice] using
            gb_neighbor_mem ((ih (gbNeighbor u α)).mpr h) α
        rcases gb_bounds_predecessor hu with h | h | h | h
        · exact gb_subset_succ R ((ih u).mpr h)
        · exact hneighbor 0 h
        · exact hneighbor 1 h
        · exact hneighbor 2 h

/-- Integer cells cut out by the same lower and upper bound on
the three coordinates `i`, `j`, and `i + j`. -/
private def gbHex (a b : ℤ) : Finset Cell :=
  ((Finset.Icc (-a) b).product (Finset.Icc (-a) b)).filter fun c =>
    -a ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ b

private lemma gb_mem_hex (a b : ℤ) (c : Cell) :
    c ∈ gbHex a b ↔
      ((-a ≤ c.1 ∧ c.1 ≤ b) ∧ (-a ≤ c.2 ∧ c.2 ≤ b)) ∧
        -a ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ b := by
  unfold gbHex
  constructor
  · intro hc
    rcases Finset.mem_filter.mp hc with ⟨hc, hsum⟩
    rcases Finset.mem_product.mp hc with ⟨hi, hj⟩
    exact ⟨⟨Finset.mem_Icc.mp hi, Finset.mem_Icc.mp hj⟩, hsum⟩
  · rintro ⟨⟨hi, hj⟩, hsum⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr hi, Finset.mem_Icc.mpr hj⟩, hsum⟩

private lemma gb_mem_image_layer (S : Finset Cell) (c : Cell) (s t : Bool) :
    (c, s) ∈ S.image (fun d : Cell => (d, t)) ↔ c ∈ S ∧ s = t := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨d, hd, h⟩
    have hfst : d = c := congrArg (fun u : Site => u.1) h
    have hsnd : t = s := congrArg (fun u : Site => u.2) h
    exact ⟨hfst ▸ hd, hsnd.symm⟩
  · rintro ⟨hc, rfl⟩
    exact Finset.mem_image.mpr ⟨c, hc, rfl⟩

private lemma gb_eq_layers (R : ℕ) :
    graphBall R =
      (gbHex ((R / 2 : ℕ) : ℤ) ((R / 2 : ℕ) : ℤ)).image
        (fun c : Cell => (c, false)) ∪
      (gbHex ((((R + 1) / 2 : ℕ) : ℤ))
        (((((R + 1) / 2 : ℕ) : ℤ)) - 1)).image
        (fun c : Cell => (c, true)) := by
  ext u
  rcases u with ⟨⟨i, j⟩, s⟩
  rw [gb_mem_iff_bounds]
  simp only [Finset.mem_union, gb_mem_image_layer]
  cases s <;> simp [gbBounds, gbHex] <;> omega

private lemma gb_card_layers (A B : Finset Cell) :
    (A.image (fun c : Cell => (c, false)) ∪
      B.image (fun c : Cell => (c, true))).card = A.card + B.card := by
  have hinj (s : Bool) : Function.Injective (fun c : Cell => ((c, s) : Site)) := by
    intro c d h
    exact congrArg (fun u : Site => u.1) h
  have hdisj : Disjoint
      (A.image (fun c : Cell => (c, false)))
      (B.image (fun c : Cell => (c, true))) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hv
    rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨d, hd, h⟩
    have h' := congrArg (fun u : Site => u.2) h
    simp at h'
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective A (hinj false),
    Finset.card_image_of_injective B (hinj true)]

/-- A finite family of integer rows. -/
private def gbRows (n : ℕ) (f lo hi : ℕ → ℤ) : Finset Cell :=
  (Finset.range n).biUnion fun k =>
    (Finset.Icc (lo k) (hi k)).image (fun j : ℤ => (f k, j))

private lemma gb_mem_rows (n : ℕ) (f lo hi : ℕ → ℤ) (c : Cell) :
    c ∈ gbRows n f lo hi ↔
      ∃ k < n, c.1 = f k ∧ lo k ≤ c.2 ∧ c.2 ≤ hi k := by
  constructor
  · intro hc
    rcases Finset.mem_biUnion.mp hc with ⟨k, hk, hc⟩
    rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
    exact ⟨k, Finset.mem_range.mp hk, rfl,
      (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩
  · rintro ⟨k, hk, hfst, hlo, hhi⟩
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩
    refine Finset.mem_image.mpr
      ⟨c.2, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, ?_⟩
    apply Prod.ext
    · exact hfst.symm
    · rfl

private lemma gb_rows_card (n : ℕ) (f lo hi : ℕ → ℤ)
    (hf : Function.Injective f)
    (hinterval : ∀ k < n, lo k ≤ hi k + 1) :
    ((gbRows n f lo hi).card : ℝ) =
      ∑ k ∈ Finset.range n, ((hi k : ℝ) + 1 - (lo k : ℝ)) := by
  classical
  have hdisj : ((Finset.range n : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => (Finset.Icc (lo k) (hi k)).image
        (fun j : ℤ => ((f k, j) : Cell))) := by
    intro i hi' j hj' hij
    refine Finset.disjoint_left.mpr ?_
    intro c hc hd
    rcases Finset.mem_image.mp hc with ⟨x, hx, hxc⟩
    rcases Finset.mem_image.mp hd with ⟨y, hy, hyc⟩
    have he : f i = f j :=
      congrArg (fun c : Cell => c.1) (hxc.trans hyc.symm)
    exact hij (hf he)
  unfold gbRows
  rw [Finset.card_biUnion hdisj, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hinj : Function.Injective (fun j : ℤ => ((f k, j) : Cell)) := by
    intro a b hab
    exact congrArg (fun c : Cell => c.2) hab
  rw [Finset.card_image_of_injective _ hinj]
  exact_mod_cast Int.card_Icc_of_le (lo k) (hi k)
    (hinterval k (Finset.mem_range.mp hk))

private lemma gb_rows_disjoint (n m : ℕ) (lo hi lo' hi' : ℕ → ℤ) :
    Disjoint
      (gbRows n (fun k => (k : ℤ)) lo hi)
      (gbRows m (fun k => -((k : ℤ) + 1)) lo' hi') := by
  refine Finset.disjoint_left.mpr ?_
  intro c hc hd
  rcases (gb_mem_rows _ _ _ _ _).mp hc with
    ⟨i, hi'', hci, hlo, hhi⟩
  rcases (gb_mem_rows _ _ _ _ _).mp hd with
    ⟨j, hj'', hcj, hlo', hhi'⟩
  omega

private lemma gb_sum_linear (n : ℕ) (a : ℝ) :
    (∑ k ∈ Finset.range n, (a - (k : ℝ))) =
      (n : ℝ) * a - (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- The remaining counting problem involves only explicit finite polygons
in `ℤ × ℤ`, not graph reachability. -/
private lemma gb_hex_card (r : ℕ) :
    ((gbHex (r : ℤ) (r : ℤ)).card : ℝ) =
        3 * (r : ℝ) ^ 2 + 3 * (r : ℝ) + 1 ∧
      ((gbHex (r : ℤ) ((r : ℤ) - 1)).card : ℝ) =
        3 * (r : ℝ) ^ 2 := by
  have hpos : Function.Injective (fun k : ℕ => (k : ℤ)) := by
    intro a b h
    change (a : ℤ) = (b : ℤ) at h
    exact_mod_cast h
  have hneg : Function.Injective (fun k : ℕ => -((k : ℤ) + 1)) := by
    intro a b h
    change -((a : ℤ) + 1) = -((b : ℤ) + 1) at h
    omega
  constructor
  · let P := gbRows (r + 1) (fun k => (k : ℤ))
      (fun _ => -(r : ℤ)) (fun k => (r : ℤ) - (k : ℤ))
    let M := gbRows r (fun k => -((k : ℤ) + 1))
      (fun k => -(r : ℤ) + ((k : ℤ) + 1)) (fun _ => (r : ℤ))
    have hhex : gbHex (r : ℤ) (r : ℤ) = P ∪ M := by
      ext c
      rcases c with ⟨i, j⟩
      rw [gb_mem_hex, Finset.mem_union, gb_mem_rows, gb_mem_rows]
      simp only [Prod.fst, Prod.snd]
      constructor
      · rintro ⟨⟨⟨hiL, hiU⟩, ⟨hjL, hjU⟩⟩, hsumL, hsumU⟩
        by_cases hi : 0 ≤ i
        · left
          refine ⟨i.toNat, ?_, ?_, ?_, ?_⟩ <;> omega
        · right
          refine ⟨(-i - 1).toNat, ?_, ?_, ?_, ?_⟩ <;> omega
      · rintro (⟨k, hk, hik, hlo, hhi⟩ | ⟨k, hk, hik, hlo, hhi⟩) <;>
          omega
    have hdisj : Disjoint P M := by
      exact gb_rows_disjoint (r + 1) r _ _ _ _
    have hP : (P.card : ℝ) =
        ∑ k ∈ Finset.range (r + 1),
          (2 * (r : ℝ) + 1 - (k : ℝ)) := by
      dsimp only [P]
      rw [gb_rows_card (r + 1) (fun k => (k : ℤ))
        (fun _ => -(r : ℤ)) (fun k => (r : ℤ) - (k : ℤ))
        hpos (by
          intro k hk
          change -(r : ℤ) ≤ (r : ℤ) - (k : ℤ) + 1
          omega)]
      apply Finset.sum_congr rfl
      intro k hk
      push_cast
      ring
    have hM : (M.card : ℝ) =
        ∑ k ∈ Finset.range r, (2 * (r : ℝ) - (k : ℝ)) := by
      dsimp only [M]
      rw [gb_rows_card r (fun k => -((k : ℤ) + 1))
        (fun k => -(r : ℤ) + ((k : ℤ) + 1)) (fun _ => (r : ℤ))
        hneg (by
          intro k hk
          change -(r : ℤ) + ((k : ℤ) + 1) ≤ (r : ℤ) + 1
          omega)]
      apply Finset.sum_congr rfl
      intro k hk
      push_cast
      ring
    rw [hhex, Finset.card_union_of_disjoint hdisj, Nat.cast_add, hP, hM]
    simp only [gb_sum_linear, Nat.cast_add, Nat.cast_one]
    ring
  · let P := gbRows r (fun k => (k : ℤ))
      (fun _ => -(r : ℤ)) (fun k => (r : ℤ) - 1 - (k : ℤ))
    let M := gbRows r (fun k => -((k : ℤ) + 1))
      (fun k => -(r : ℤ) + ((k : ℤ) + 1)) (fun _ => (r : ℤ) - 1)
    have hhex : gbHex (r : ℤ) ((r : ℤ) - 1) = P ∪ M := by
      ext c
      rcases c with ⟨i, j⟩
      rw [gb_mem_hex, Finset.mem_union, gb_mem_rows, gb_mem_rows]
      simp only [Prod.fst, Prod.snd]
      constructor
      · rintro ⟨⟨⟨hiL, hiU⟩, ⟨hjL, hjU⟩⟩, hsumL, hsumU⟩
        by_cases hi : 0 ≤ i
        · left
          refine ⟨i.toNat, ?_, ?_, ?_, ?_⟩ <;> omega
        · right
          refine ⟨(-i - 1).toNat, ?_, ?_, ?_, ?_⟩ <;> omega
      · rintro (⟨k, hk, hik, hlo, hhi⟩ | ⟨k, hk, hik, hlo, hhi⟩) <;>
          omega
    have hdisj : Disjoint P M := by
      exact gb_rows_disjoint r r _ _ _ _
    have hP : (P.card : ℝ) =
        ∑ k ∈ Finset.range r, (2 * (r : ℝ) - (k : ℝ)) := by
      dsimp only [P]
      rw [gb_rows_card r (fun k => (k : ℤ))
        (fun _ => -(r : ℤ)) (fun k => (r : ℤ) - 1 - (k : ℤ))
        hpos (by
          intro k hk
          change -(r : ℤ) ≤ (r : ℤ) - 1 - (k : ℤ) + 1
          omega)]
      apply Finset.sum_congr rfl
      intro k hk
      push_cast
      ring
    have hM : (M.card : ℝ) =
        ∑ k ∈ Finset.range r, ((2 * (r : ℝ) - 1) - (k : ℝ)) := by
      dsimp only [M]
      rw [gb_rows_card r (fun k => -((k : ℤ) + 1))
        (fun k => -(r : ℤ) + ((k : ℤ) + 1)) (fun _ => (r : ℤ) - 1)
        hneg (by
          intro k hk
          change -(r : ℤ) + ((k : ℤ) + 1) ≤ (r : ℤ) - 1 + 1
          omega)]
      apply Finset.sum_congr rfl
      intro k hk
      push_cast
      ring
    rw [hhex, Finset.card_union_of_disjoint hdisj, Nat.cast_add, hP, hM]
    simp only [gb_sum_linear]
    ring

/-- The remaining geometric counting input: the sphere of positive radius `R`
has `3 * R` sites. -/
private lemma gb_card_formula (R : ℕ) :
    2 * ((graphBall R).card : ℝ) =
      3 * (R : ℝ) * ((R : ℝ) + 1) + 2 := by
  have hcard :
      ((graphBall R).card : ℝ) =
        3 * ((R / 2 : ℕ) : ℝ) ^ 2 +
          3 * ((R / 2 : ℕ) : ℝ) + 1 +
          3 * (((R + 1) / 2 : ℕ) : ℝ) ^ 2 := by
    rw [gb_eq_layers, gb_card_layers, Nat.cast_add,
      (gb_hex_card (R / 2)).1, (gb_hex_card ((R + 1) / 2)).2]
  have hp :
      (R = 2 * (R / 2) ∧ (R + 1) / 2 = R / 2) ∨
      (R = 2 * (R / 2) + 1 ∧ (R + 1) / 2 = R / 2 + 1) := by
    omega
  rcases hp with ⟨hR, hb⟩ | ⟨hR, hb⟩
  · rw [hb] at hcard
    have hr : (R : ℝ) = 2 * ((R / 2 : ℕ) : ℝ) := by
      exact_mod_cast hR
    rw [hcard, hr]
    ring
  · rw [hb, Nat.cast_add, Nat.cast_one] at hcard
    have hr : (R : ℝ) = 2 * ((R / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hR
    rw [hcard, hr]
    ring

private lemma gb_card_ratio (k : ℕ) :
    Tendsto (fun R : ℕ =>
      ((graphBall (R + k)).card : ℝ) / (graphBall R).card)
      atTop (𝓝 1) := by
  have hi : Tendsto (fun R : ℕ => (R : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ha :
      Tendsto (fun R : ℕ => 1 + (k : ℝ) * (R : ℝ)⁻¹)
        atTop (𝓝 1) := by
    simpa using (hi.const_mul (k : ℝ)).const_add (1 : ℝ)
  have hb :
      Tendsto (fun R : ℕ => 1 + ((k : ℝ) + 1) * (R : ℝ)⁻¹)
        atTop (𝓝 1) := by
    simpa using (hi.const_mul ((k : ℝ) + 1)).const_add (1 : ℝ)
  have hnum :
      Tendsto (fun R : ℕ =>
        3 * ((1 + (k : ℝ) * (R : ℝ)⁻¹) *
          (1 + ((k : ℝ) + 1) * (R : ℝ)⁻¹)) +
          2 * ((R : ℝ)⁻¹) ^ 2)
        atTop (𝓝 3) := by
    simpa using
      ((ha.mul hb).const_mul (3 : ℝ)).add
        ((hi.pow 2).const_mul (2 : ℝ))
  have hden :
      Tendsto (fun R : ℕ =>
        3 + 3 * (R : ℝ)⁻¹ + 2 * ((R : ℝ)⁻¹) ^ 2)
        atTop (𝓝 3) := by
    simpa using
      ((hi.const_mul (3 : ℝ)).const_add (3 : ℝ)).add
        ((hi.pow 2).const_mul (2 : ℝ))
  have hlim :
      Tendsto (fun R : ℕ =>
        (3 * ((1 + (k : ℝ) * (R : ℝ)⁻¹) *
          (1 + ((k : ℝ) + 1) * (R : ℝ)⁻¹)) +
          2 * ((R : ℝ)⁻¹) ^ 2) /
        (3 + 3 * (R : ℝ)⁻¹ + 2 * ((R : ℝ)⁻¹) ^ 2))
        atTop (𝓝 1) := by
    convert hnum.div hden (by norm_num : (3 : ℝ) ≠ 0) using 1 <;>
      first
      | (funext R; simp only [Pi.div_apply])
      | norm_num
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR0 : (R : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : R ≠ 0)
  have hDpos :
      0 < 3 + 3 * (R : ℝ)⁻¹ + 2 * ((R : ℝ)⁻¹) ^ 2 := by
    positivity
  have hcr :
      ((graphBall R).card : ℝ) =
        (3 * (R : ℝ) * ((R : ℝ) + 1) + 2) / 2 := by
    linarith [gb_card_formula R]
  have hcn :
      ((graphBall (R + k)).card : ℝ) =
        (3 * ((R : ℝ) + (k : ℝ)) *
          ((R : ℝ) + (k : ℝ) + 1) + 2) / 2 := by
    have h := gb_card_formula (R + k)
    simp only [Nat.cast_add] at h
    linarith
  apply (div_eq_div_iff (ne_of_gt hDpos)
    (ne_of_gt (gb_card_pos_real R))).2
  rw [hcr, hcn]
  field_simp [hR0] <;> ring

/-- The graph balls around `A(0,0)` are Følner sets: they consist of two sets of cells, one for each
sublattice, which are nearly invariant under translations and nearly of equal size. -/
theorem graphBall_folner (s : Bool) (d : Cell) :
    Tendsto (fun R => ((((graphBall R).filter fun u => u.2 = s ∧ (u.1 + d, u.2) ∉ graphBall R).card
      : ℝ) / (graphBall R).card)) atTop (𝓝 0) ∧
    Tendsto (fun R => (((graphBall R).filter fun u => u.2 = s).card : ℝ) / (graphBall R).card)
      atTop (𝓝 (1 / 2)) := by
  classical
  obtain ⟨k, hk⟩ := gb_reachable_cell d
  constructor
  · have hzero :
        Tendsto (fun R : ℕ =>
          ((graphBall (R + k)).card : ℝ) / (graphBall R).card - 1)
          atTop (𝓝 0) := by
      simpa using (gb_card_ratio k).sub_const (1 : ℝ)
    refine squeeze_zero (fun R => ?_) (fun R => ?_) hzero
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hcard :
          (((graphBall R).filter fun u =>
            u.2 = s ∧ (u.1 + d, u.2) ∉ graphBall R).card : ℝ) +
              ((graphBall R).card : ℝ) ≤
            ((graphBall (R + k)).card : ℝ) := by
        exact_mod_cast gb_boundary_card_le d hk s R
      have hdiv := div_le_div_of_nonneg_right hcard
        (le_of_lt (gb_card_pos_real R))
      rw [add_div, div_self (ne_of_gt (gb_card_pos_real R))] at hdiv
      linarith
  · have hu :
        Tendsto (fun R : ℕ =>
          (((graphBall (R + 1)).card : ℝ) / (graphBall R).card) / 2)
          atTop (𝓝 (1 / 2)) := by
      simpa using (gb_card_ratio 1).div_const (2 : ℝ)
    have hone :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have hl :
        Tendsto (fun R : ℕ =>
          1 - (((graphBall (R + 1)).card : ℝ) / (graphBall R).card) / 2)
          atTop (𝓝 (1 / 2)) := by
      convert hone.sub hu using 1 <;> norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
    · intro R
      have hother :
          2 * (((graphBall R).filter fun u => u.2 = !s).card : ℝ) ≤
            ((graphBall (R + 1)).card : ℝ) := by
        exact_mod_cast gb_double_count R (!s)
      have hpart :
          (((graphBall R).filter fun u => u.2 = s).card : ℝ) +
            (((graphBall R).filter fun u => u.2 = !s).card : ℝ) =
              ((graphBall R).card : ℝ) := by
        exact_mod_cast gb_bool_partition (graphBall R) s
      have hpart' := congrArg
        (fun x : ℝ => x / ((graphBall R).card : ℝ)) hpart
      rw [add_div, div_self (ne_of_gt (gb_card_pos_real R))] at hpart'
      have hdiv := div_le_div_of_nonneg_right hother
        (le_of_lt (gb_card_pos_real R))
      rw [mul_div_assoc] at hdiv
      linarith
    · intro R
      have hcount :
          2 * (((graphBall R).filter fun u => u.2 = s).card : ℝ) ≤
            ((graphBall (R + 1)).card : ℝ) := by
        exact_mod_cast gb_double_count R s
      have hdiv := div_le_div_of_nonneg_right hcount
        (le_of_lt (gb_card_pos_real R))
      rw [mul_div_assoc] at hdiv
      linarith

end HoneycombXXZ
