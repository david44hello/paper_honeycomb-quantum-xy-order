-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Proofs for Theorem 2.2 (Cyclic Strip Inequality and Bulk Gaussian Domination)
-/

namespace HoneycombXY

open scoped BigOperators

section CyclicStrip

private def shiftEquiv {M : ℕ} (hM : 0 < M) (k : Fin (2 * M)) :
    Fin (2 * M) ≃ Fin (2 * M) where
  toFun i := ⟨(i.val + k.val) % (2 * M), Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + (2 * M - k.val)) % (2 * M), Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    ext
    dsimp only
    have hi : i.val < 2 * M := i.isLt
    have hk : k.val < 2 * M := k.isLt
    have : (i.val + k.val) % (2 * M) + (2 * M - k.val) ≡ i.val [MOD 2 * M] := by
      calc (i.val + k.val) % (2 * M) + (2 * M - k.val)
          ≡ (i.val + k.val) + (2 * M - k.val) [MOD 2 * M] :=
            Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        _ = i.val + 2 * M := by omega
        _ ≡ i.val [MOD 2 * M] := by simp [Nat.ModEq]
    simp [Nat.mod_eq_of_lt hi]
  right_inv i := by
    ext
    dsimp only
    have hi : i.val < 2 * M := i.isLt
    have hk : k.val < 2 * M := k.isLt
    have : (i.val + (2 * M - k.val)) % (2 * M) + k.val ≡ i.val [MOD 2 * M] := by
      calc (i.val + (2 * M - k.val)) % (2 * M) + k.val
          ≡ (i.val + (2 * M - k.val)) + k.val [MOD 2 * M] :=
            Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        _ = i.val + 2 * M := by omega
        _ ≡ i.val [MOD 2 * M] := by simp [Nat.ModEq]
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hi] using this

private lemma sum_cyclicShift {Alph : Type*} {M : ℕ} (hM : 0 < M)
    (k : Fin (2 * M)) (f : Alph → ℝ) (w : Fin (2 * M) → Alph) :
    ∑ j : Fin (2 * M), f (cyclicShift hM k w j) = ∑ j : Fin (2 * M), f (w j) := by
  exact Equiv.sum_comp (shiftEquiv hM k) (fun j => f (w j))

private lemma sum_cyclicUnshift {Alph : Type*} {M : ℕ} (hM : 0 < M)
    (k : Fin (2 * M)) (f : Alph → ℝ) (w : Fin (2 * M) → Alph) :
    ∑ j : Fin (2 * M), f (cyclicUnshift hM k w j) = ∑ j : Fin (2 * M), f (w j) := by
  exact Equiv.sum_comp (shiftEquiv hM k).symm (fun j => f (w j))

private lemma sum_left_add_right_reflect {Alph : Type*} {M : ℕ}
    (f : Alph → ℝ) (w : Fin (2 * M) → Alph) :
    (∑ j : Fin (2 * M), f (leftReflect w j))
      + (∑ j : Fin (2 * M), f (rightReflect w j))
    = 2 * ∑ j : Fin (2 * M), f (w j) := by
  have hpair : ∀ j : Fin (2 * M),
      f (leftReflect w j) + f (rightReflect w j)
        = f (w j) + f (w ⟨2 * M - 1 - j.val, by omega⟩) := by
    intro j
    unfold leftReflect rightReflect
    by_cases hj : j.val < M
    · simp [hj]
    · simp [hj, add_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [hpair]
  rw [Finset.sum_add_distrib]
  let revEquiv : Fin (2 * M) ≃ Fin (2 * M) :=
    { toFun := fun j => ⟨2 * M - 1 - j.val, by omega⟩
      invFun := fun j => ⟨2 * M - 1 - j.val, by omega⟩
      left_inv := fun j => by ext; dsimp only; omega
      right_inv := fun j => by ext; dsimp only; omega }
  have hrev : ∑ j : Fin (2 * M), f (w (revEquiv j)) = ∑ j : Fin (2 * M), f (w j) :=
    Equiv.sum_comp revEquiv (fun j => f (w j))
  change (∑ j : Fin (2 * M), f (w j)) + (∑ j : Fin (2 * M), f (w (revEquiv j))) = _
  rw [hrev]
  ring

private lemma cyclicDisagree_shift {Alph : Type*} [DecidableEq Alph] {M : ℕ} (hM : 0 < M)
    (k : Fin (2 * M)) (w : Fin (2 * M) → Alph) :
    cyclicDisagree hM (cyclicShift hM k w) = cyclicDisagree hM w := by
  unfold cyclicDisagree cyclicShift
  refine Finset.card_bij (fun j _ => shiftEquiv hM k j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    convert hj using 2
    · rfl
    · ext
      dsimp only [shiftEquiv]
      have h2M : 0 < 2 * M := by omega
      have hmod : ((j.val + k.val) % (2 * M) + 1) % (2 * M)
          = ((j.val + 1) % (2 * M) + k.val) % (2 * M) := by
        have h1 : (j.val + k.val) % (2 * M) + 1 ≡ j.val + k.val + 1 [MOD 2 * M] :=
          Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
        have h2 : (j.val + 1) % (2 * M) + k.val ≡ j.val + 1 + k.val [MOD 2 * M] :=
          Nat.ModEq.add_right k.val (Nat.mod_modEq _ _)
        have h3 : j.val + k.val + 1 = j.val + 1 + k.val := by omega
        exact (h1.trans (by rw [h3]; exact h2.symm))
      exact hmod
  · intro a _ b _ hab
    exact (shiftEquiv hM k).injective hab
  · intro j hj
    refine ⟨(shiftEquiv hM k).symm j, ?_, (shiftEquiv hM k).apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have happly := (shiftEquiv hM k).apply_symm_apply j
    have heq1 : ((shiftEquiv hM k).symm j).val + k.val ≡ j.val [MOD 2 * M] := by
      have := congrArg Fin.val happly
      simpa [shiftEquiv, Nat.ModEq, Nat.mod_eq_of_lt j.isLt] using this
    have h1 : (((shiftEquiv hM k).symm j).val + k.val) % (2 * M) = j.val := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt j.isLt] using heq1
    have h2 : ((((shiftEquiv hM k).symm j).val + 1) % (2 * M) + k.val) % (2 * M)
        = (j.val + 1) % (2 * M) := by
      have ha : (((shiftEquiv hM k).symm j).val + 1) % (2 * M) + k.val
          ≡ ((shiftEquiv hM k).symm j).val + k.val + 1 [MOD 2 * M] := by
        have := Nat.ModEq.add_right k.val (Nat.mod_modEq (((shiftEquiv hM k).symm j).val + 1) (2 * M))
        simpa [add_assoc, add_comm, add_left_comm] using this
      exact ha.trans (Nat.ModEq.add_right 1 heq1)
    convert hj using 2 <;> ext <;> [exact h1; exact h2]

private lemma cyclicDisagree_unshift {Alph : Type*} [DecidableEq Alph] {M : ℕ} (hM : 0 < M)
    (k : Fin (2 * M)) (w : Fin (2 * M) → Alph) :
    cyclicDisagree hM (cyclicUnshift hM k w) = cyclicDisagree hM w := by
  have hk' : (2 * M - k.val) % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
  let k' : Fin (2 * M) := ⟨(2 * M - k.val) % (2 * M), hk'⟩
  have hEq : cyclicUnshift hM k w = cyclicShift hM k' w := by
    funext i
    unfold cyclicUnshift cyclicShift
    congr 1
    ext
    dsimp only [k']
    exact (Nat.ModEq.add_left i.val (Nat.mod_modEq (2 * M - k.val) (2 * M))).symm
  rw [hEq, cyclicDisagree_shift]

private lemma cyclicDisagree_left_add_right {Alph : Type*} [DecidableEq Alph]
    {M : ℕ} (hM : 0 < M) (w : Fin (2 * M) → Alph)
    (hcut : w ⟨2 * M - 1, by omega⟩ ≠ w ⟨0, by omega⟩) :
    cyclicDisagree hM (leftReflect w) + cyclicDisagree hM (rightReflect w)
      < 2 * cyclicDisagree hM w := by
  -- Express cyclicDisagree as a sum of 0/1 indicators over Fin (2 * M)
  let ind (u : Fin (2 * M) → Alph) (j : Fin (2 * M)) : ℕ :=
    if u j ≠ u ⟨(j.val + 1) % (2 * M), Nat.mod_lt _ (by omega)⟩ then 1 else 0
  have hcard : ∀ u, cyclicDisagree hM u = ∑ j : Fin (2 * M), ind u j := by
    intro u
    unfold cyclicDisagree ind
    simp [Finset.sum_ite]
  rw [hcard, hcard, hcard]
  -- Define interior index sums nL and nR
  let SL : Finset (Fin (2 * M)) := Finset.univ.filter fun j => j.val + 1 < M
  let SR : Finset (Fin (2 * M)) := Finset.univ.filter fun j => M ≤ j.val ∧ j.val + 1 < 2 * M
  let jMid : Fin (2 * M) := ⟨M - 1, by omega⟩
  let jEnd : Fin (2 * M) := ⟨2 * M - 1, by omega⟩
  have hpart : ∀ g : Fin (2 * M) → ℕ,
      ∑ j : Fin (2 * M), g j
        = (∑ j ∈ SL, g j) + (∑ j ∈ SR, g j) + g jMid + g jEnd := by
    intro g
    have hdisj1 : Disjoint SL SR := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    have hmem_mid_L : jMid ∉ SL := by simp [SL, jMid]; omega
    have hmem_mid_R : jMid ∉ SR := by simp [SR, jMid]; omega
    have hmem_end_L : jEnd ∉ SL := by simp [SL, jEnd]; omega
    have hmem_end_R : jEnd ∉ SR := by simp [SR, jEnd]; omega
    have hmid_ne_end : jMid ≠ jEnd := by intro h; have := congrArg Fin.val h; dsimp [jMid, jEnd] at this; omega
    have huniv : Finset.univ = insert jEnd (insert jMid (SL ∪ SR)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
        Finset.mem_filter, true_and, SL, SR, jMid, jEnd, Fin.ext_iff, true_iff]
      by_cases h1 : j.val = 2 * M - 1
      · exact Or.inl h1
      · by_cases h2 : j.val = M - 1
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : j.val + 1 < M
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_union hdisj1]
    · omega
    · simp [hmem_mid_L, hmem_mid_R]
    · simp [hmid_ne_end.symm, hmem_end_L, hmem_end_R]
  -- Evaluate leftReflect on all 4 pieces
  have hL_mid : ind (leftReflect w) jMid = 0 := by
    dsimp [ind, leftReflect, jMid]
    have h1 : M - 1 < M := by omega
    have h2 : ¬ ((M - 1 + 1) % (2 * M) < M) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h3 : 2 * M - 1 - (M - 1 + 1) % (2 * M) = M - 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [h1, h2, h3]
  have hL_end : ind (leftReflect w) jEnd = 0 := by
    dsimp [ind, leftReflect, jEnd]
    have h1 : ¬ (2 * M - 1 < M) := by omega
    have h2 : (2 * M - 1 + 1) % (2 * M) = 0 := by
      have : 2 * M - 1 + 1 = 2 * M := by omega
      rw [this, Nat.mod_self]
    have h3 : 2 * M - 1 - (2 * M - 1) = 0 := by omega
    simp [h1, h2, hM]
  have hR_mid : ind (rightReflect w) jMid = 0 := by
    dsimp [ind, rightReflect, jMid]
    have h1 : M - 1 < M := by omega
    have h2 : ¬ ((M - 1 + 1) % (2 * M) < M) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h3 : 2 * M - 1 - (M - 1) = (M - 1 + 1) % (2 * M) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [h1, h2, h3]
  have hR_end : ind (rightReflect w) jEnd = 0 := by
    dsimp [ind, rightReflect, jEnd]
    have h1 : ¬ (2 * M - 1 < M) := by omega
    have h2 : (2 * M - 1 + 1) % (2 * M) = 0 := by
      have : 2 * M - 1 + 1 = 2 * M := by omega
      rw [this, Nat.mod_self]
    have h3 : 2 * M - 1 - 0 = 2 * M - 1 := by omega
    simp [h1, h2, h3, hM]
  have hL_SL : ∑ j ∈ SL, ind (leftReflect w) j = ∑ j ∈ SL, ind w j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SL] at hj
    have h1 : j.val < M := by omega
    have h2 : (j.val + 1) % (2 * M) < M := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [ind, leftReflect, h1, h2]
  have hR_SR : ∑ j ∈ SR, ind (rightReflect w) j = ∑ j ∈ SR, ind w j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SR] at hj
    have h1 : ¬ (j.val < M) := by omega
    have h2 : ¬ ((j.val + 1) % (2 * M) < M) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [ind, rightReflect, h1, h2]
  -- Mirror bijections between SL and SR
  have hL_SR : ∑ j ∈ SR, ind (leftReflect w) j = ∑ j ∈ SL, ind w j := by
    refine Finset.sum_bij (fun j hj => ⟨2 * M - 2 - j.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SR] at hj; omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SR, SL] at hj ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SR] at ha hb
      ext; have := congrArg Fin.val hab; dsimp at this; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SL] at hi
      refine ⟨⟨2 * M - 2 - i.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, SR]; omega
      · ext; dsimp; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SR] at hj
      dsimp only [ind, leftReflect]
      have h1 : ¬ (j.val < M) := by omega
      have h2' : ¬ (j.val + 1 < M) := by omega
      have h3 : (j.val + 1) % (2 * M) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h4 : (2 * M - 2 - j.val + 1) % (2 * M) = 2 * M - 1 - j.val := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h5 : 2 * M - 1 - (j.val + 1) = 2 * M - 2 - j.val := by omega
      simp only [h1, h3, h2', dite_false, h4, h5]
      by_cases hne : w ⟨2 * M - 1 - j.val, by omega⟩ = w ⟨2 * M - 2 - j.val, by omega⟩
      · simp [hne]
      · have hne' : w ⟨2 * M - 2 - j.val, by omega⟩ ≠ w ⟨2 * M - 1 - j.val, by omega⟩ :=
          fun h => hne h.symm
        simp [hne, hne']
  have hR_SL : ∑ j ∈ SL, ind (rightReflect w) j = ∑ j ∈ SR, ind w j := by
    refine Finset.sum_bij (fun j hj => ⟨2 * M - 2 - j.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SL] at hj; omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SR, SL] at hj ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SL] at ha hb
      ext; have := congrArg Fin.val hab; dsimp at this; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SR] at hi
      refine ⟨⟨2 * M - 2 - i.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, SL]; omega
      · ext; dsimp; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SL] at hj
      dsimp only [ind, rightReflect]
      have h1 : j.val < M := by omega
      have h2' : j.val + 1 < M := by omega
      have h3 : (j.val + 1) % (2 * M) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h4 : (2 * M - 2 - j.val + 1) % (2 * M) = 2 * M - 1 - j.val := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h5 : 2 * M - 1 - (j.val + 1) = 2 * M - 2 - j.val := by omega
      simp only [h1, h3, h2', dite_true, h4, h5]
      by_cases hne : w ⟨2 * M - 1 - j.val, by omega⟩ = w ⟨2 * M - 2 - j.val, by omega⟩
      · simp [hne]
      · have hne' : w ⟨2 * M - 2 - j.val, by omega⟩ ≠ w ⟨2 * M - 1 - j.val, by omega⟩ :=
          fun h => hne h.symm
        simp [hne, hne']
  have hW_end : ind w jEnd = 1 := by
    dsimp [ind, jEnd]
    have h2 : (2 * M - 1 + 1) % (2 * M) = 0 := by
      have : 2 * M - 1 + 1 = 2 * M := by omega
      rw [this, Nat.mod_self]
    simp [h2, hcut]
  rw [hpart (ind (leftReflect w)), hpart (ind (rightReflect w)), hpart (ind w)]
  rw [hL_SL, hL_SR, hL_mid, hL_end, hR_SL, hR_SR, hR_mid, hR_end, hW_end]
  omega

theorem thm_2_2_cyclic_strip_ineq_proof
    {Alph : Type*} [Fintype Alph] [DecidableEq Alph]
    {M : ℕ} (hM : 0 < M)
    (p : (Fin (2 * M) → Alph) → ℝ)
    (hRP : ∀ (w : Fin (2 * M) → Alph) (k : Fin (2 * M)),
      p w ≤ (p (leftReflectAt hM k w) + p (rightReflectAt hM k w)) / 2)
    (w : Fin (2 * M) → Alph) :
    p w ≤ (∑ j : Fin (2 * M), p (fun _ => w j)) / ((2 * M : ℕ) : ℝ) := by
  let Phi (u : Fin (2 * M) → Alph) : ℝ :=
    p u - (∑ j : Fin (2 * M), p (fun _ => u j)) / ((2 * M : ℕ) : ℝ)
  suffices hPhi : Phi w ≤ 0 by linarith
  have hPhi_RP : ∀ (u : Fin (2 * M) → Alph) (k : Fin (2 * M)),
      Phi u ≤ (Phi (leftReflectAt hM k u) + Phi (rightReflectAt hM k u)) / 2 := by
    intro u k
    dsimp only [Phi]
    have h1 := hRP u k
    have hsum :
        (∑ j : Fin (2 * M), p (fun _ => leftReflectAt hM k u j))
          + (∑ j : Fin (2 * M), p (fun _ => rightReflectAt hM k u j))
        = 2 * ∑ j : Fin (2 * M), p (fun _ => u j) := by
      unfold leftReflectAt rightReflectAt
      rw [sum_cyclicUnshift hM k (fun a => p (fun _ => a)),
        sum_cyclicUnshift hM k (fun a => p (fun _ => a)),
        sum_left_add_right_reflect (fun a => p (fun _ => a)),
        sum_cyclicShift hM k (fun a => p (fun _ => a))]
    have h2M_ne : ((2 * M : ℕ) : ℝ) ≠ 0 := by positivity
    linarith [show ((∑ j : Fin (2 * M), p (fun _ => leftReflectAt hM k u j)) / ((2 * M : ℕ) : ℝ)
      + (∑ j : Fin (2 * M), p (fun _ => rightReflectAt hM k u j)) / ((2 * M : ℕ) : ℝ)) / 2
      = (∑ j : Fin (2 * M), p (fun _ => u j)) / ((2 * M : ℕ) : ℝ) by
        field_simp; linarith]
  have huniv_ne : (Finset.univ : Finset (Fin (2 * M) → Alph)).Nonempty := ⟨w, Finset.mem_univ _⟩
  obtain ⟨wMax, _, hwMax⟩ := Finset.exists_max_image Finset.univ Phi huniv_ne
  let maxSet := Finset.univ.filter fun u : Fin (2 * M) → Alph => Phi u = Phi wMax
  have hmaxSet_ne : maxSet.Nonempty := ⟨wMax, by simp [maxSet]⟩
  obtain ⟨wStar, hwStar_mem, hwStar_min⟩ :=
    Finset.exists_min_image maxSet (cyclicDisagree hM) hmaxSet_ne
  have hwStar_eq : Phi wStar = Phi wMax := by simpa [maxSet] using hwStar_mem
  have hwStar_max : ∀ u, Phi u ≤ Phi wStar := fun u => by
    rw [hwStar_eq]; exact hwMax u (Finset.mem_univ u)
  have hdis0 : cyclicDisagree hM wStar = 0 := by
    by_contra hne
    have hpos : 0 < cyclicDisagree hM wStar := Nat.pos_of_ne_zero hne
    unfold cyclicDisagree at hpos
    rw [Finset.card_pos] at hpos
    obtain ⟨j0, hj0⟩ := hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0
    let k : Fin (2 * M) := ⟨(j0.val + 1) % (2 * M), Nat.mod_lt _ (by omega)⟩
    let wS := cyclicShift hM k wStar
    have hcut : wS ⟨2 * M - 1, by omega⟩ ≠ wS ⟨0, by omega⟩ := by
      dsimp only [wS, cyclicShift, k]
      have h1 : (2 * M - 1 + (j0.val + 1) % (2 * M)) % (2 * M) = j0.val := by
        have hmod : 2 * M - 1 + (j0.val + 1) % (2 * M) ≡ 2 * M - 1 + (j0.val + 1) [MOD 2 * M] :=
          Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
        have heq : 2 * M - 1 + (j0.val + 1) = j0.val + 2 * M := by omega
        have hmod2 : j0.val + 2 * M ≡ j0.val [MOD 2 * M] := by simp [Nat.ModEq]
        have hcomb : 2 * M - 1 + (j0.val + 1) % (2 * M) ≡ j0.val [MOD 2 * M] := by
          exact hmod.trans (by rw [heq]; exact hmod2)
        simpa [Nat.ModEq, Nat.mod_eq_of_lt j0.isLt] using hcomb
      have h2 : (0 + (j0.val + 1) % (2 * M)) % (2 * M) = (j0.val + 1) % (2 * M) := by
        simp
      convert hj0 using 2 <;> ext <;> [exact h1; exact h2]
    have hRP_star := hPhi_RP wStar k
    have hL_le := hwStar_max (leftReflectAt hM k wStar)
    have hR_le := hwStar_max (rightReflectAt hM k wStar)
    have hL_eq : Phi (leftReflectAt hM k wStar) = Phi wMax := by linarith
    have hR_eq : Phi (rightReflectAt hM k wStar) = Phi wMax := by linarith
    have hL_min := hwStar_min (leftReflectAt hM k wStar) (by simp [maxSet, hL_eq])
    have hR_min := hwStar_min (rightReflectAt hM k wStar) (by simp [maxSet, hR_eq])
    have hlt := cyclicDisagree_left_add_right hM wS hcut
    have hL_dis : cyclicDisagree hM (leftReflectAt hM k wStar) = cyclicDisagree hM (leftReflect wS) := by
      unfold leftReflectAt; exact cyclicDisagree_unshift hM k _
    have hR_dis : cyclicDisagree hM (rightReflectAt hM k wStar) = cyclicDisagree hM (rightReflect wS) := by
      unfold rightReflectAt; exact cyclicDisagree_unshift hM k _
    have hS_dis : cyclicDisagree hM wS = cyclicDisagree hM wStar := cyclicDisagree_shift hM k wStar
    omega
  -- cyclicDisagree = 0 implies wStar is constant
  have hconst : ∀ j : Fin (2 * M), wStar j = wStar ⟨0, by omega⟩ := by
    have hall : ∀ j : Fin (2 * M),
        wStar j = wStar ⟨(j.val + 1) % (2 * M), Nat.mod_lt _ (by omega)⟩ := by
      intro j
      by_contra hne
      have : j ∈ Finset.univ.filter (fun i : Fin (2 * M) =>
          wStar i ≠ wStar ⟨(i.val + 1) % (2 * M), Nat.mod_lt _ (by omega)⟩) := by
        simp [hne]
      have hpos : 0 < cyclicDisagree hM wStar := Finset.card_pos.mpr ⟨j, this⟩
      omega
    have hind : ∀ n : ℕ, (hn : n < 2 * M) → wStar ⟨n, hn⟩ = wStar ⟨0, by omega⟩ := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hstep := hall ⟨m, by omega⟩
        have hmod : (m + 1) % (2 * M) = m + 1 := Nat.mod_eq_of_lt hm
        have hstep' : wStar ⟨m, by omega⟩ = wStar ⟨m + 1, hm⟩ := by
          convert hstep using 2; ext; exact hmod.symm
        exact hstep'.symm.trans (ih (by omega))
    intro j
    exact hind j.val j.isLt
  have hPhi_zero : Phi wStar = 0 := by
    dsimp only [Phi]
    have hfun : ∀ j : Fin (2 * M), (fun _ : Fin (2 * M) => wStar j) = wStar := by
      intro j; funext i; rw [hconst i, hconst j]
    simp_rw [hfun]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2M_ne : ((2 * M : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  linarith [hwStar_max w]

end CyclicStrip

section BulkGDom

theorem thm_2_2_bulk_gdom_proof
    {Field : Type*} (S : BulkFieldSystem Field) (h : Field) :
    -S.p h ≥ -S.p S.zero := by
  let Dtot (f : Field) : ℝ := S.D 0 f + S.D 1 f + S.D 2 f
  have hDtot_nonneg : ∀ f, 0 ≤ Dtot f := fun f => by
    dsimp only [Dtot]
    linarith [S.hD_nonneg 0 f, S.hD_nonneg 1 f, S.hD_nonneg 2 f]
  have hpen_le : ∀ ε : ℝ, 0 < ε → S.p h - ε * Dtot h ≤ S.p S.zero := by
    intro ε hε
    let pen (f : Field) : ℝ := S.p f - ε * Dtot f
    let Rset : Set ℝ := Set.range pen
    have hR_ne : Rset.Nonempty := ⟨pen S.zero, S.zero, rfl⟩
    have hR_bdd : BddAbove Rset := by
      refine ⟨S.p S.zero + 3 * S.g / 4, ?_⟩
      rintro y ⟨f, rfl⟩
      have hcs := S.hCS f
      have hd : 0 ≤ Dtot f := hDtot_nonneg f
      have hsq : 0 ≤ (Real.sqrt (Dtot f) - Real.sqrt (3 / 2 : ℝ)) ^ 2 := sq_nonneg _
      have hsq_exp :
          Real.sqrt ((3 / 2 : ℝ) * Dtot f) ≤ (3 / 4 : ℝ) + Dtot f / 2 := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        have h1 : Real.sqrt (3 / 2 : ℝ) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
        have h2 : Real.sqrt (Dtot f) ^ 2 = Dtot f := Real.sq_sqrt hd
        nlinarith
      have hmul : S.g * Real.sqrt ((3 / 2 : ℝ) * Dtot f) - (S.g / 2) * Dtot f ≤ 3 * S.g / 4 := by
        nlinarith [S.hg_pos]
      have hεd : 0 ≤ ε * Dtot f := mul_nonneg hε.le hd
      dsimp only [pen]
      linarith
    let Mε : ℝ := sSup Rset
    have hle_M : ∀ f, pen f ≤ Mε := fun f => le_csSup hR_bdd ⟨f, rfl⟩
    have hstrip_pen : ∀ (α : Fin 3) (f : Field), pen f ≤ Mε - ε * S.D α f := by
      intro α f
      obtain ⟨n, hn_pos, refls, hp_le, hDa, hDsum⟩ := S.hStrip α f
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have havg_le : (∑ j : Fin n, pen (refls j)) / (n : ℝ) ≤ Mε := by
        rw [div_le_iff₀ hn_pos_r]
        calc ∑ j : Fin n, pen (refls j)
            ≤ ∑ _j : Fin n, Mε := Finset.sum_le_sum fun j _ => hle_M (refls j)
          _ = (n : ℝ) * Mε := by simp
          _ = Mε * (n : ℝ) := mul_comm _ _
      have havg_eq :
          (∑ j : Fin n, pen (refls j)) / (n : ℝ)
            = (∑ j : Fin n, S.p (refls j)) / (n : ℝ)
              - ε * ((∑ j : Fin n, Dtot (refls j)) / (n : ℝ)) := by
        dsimp only [pen]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      dsimp only [pen]
      rw [hDsum] at havg_eq
      linarith
    have hM_le : Mε ≤ S.p S.zero := by
      by_contra hgt
      push Not at hgt
      have hg_pos := S.hg_pos
      let δ : ℝ := Mε - S.p S.zero
      have hδ_pos : 0 < δ := by linarith
      let η : ℝ := min (δ / 2) (ε * δ ^ 2 / (20 * S.g ^ 2))
      have hη_pos : 0 < η := by
        apply lt_min
        · linarith
        · positivity
      have hlt : Mε - η < Mε := by linarith
      obtain ⟨y, ⟨f, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hR_ne hlt
      have hDα : ∀ α : Fin 3, ε * S.D α f < η := fun α => by
        linarith [hstrip_pen α f]
      have hDtot_lt : Dtot f < 3 * η / ε := by
        have hsum_lt : ε * Dtot f < 3 * η := by
          dsimp only [Dtot]
          linarith [hDα 0, hDα 1, hDα 2]
        rw [lt_div_iff₀ hε]
        linarith
      have hcs := S.hCS f
      have hd : 0 ≤ Dtot f := hDtot_nonneg f
      have hsqrt_lt : S.g * Real.sqrt ((3 / 2 : ℝ) * Dtot f) < δ / 2 := by
        have hbound : (3 / 2 : ℝ) * Dtot f < (δ / (2 * S.g)) ^ 2 := by
          have hη2 : η ≤ ε * δ ^ 2 / (20 * S.g ^ 2) := min_le_right _ _
          have h1 : (3 / 2 : ℝ) * Dtot f < 9 * η / (2 * ε) := by
            have := mul_lt_mul_of_pos_left hDtot_lt (by norm_num : (0 : ℝ) < 3 / 2)
            linarith [show (3 / 2 : ℝ) * (3 * η / ε) = 9 * η / (2 * ε) by ring]
          have h2 : 9 * η / (2 * ε) ≤ 9 * (ε * δ ^ 2 / (20 * S.g ^ 2)) / (2 * ε) := by
            apply div_le_div_of_nonneg_right
            · linarith
            · linarith
          have h3 : 9 * (ε * δ ^ 2 / (20 * S.g ^ 2)) / (2 * ε) = 9 * δ ^ 2 / (40 * S.g ^ 2) := by
            field_simp
            ring
          have h4 : 9 * δ ^ 2 / (40 * S.g ^ 2) < (δ / (2 * S.g)) ^ 2 := by
            have hpos_den : 0 < 40 * S.g ^ 2 := by positivity
            have : (δ / (2 * S.g)) ^ 2 = 10 * δ ^ 2 / (40 * S.g ^ 2) := by
              field_simp; ring
            rw [this]
            apply div_lt_div_of_pos_right _ hpos_den
            nlinarith [sq_pos_of_pos hδ_pos]
          linarith
        have hsqrt_le : Real.sqrt ((3 / 2 : ℝ) * Dtot f) < δ / (2 * S.g) := by
          rw [Real.sqrt_lt' (by positivity)]
          exact hbound
        have hg := S.hg_pos
        calc S.g * Real.sqrt ((3 / 2 : ℝ) * Dtot f)
            < S.g * (δ / (2 * S.g)) := mul_lt_mul_of_pos_left hsqrt_le hg
          _ = δ / 2 := by field_simp
      have hη1 : η ≤ δ / 2 := min_le_left _ _
      have hεd : 0 ≤ ε * Dtot f := mul_nonneg hε.le hd
      have hgd : 0 ≤ (S.g / 2) * Dtot f := mul_nonneg (by linarith [S.hg_pos]) hd
      dsimp only [pen] at hy
      linarith
    exact (hle_M h).trans hM_le
  -- Let ε ↓ 0
  suffices hp : S.p h ≤ S.p S.zero by linarith
  by_contra hgt
  push Not at hgt
  by_cases hD0 : Dtot h = 0
  · have := hpen_le 1 (by norm_num)
    rw [hD0] at this
    linarith
  · have hDpos : 0 < Dtot h := lt_of_le_of_ne (hDtot_nonneg h) (Ne.symm hD0)
    let ε : ℝ := (S.p h - S.p S.zero) / (2 * Dtot h)
    have hε : 0 < ε := by positivity
    have h1 := hpen_le ε hε
    have h2 : ε * Dtot h = (S.p h - S.p S.zero) / 2 := by
      dsimp only [ε]; field_simp
    rw [h2] at h1
    linarith

end BulkGDom

end HoneycombXY
