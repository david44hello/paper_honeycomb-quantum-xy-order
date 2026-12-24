-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.ClusterPositiveAux

/-!
# Symmetries of the matrices of the certificates

All local terms and commutators are symmetric, keep the number of occupied sites, and do not change
under the flip of all spins (`witnessAt_isBalanced`). The absolute row sums of a block of a local
term are at most `1`.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace HoneycombXXZ

/-! ## Local terms are balanced and have row sums at most one -/

theorem spinSign_perm {V : Type*} {S T : List V} (h : S.Perm T) (s : V → Bool) :
    spinSign S s = spinSign T s := (h.map _).prod_eq

theorem flipAt_congr {V : Type*} [DecidableEq V] {S T : List V} (h : ∀ v, v ∈ S ↔ v ∈ T)
    (s : V → Bool) : flipAt S s = flipAt T s := by
  funext v
  simp only [flipAt, h]

theorem flipAt_flipAt {V : Type*} [DecidableEq V] (S : List V) (s : V → Bool) :
    flipAt S (flipAt S s) = s := by
  funext v
  by_cases h : v ∈ S <;> simp [flipAt, h]

theorem eq_flipAt_comm {V : Type*} [DecidableEq V] {S : List V} {s t : V → Bool} :
    t = flipAt S s ↔ s = flipAt S t := by
  constructor <;> rintro rfl <;> rw [flipAt_flipAt]

theorem flipAll_flipAt {V : Type*} [DecidableEq V] (S : List V) (s : V → Bool) :
    flipAt S (flipAll s) = flipAll (flipAt S s) := by
  funext v
  by_cases h : v ∈ S <;> simp [flipAt, flipAll, h]

theorem flipAll_injective {V : Type*} : Function.Injective (flipAll : (V → Bool) → V → Bool) := by
  intro s t h
  funext v
  simpa [flipAll] using congrFun h v

theorem abs_spinSign {V : Type*} (S : List V) (s : V → Bool) : |spinSign S s| = 1 := by
  induction S with
  | nil => simp [spinSign]
  | cons v S ih =>
    have h : spinSign (v :: S) s = (if s v then -1 else 1) * spinSign S s := by simp [spinSign]
    rw [h, abs_mul, ih]
    split_ifs <;> simp

theorem spinSign_flipAll {V : Type*} {S : List V} (hS : Even S.length) (s : V → Bool) :
    spinSign S (flipAll s) = spinSign S s := by
  have key : ∀ S : List V, spinSign S (flipAll s) = (-1) ^ S.length * spinSign S s := by
    intro S
    induction S with
    | nil => simp [spinSign]
    | cons v S ih =>
      have h : ∀ t : V → Bool, spinSign (v :: S) t = (if t v then -1 else 1) * spinSign S t :=
        fun t => by simp [spinSign]
      rw [h, h, ih, List.length_cons, pow_succ]
      cases hv : s v <;> simp [flipAll, hv]
  rw [key, hS.neg_one_pow, one_mul]

theorem spinSign_flipAt {V : Type*} [DecidableEq V] {S T : List V} (h : ∀ v ∈ S, v ∉ T)
    (s : V → Bool) : spinSign S (flipAt T s) = spinSign S s := by
  unfold spinSign
  congr 1
  refine List.map_congr_left fun v hv => ?_
  simp [flipAt, h v hv]

theorem occupied_eq_sum {V : Type*} [Fintype V] (s : V → Bool) :
    occupied s = ∑ v, if s v then 1 else 0 := by
  rw [occupied, Finset.card_filter]

/-- The exchange of two opposite spins keeps the number of occupied sites. -/
theorem occupied_flipAt_two {V : Type*} [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b)
    {s : V → Bool} (h : s a ≠ s b) : occupied (flipAt [a, b] s) = occupied s := by
  rw [occupied_eq_sum, occupied_eq_sum, ← Equiv.sum_comp (Equiv.swap a b)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have : flipAt [a, b] s (Equiv.swap a b v) = s v := by
    by_cases hva : v = a
    · subst hva
      rw [Equiv.swap_apply_left]
      cases h1 : s v <;> cases h2 : s b <;> simp_all [flipAt]
    · by_cases hvb : v = b
      · subst hvb
        rw [Equiv.swap_apply_right]
        cases h1 : s v <;> cases h2 : s a <;> simp_all [flipAt]
      · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]
        simp [flipAt, hva, hvb]
  rw [this]

/-- The exchange of two occupied and two empty sites keeps the number of occupied sites. -/
theorem occupied_flipAt_four {V : Type*} [Fintype V] [DecidableEq V] {a b c d : V}
    (hnodup : [a, b, c, d].Nodup) {s : V → Bool} (h1 : s a = s b) (h2 : s c = s d)
    (h3 : s a ≠ s c) : occupied (flipAt [a, b, c, d] s) = occupied s := by
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    tauto
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  -- first exchange `a` with `c`, then `b` with `d`
  have hstep : flipAt [a, b, c, d] s = flipAt [b, d] (flipAt [a, c] s) := by
    funext v
    by_cases hva : v = a
    · subst hva; simp [flipAt, hab, had]
    by_cases hvb : v = b
    · subst hvb; simp [flipAt, hva, hbc]
    by_cases hvc : v = c
    · subst hvc; simp [flipAt, hvb, hcd]
    by_cases hvd : v = d
    · subst hvd; simp [flipAt, hva, hvc]
    simp [flipAt, hva, hvb, hvc, hvd]
  rw [hstep, occupied_flipAt_two hbd, occupied_flipAt_two hac h3]
  have hb : flipAt [a, c] s b = s b := by simp [flipAt, hab.symm, hbc]
  have hd : flipAt [a, c] s d = s d := by simp [flipAt, had.symm, hcd.symm]
  rw [hb, hd, ← h1, ← h2]
  exact h3

namespace LocalTerm

/-- The normal form has the same matrix. -/
theorem matrix_normalForm {V : Type*} [Fintype V] [LinearOrder V] (t : LocalTerm V) :
    t.normalForm.matrix = t.matrix := by
  cases t with
  | signs S =>
    ext s t
    simp only [normalForm, matrix, spinSign_perm (List.perm_insertionSort (· ≤ ·) S)]
  | swap a b S =>
    ext s t
    have h1 : flipAt [min a b, max a b] s = flipAt [a, b] s := by
      refine flipAt_congr (fun v => ?_) s
      rcases le_total a b with h | h <;> simp [h, or_comm]
    have h2 : (s (min a b) ≠ s (max a b)) ↔ s a ≠ s b := by
      rcases le_total a b with h | h <;> simp [h, eq_comm]
    simp only [normalForm, matrix, spinSign_perm (List.perm_insertionSort (· ≤ ·) S), h1, h2]
  | pair a b c d =>
    have hab : ∀ s : V → Bool, (s (min a b) = s (max a b)) ↔ s a = s b := by
      intro s; rcases le_total a b with h | h <;> simp [h, eq_comm]
    have hcd : ∀ s : V → Bool, (s (min c d) = s (max c d)) ↔ s c = s d := by
      intro s; rcases le_total c d with h | h <;> simp [h, eq_comm]
    have mab : ∀ v, (v = min a b ∨ v = max a b) ↔ (v = a ∨ v = b) := by
      intro v; rcases le_total a b with h | h <;> simp [h, or_comm]
    have mcd : ∀ v, (v = min c d ∨ v = max c d) ↔ (v = c ∨ v = d) := by
      intro v; rcases le_total c d with h | h <;> simp [h, or_comm]
    have vab : ∀ s : V → Bool, s a = s b → s (min a b) = s a := by
      intro s hs; rcases le_total a b with h | h <;> simp [h, hs]
    have vcd : ∀ s : V → Bool, s c = s d → s (min c d) = s c := by
      intro s hs; rcases le_total c d with h | h <;> simp [h, hs]
    ext s t
    simp only [normalForm]
    split_ifs with horder
    · have hf : flipAt [min a b, max a b, min c d, max c d] s = flipAt [a, b, c, d] s := by
        refine flipAt_congr (fun v => ?_) s
        have h1 := mab v
        have h2 := mcd v
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        tauto
      simp only [matrix, hf, hab, hcd]
      refine if_congr ?_ rfl rfl
      refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
      rw [vab s h1, vcd s h2]
    · have hf : flipAt [min c d, max c d, min a b, max a b] s = flipAt [a, b, c, d] s := by
        refine flipAt_congr (fun v => ?_) s
        have h1 := mab v
        have h2 := mcd v
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        tauto
      simp only [matrix, hf, hab, hcd]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        rw [vab s h2, vcd s h1] at h3
        exact ⟨h2, h1, h3.symm, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h2, h1, ?_, h4⟩
        rw [vab s h1, vcd s h2]
        exact h3.symm

/-- The conditions on the sites stay true under an injective map of sites. -/
theorem WellFormed.map {V W : Type*} {f : V → W} (hf : Function.Injective f) {t : LocalTerm V}
    (h : t.WellFormed) : (t.map f).WellFormed := by
  cases t with
  | signs S => simpa [LocalTerm.map, WellFormed] using h
  | swap a b S =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨fun h => h1 (hf h), by simpa [hf.eq_iff] using h2, by simpa [hf.eq_iff] using h3,
      by simpa using h4⟩
  | pair a b c d => exact List.Nodup.map hf h

theorem matrix_isBalanced {t : LocalTerm (Fin 12)} (h : t.WellFormed) : IsBalanced t.matrix := by
  cases t with
  | signs S =>
    refine ⟨fun s t => ?_, fun s t hne => ?_, fun s t => ?_⟩
    · simp only [matrix]
      by_cases hst : t = s
      · subst hst; rfl
      · rw [ite_eq_right hst, ite_eq_right (Ne.symm hst)]
    · simp only [matrix, ne_eq, ite_eq_right_iff, not_forall] at hne
      rw [hne.1]
    · simp only [matrix, flipAll_injective.eq_iff, spinSign_flipAll (S := S) h]
  | swap a b S =>
    obtain ⟨hab, haS, hbS, hS⟩ := h
    have hdisj : ∀ v ∈ S, v ∉ [a, b] := by
      intro v hv hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact haS hv
      · exact hbS hv
    refine ⟨fun s t => ?_, fun s t hne => ?_, fun s t => ?_⟩
    · simp only [matrix]
      by_cases hst : t = flipAt [a, b] s
      · have h1 : s = flipAt [a, b] t := eq_flipAt_comm.mp hst
        have h2 : (t a ≠ t b) ↔ s a ≠ s b := by
          rw [hst]; simp [flipAt]
        have h3 : spinSign S t = spinSign S s := by rw [hst, spinSign_flipAt hdisj]
        rw [h3]
        exact if_congr ⟨fun h => ⟨h2.mpr h.1, h1⟩, fun h => ⟨h2.mp h.1, hst⟩⟩ rfl rfl
      · have h1 : ¬ s = flipAt [a, b] t := fun h => hst (eq_flipAt_comm.mpr h)
        simp only [hst, h1, and_false, ite_false]
    · simp only [matrix, ne_eq, ite_eq_right_iff, not_forall] at hne
      obtain ⟨⟨h1, h2⟩, -⟩ := hne
      rw [h2, occupied_flipAt_two hab h1]
    · simp only [matrix, flipAll_flipAt, flipAll_injective.eq_iff, spinSign_flipAll hS]
      simp [flipAll]
  | pair a b c d =>
    refine ⟨fun s t => ?_, fun s t hne => ?_, fun s t => ?_⟩
    · simp only [matrix]
      by_cases hst : t = flipAt [a, b, c, d] s
      · have h1 : s = flipAt [a, b, c, d] t := eq_flipAt_comm.mp hst
        have h2 : (t a = t b ∧ t c = t d ∧ t a ≠ t c) ↔ (s a = s b ∧ s c = s d ∧ s a ≠ s c) := by
          rw [hst]; simp [flipAt]
        refine if_congr ?_ rfl rfl
        constructor
        · rintro ⟨h3, h4, h5, -⟩
          have := h2.mpr ⟨h3, h4, h5⟩
          exact ⟨this.1, this.2.1, this.2.2, h1⟩
        · rintro ⟨h3, h4, h5, -⟩
          have := h2.mp ⟨h3, h4, h5⟩
          exact ⟨this.1, this.2.1, this.2.2, hst⟩
      · have h1 : ¬ s = flipAt [a, b, c, d] t := fun h => hst (eq_flipAt_comm.mpr h)
        simp only [hst, h1, and_false, ite_false]
    · simp only [matrix, ne_eq, ite_eq_right_iff, not_forall] at hne
      obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hne
      rw [h4, occupied_flipAt_four h h1 h2 h3]
    · simp only [matrix, flipAll_flipAt, flipAll_injective.eq_iff]
      simp [flipAll]

/-- In every row there is at most one nonzero entry, and it is `1` or `-1`. -/
theorem exists_partner {V : Type*} [Fintype V] [DecidableEq V] (t : LocalTerm V) (s : V → Bool) :
    ∃ s₀, |t.matrix s s₀| ≤ 1 ∧ ∀ s', s' ≠ s₀ → t.matrix s s' = 0 := by
  cases t with
  | signs S =>
    refine ⟨s, by simp [matrix, abs_spinSign], fun s' h => by simp [matrix, h]⟩
  | swap a b S =>
    refine ⟨flipAt [a, b] s, ?_, fun s' h => by simp [matrix, h]⟩
    simp only [matrix]
    split_ifs
    · exact (abs_spinSign S s).le
    · simp
  | pair a b c d =>
    refine ⟨flipAt [a, b, c, d] s, ?_, fun s' h => by simp [matrix, h]⟩
    simp only [matrix]
    split_ifs <;> simp

end LocalTerm

/-- The absolute row sums of a block of a local term are at most `1`. -/
theorem rowSum_sectorBlock_le (t : LocalTerm (Fin 12)) (k : ℕ) (i : Fin (sectorDim k)) :
    ∑ j, |sectorBlock k t.matrix i j| ≤ 1 := by
  obtain ⟨s₀, h1, h2⟩ := t.exists_partner ((sectorStates k).get i)
  by_cases h : ∃ j, (sectorStates k).get j = s₀
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · show |t.matrix _ ((sectorStates k).get j)| ≤ 1
      rw [hj]
      exact h1
    · intro l _ hl
      show |t.matrix _ ((sectorStates k).get l)| = 0
      rw [h2 _ fun h => hl (sectorStates_get_injective k (h.trans hj.symm)), abs_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [Finset.sum_eq_zero]
    · norm_num
    · intro l _
      show |t.matrix _ ((sectorStates k).get l)| = 0
      rw [h2 _ fun h' => h ⟨l, h'⟩, abs_zero]

/-! ## Closure properties -/

namespace IsBalanced

variable {R : Type*} [Ring R]

theorem zero : IsBalanced (0 : Matrix ClusterConf ClusterConf R) :=
  ⟨fun _ _ => rfl, fun _ _ h => absurd rfl h, fun _ _ => rfl⟩

theorem one : IsBalanced (1 : Matrix ClusterConf ClusterConf R) := by
  refine ⟨fun s t => ?_, fun s t h => ?_, fun s t => ?_⟩
  · simp only [Matrix.one_apply, eq_comm]
  · by_contra hne
    exact h (Matrix.one_apply_ne fun hst => hne (by rw [hst]))
  · simp only [Matrix.one_apply, flipAll_injective.eq_iff]

theorem add {M N : Matrix ClusterConf ClusterConf R} (hM : IsBalanced M) (hN : IsBalanced N) :
    IsBalanced (M + N) := by
  refine ⟨fun s t => ?_, fun s t h => ?_, fun s t => ?_⟩
  · rw [Matrix.add_apply, Matrix.add_apply, hM.symm s t, hN.symm s t]
  · by_contra hne
    apply h
    rw [Matrix.add_apply, not_not.mp (mt (hM.conserve s t) hne),
      not_not.mp (mt (hN.conserve s t) hne), add_zero]
  · rw [Matrix.add_apply, Matrix.add_apply, hM.flip, hN.flip]

theorem smul {M : Matrix ClusterConf ClusterConf R} (hM : IsBalanced M) (c : R) :
    IsBalanced (c • M) := by
  refine ⟨fun s t => ?_, fun s t h => ?_, fun s t => ?_⟩
  · rw [Matrix.smul_apply, Matrix.smul_apply, hM.symm s t]
  · by_contra hne
    apply h
    rw [Matrix.smul_apply, not_not.mp (mt (hM.conserve s t) hne), smul_zero]
  · rw [Matrix.smul_apply, Matrix.smul_apply, hM.flip]

theorem list_sum (L : List (Matrix ClusterConf ClusterConf R)) (h : ∀ M ∈ L, IsBalanced M) :
    IsBalanced L.sum := by
  induction L with
  | nil => exact zero
  | cons M L ih =>
    rw [List.sum_cons]
    exact (h M List.mem_cons_self).add (ih fun N hN => h N (List.mem_cons_of_mem _ hN))

theorem sum {ι : Type*} (S : Finset ι) (f : ι → Matrix ClusterConf ClusterConf R)
    (h : ∀ i ∈ S, IsBalanced (f i)) : IsBalanced (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem map_intCast {M : Matrix ClusterConf ClusterConf ℤ} (hM : IsBalanced M) (K : Type*)
    [Ring K] : IsBalanced (M.map (Int.cast : ℤ → K)) := by
  refine ⟨fun s t => ?_, fun s t h => ?_, fun s t => ?_⟩
  · rw [map_apply, map_apply, hM.symm s t]
  · refine hM.conserve s t fun h0 => h ?_
    rw [map_apply, h0, Int.cast_zero]
  · rw [map_apply, map_apply, hM.flip]

end IsBalanced

/-! ## The commutators are balanced -/

theorem clusterPerm_injective (g : Fin 12) : Function.Injective (clusterPerm g) := by
  revert g; decide

/-- The six outer sites. -/
def leaves : List (Fin 12) := [0, 1, 3, 8, 10, 11]

theorem clusterPerm_leaves : ∀ g : Fin 12, ∀ v ∈ leaves, ∀ j, clusterPerm g v ≠ ring j := by
  decide

theorem sum_ring_add_leaves (F : Fin 12 → ℕ) :
    ∑ v, F v = ∑ j, F (ring j) + (leaves.map F).sum := by
  simp [Fin.sum_univ_succ, ring, leaves]
  ring

theorem generator_weights : ∀ p ∈ generatorList, ∀ f : Bool,
    (∑ j : Fin 6, if xor (p.1.testBit j) f then 1 else 0)
      = ∑ j : Fin 6, if xor (p.2.testBit j) f then 1 else 0 := by
  decide +kernel

/-- The two configurations of an orbit have the same number of occupied sites. -/
theorem InOrbit.occupied_eq {n : Fin 30} {s t : ClusterConf} (h : InOrbit (generator n) s t)
    (hleaf : ∀ i, (∀ j, i ≠ ring j) → s i = t i) : occupied s = occupied t := by
  obtain ⟨g, f, hgf⟩ := h
  let e : Equiv.Perm (Fin 12) :=
    Equiv.ofBijective (clusterPerm g) (Finite.injective_iff_bijective.mp (clusterPerm_injective g))
  have he : ∀ v, e v = clusterPerm g v := fun _ => rfl
  rw [occupied_eq_sum, occupied_eq_sum, ← Equiv.sum_comp e,
    ← Equiv.sum_comp e (fun v => if t v then 1 else 0),
    sum_ring_add_leaves, sum_ring_add_leaves]
  congr 1
  · simp only [he, (hgf _).1, (hgf _).2]
    exact generator_weights _ (List.get_mem _ _) f
  · congr 1
    refine List.map_congr_left fun v hv => ?_
    rw [he, hleaf _ (clusterPerm_leaves g v hv)]

theorem inOrbit_flipAll (p : ℕ × ℕ) (s t : ClusterConf) :
    InOrbit p (flipAll s) (flipAll t) ↔ InOrbit p s t := by
  constructor
  · rintro ⟨g, f, h⟩
    refine ⟨g, !f, fun j => ?_⟩
    have h1 := (h j).1
    have h2 := (h j).2
    simp only [flipAll] at h1 h2
    rw [← Bool.not_not (s _), h1, ← Bool.not_not (t _), h2]
    simp
  · rintro ⟨g, f, h⟩
    refine ⟨g, !f, fun j => ?_⟩
    simp only [flipAll, (h j).1, (h j).2]
    simp

theorem generatorMatrix_skew (n : Fin 30) (s t : ClusterConf) :
    generatorMatrix n t s = -generatorMatrix n s t := by
  have h : (∀ i, (∀ j, i ≠ ring j) → t i = s i) ↔ ∀ i, (∀ j, i ≠ ring j) → s i = t i := by
    simp only [eq_comm]
  simp only [generatorMatrix, h]
  split_ifs <;> simp

theorem generatorMatrix_conserve (n : Fin 30) (s t : ClusterConf) (h : generatorMatrix n s t ≠ 0) :
    occupied s = occupied t := by
  unfold generatorMatrix at h
  split_ifs at h with h1 h2 h3 h3
  · exact h2.occupied_eq h1
  · exact h2.occupied_eq h1
  · exact (h3.occupied_eq fun i hi => (h1 i hi).symm).symm
  · exact absurd rfl h
  · exact absurd rfl h

theorem generatorMatrix_flip (n : Fin 30) (s t : ClusterConf) :
    generatorMatrix n (flipAll s) (flipAll t) = generatorMatrix n s t := by
  simp only [generatorMatrix, inOrbit_flipAll]
  simp only [flipAll, Bool.not_inj_iff]

/-- The commutator of a balanced matrix with a skew matrix is balanced. -/
theorem commutator_isBalanced {H G : Matrix ClusterConf ClusterConf ℤ} (hH : IsBalanced H)
    (hskew : ∀ s t, G t s = -G s t) (hcons : ∀ s t, G s t ≠ 0 → occupied s = occupied t)
    (hflip : ∀ s t, G (flipAll s) (flipAll t) = G s t) : IsBalanced (H * G - G * H) := by
  refine ⟨fun s t => ?_, fun s t h => ?_, fun s t => ?_⟩
  · simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hH.symm t u, hskew u t, hskew s u, hH.symm u s]
    ring
  · by_contra hne
    apply h
    simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : occupied s = occupied u
    · have h2 : occupied u ≠ occupied t := fun h2 => hne (h1.trans h2)
      rw [not_not.mp (mt (hcons u t) h2), not_not.mp (mt (hH.conserve u t) h2)]
      ring
    · rw [not_not.mp (mt (hcons s u) h1), not_not.mp (mt (hH.conserve s u) h1)]
      ring
  · have hinv : Function.Involutive (flipAll : ClusterConf → ClusterConf) := fun s => by
      funext v; simp [flipAll]
    simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Function.Involutive.coe_toPerm, hH.flip, hflip]

theorem mem_shellPairs_ne {d : ℤ} {p : Fin 12 × Fin 12} (h : p ∈ shellPairs d) : p.1 ≠ p.2 := by
  simp only [shellPairs, List.mem_filter, decide_eq_true_eq] at h
  exact h.2.1.ne

theorem hopMatrix_isBalanced : IsBalanced hopMatrix := by
  refine IsBalanced.list_sum _ fun M hM => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hM
  have h := LocalTerm.matrix_isBalanced (t := .swap p.1 p.2 [])
    ⟨mem_shellPairs_ne hp, by simp, by simp, by simp⟩
  simpa [two_smul] using h.add h

theorem parityMatrix_isBalanced : IsBalanced parityMatrix := by
  refine IsBalanced.list_sum _ fun M hM => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hM
  exact LocalTerm.matrix_isBalanced (t := .signs [p.1, p.2]) (by decide : Even 2)

theorem stationaryMatrix_isBalanced (n : Fin 30) (part : Bool) :
    IsBalanced (stationaryMatrix n part) := by
  refine commutator_isBalanced ?_ (generatorMatrix_skew n) (generatorMatrix_conserve n)
    (generatorMatrix_flip n)
  split_ifs
  · exact parityMatrix_isBalanced
  · exact hopMatrix_isBalanced

/-! ## The local terms of a record are balanced -/

theorem pairTerm_wellFormed (a : Comp) {p : Fin 12 × Fin 12} (h : p.1 ≠ p.2) :
    (pairTerm a p).WellFormed := by
  cases a
  · exact ⟨h, by simp, by simp, by simp⟩
  · exact (by decide : Even 2)

theorem isBalanced_of_mem_shellMean {a : Comp} {d : ℤ} {x : Coef} {c : LocalTerm (Fin 12) × Coef}
    (h : c ∈ shellMean a d x) : IsBalanced c.1.matrix := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact LocalTerm.matrix_isBalanced (pairTerm_wellFormed a (mem_shellPairs_ne hp))

theorem isBalanced_of_mem_orbitMean {t : LocalTerm (Fin 12)} (ht : t.WellFormed) {x : Coef}
    {c : LocalTerm (Fin 12) × Coef} (h : c ∈ orbitMean t x) : IsBalanced c.1.matrix := by
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp h
  rw [LocalTerm.matrix_normalForm]
  exact LocalTerm.matrix_isBalanced (ht.map (clusterPerm_injective g))

theorem fourNullList_wellFormed : ∀ c ∈ fourNullList, c.1.WellFormed ∧ c.2.WellFormed := by
  decide +kernel

theorem pairNull_ne : ∀ n, (pairNull n).1 ≠ (pairNull n).2 := by decide

theorem isBalanced_of_mem_localTerms (r : SegmentRecord) {c : LocalTerm (Fin 12) × Coef}
    (h : c ∈ r.localTerms) : IsBalanced c.1.matrix := by
  simp only [SegmentRecord.localTerms, List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · obtain ⟨d, -, h⟩ := List.mem_flatMap.mp h
    exact isBalanced_of_mem_shellMean h
  · rcases List.mem_append.mp h with h | h <;> exact isBalanced_of_mem_shellMean h
  · rcases List.mem_append.mp h with h | h <;> exact isBalanced_of_mem_shellMean h
  · rcases List.mem_append.mp h with h | h <;> exact isBalanced_of_mem_shellMean h
  · obtain ⟨n, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨a, -, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    · exact isBalanced_of_mem_orbitMean (pairTerm_wellFormed a.1 (pairNull_ne n)) h
    · exact isBalanced_of_mem_shellMean h
  · obtain ⟨n, -, h⟩ := List.mem_flatMap.mp h
    have hn := fourNullList_wellFormed _ (List.get_mem fourNullList ⟨n, n.2⟩)
    rcases List.mem_append.mp h with h | h
    · exact isBalanced_of_mem_orbitMean hn.1 h
    · exact isBalanced_of_mem_orbitMean hn.2 h

/-- The matrix of a certificate is symmetric, keeps the number of occupied sites, and is invariant
under the flip of all spins. -/
theorem witnessAt_isBalanced (r : SegmentRecord) {K : Type*} [Field K] (Δ σ : K) :
    IsBalanced (r.witnessAt Δ σ) := by
  refine ((IsBalanced.one.smul _).add (IsBalanced.list_sum _ fun M hM => ?_)).add
    (IsBalanced.sum _ _ fun n _ => ?_)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hM
    exact ((isBalanced_of_mem_localTerms r hc).map_intCast K).smul _
  · exact (((stationaryMatrix_isBalanced n false).map_intCast K).add
      (((stationaryMatrix_isBalanced n true).map_intCast K).smul Δ)).smul _

end HoneycombXXZ
