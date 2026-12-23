-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Cluster

/-!
# Positive definite matrices from integer eliminations

* `posSemidef_diagonal_add`: a symmetric matrix plus its absolute row sums on the diagonal is
  positive semidefinite.
* `LowerSchurPositive.posDef`: a symmetric integer matrix that passes the elimination is positive
  definite.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace HoneycombXXZ

section RealMatrices

variable {m : Type*} [Fintype m]

omit [Fintype m] in
theorem isHermitian_of_isSymm {M : Matrix m m ℝ} (hM : M.IsSymm) : M.IsHermitian := by
  ext i j
  rw [conjTranspose_apply, star_trivial, hM.apply i j]

/-- The quadratic form as a double sum. -/
theorem dotProduct_mulVec_eq_sum (M : Matrix m m ℝ) (x : m → ℝ) :
    x ⬝ᵥ M *ᵥ x = ∑ i, ∑ j, x i * M i j * x j := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

theorem posDef_of_sum_pos {M : Matrix m m ℝ} (hM : M.IsSymm)
    (h : ∀ x : m → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * M i j * x j) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_of_isSymm hM) ?_
  intro x hx
  rw [star_trivial, dotProduct_mulVec_eq_sum]
  exact h x hx

theorem sum_pos_of_posDef {M : Matrix m m ℝ} (hM : M.PosDef) {x : m → ℝ} (hx : x ≠ 0) :
    0 < ∑ i, ∑ j, x i * M i j * x j := by
  have h := hM.dotProduct_mulVec_pos hx
  rwa [star_trivial, dotProduct_mulVec_eq_sum] at h

/-- A symmetric matrix plus bounds of its absolute row sums on the diagonal is positive
semidefinite. -/
theorem posSemidef_diagonal_add [DecidableEq m] {K : Matrix m m ℝ} (hK : K.IsSymm) {ρ : m → ℝ}
    (h : ∀ i, ∑ j, |K i j| ≤ ρ i) : (diagonal ρ + K).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact (isHermitian_diagonal _).add (isHermitian_of_isSymm hK)
  intro x
  rw [star_trivial, add_mulVec, dotProduct_add, dotProduct_mulVec_eq_sum K]
  have hdiag : x ⬝ᵥ diagonal ρ *ᵥ x = ∑ i, ρ i * x i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- every product is bounded by the arithmetic mean
  have hterm : ∀ i j, -(|K i j| * x i ^ 2 / 2 + |K i j| * x j ^ 2 / 2) ≤ x i * K i j * x j := by
    intro i j
    have h1 : |x i * K i j * x j| = |K i j| * (|x i| * |x j|) := by
      rw [abs_mul, abs_mul]; ring
    have h2 : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (K i j))
    have h4 := neg_abs_le (x i * K i j * x j)
    rw [h1] at h4
    linarith
  have hswap : ∑ i, ∑ j, |K i j| * x j ^ 2 / 2 = ∑ i, ∑ j, |K i j| * x i ^ 2 / 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hK.apply i j]
  have hsum : -(∑ i, (∑ j, |K i j|) * x i ^ 2) ≤ ∑ i, ∑ j, x i * K i j * x j := by
    calc -(∑ i, (∑ j, |K i j|) * x i ^ 2)
        = ∑ i, ∑ j, -(|K i j| * x i ^ 2 / 2 + |K i j| * x j ^ 2 / 2) := by
          simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib]
          rw [hswap, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have hle : ∑ i, (∑ j, |K i j|) * x i ^ 2 ≤ ∑ i, ρ i * x i ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  rw [hdiag]
  linarith

/-- **Gershgorin.** A symmetric matrix of dimension `d` with diagonal entries at least `d` and other
entries of absolute value less than `1` is positive definite. -/
theorem posDef_of_diagonal_ge {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm)
    (hdiag : ∀ i, (n : ℝ) ≤ E i i) (hoff : ∀ i j, i ≠ j → |E i j| < 1) : E.PosDef := by
  classical
  -- the off-diagonal part has absolute row sums at most `n - 1`
  let O : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then 0 else E i j
  have hO : O.IsSymm := by
    ext i j
    show (if j = i then 0 else E j i) = if i = j then 0 else E i j
    rw [hE.apply i j]
    simp only [eq_comm]
  have hrow : ∀ i, ∑ j, |O i j| ≤ (n : ℝ) - 1 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h0 : |O i i| = 0 := by simp [O]
    have h1 : ∑ j ∈ Finset.univ.erase i, |O i j| ≤ ∑ j ∈ Finset.univ.erase i, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simpa [O, hij] using (hoff i j hij).le
    have h2 : ∑ j ∈ Finset.univ.erase i, (1 : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.one_le_of_lt i.pos),
        Nat.cast_one]
    linarith
  have hsplit : E = diagonal (fun i => E i i - ((n : ℝ) - 1))
      + (diagonal (fun _ => (n : ℝ) - 1) + O) := by
    ext i j
    rw [Matrix.add_apply, Matrix.add_apply]
    show E i j = _ + (_ + if i = j then 0 else E i j)
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hsplit]
  refine PosDef.add_posSemidef (PosDef.diagonal fun i => ?_) (posSemidef_diagonal_add hO hrow)
  have := hdiag i
  simp only [sub_pos]
  linarith

theorem posSemidef_list_sum {n : Type*} (L : List (Matrix n n ℝ)) (h : ∀ M ∈ L, M.PosSemidef) :
    L.sum.PosSemidef := by
  induction L with
  | nil => simpa using PosSemidef.zero
  | cons M L ih =>
    rw [List.sum_cons]
    exact (h M List.mem_cons_self).add (ih fun N hN => h N (List.mem_cons_of_mem _ hN))

end RealMatrices

/-! ## Sums over a list with repeated terms -/

section Lists

variable {T V : Type*} [DecidableEq T] [AddCommGroup V] [Module ℚ V]

theorem totalCoeff_cons (c : T × Coef) (L : List (T × Coef)) (Δ σ : ℚ) (t : T) :
    totalCoeff (c :: L) Δ σ t = (if c.1 = t then c.2.eval Δ σ else 0) + totalCoeff L Δ σ t := by
  unfold totalCoeff
  by_cases h : c.1 = t <;> simp [List.filter_cons, h]

/-- Terms with total coefficient zero can be left out. -/
theorem sum_filter_coeff (f : T → ℚ) (F : T → V) (l : List T) :
    ((l.filter fun t => f t ≠ 0).map fun t => f t • F t).sum = (l.map fun t => f t • F t).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h : f t = 0
    · simp [List.filter_cons, h] at ih ⊢
      exact ih
    · simp [List.filter_cons, h] at ih ⊢
      exact ih

/-- The sum over the distinct terms with their total coefficients is the sum over the list. -/
theorem sum_totalCoeff (L : List (T × Coef)) (Δ σ : ℚ) (F : T → V) :
    ((L.map Prod.fst).dedup.map fun t => totalCoeff L Δ σ t • F t).sum
      = (L.map fun c => c.2.eval Δ σ • F c.1).sum := by
  have key : ∀ (L : List (T × Coef)) (S : Finset T), (∀ c ∈ L, c.1 ∈ S) →
      ∑ t ∈ S, totalCoeff L Δ σ t • F t = (L.map fun c => c.2.eval Δ σ • F c.1).sum := by
    intro L S
    induction L with
    | nil => intro _; simp [totalCoeff]
    | cons c L ih =>
      intro h
      have h1 := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
      simp only [totalCoeff_cons, add_smul, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
      rw [h1]
      congr 1
      rw [Finset.sum_eq_single c.1]
      · simp
      · intro t _ ht
        simp [Ne.symm ht]
      · intro hc
        exact absurd (h c List.mem_cons_self) hc
  rw [← List.sum_toFinset _ (List.nodup_dedup _)]
  refine key L _ fun c hc => ?_
  simp only [List.mem_toFinset, List.mem_dedup, List.mem_map]
  exact ⟨c, hc, rfl⟩

end Lists

/-! ## Sectors -/

theorem confOfNat_ofBits (s : ClusterConf) : confOfNat (Nat.ofBits s) = s := by
  funext i
  simp [confOfNat]

theorem confOfNat_injOn {a b : ℕ} (ha : a < 4096) (hb : b < 4096)
    (h : confOfNat a = confOfNat b) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 12
  · exact congrFun h ⟨i, hi⟩
  · have hpow : 4096 ≤ 2 ^ i := by
      calc 4096 = 2 ^ 12 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]

theorem mem_sectorStates {k : ℕ} {s : ClusterConf} : s ∈ sectorStates k ↔ occupied s = k := by
  simp only [sectorStates, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨Nat.ofBits s, ?_, confOfNat_ofBits s⟩, h⟩⟩
  simpa using Nat.ofBits_lt_two_pow s

theorem nodup_sectorStates (k : ℕ) : (sectorStates k).Nodup := by
  refine List.Nodup.filter _ ?_
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb h
  exact confOfNat_injOn (List.mem_range.mp ha) (List.mem_range.mp hb) h

theorem sectorStates_get_injective (k : ℕ) : Function.Injective (sectorStates k).get :=
  List.nodup_iff_injective_get.mp (nodup_sectorStates k)

theorem occupied_get (k : ℕ) (i : Fin (sectorDim k)) : occupied ((sectorStates k).get i) = k :=
  mem_sectorStates.mp (List.get_mem _ _)

theorem sum_sector {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ClusterConf → M) :
    ∑ i : Fin (sectorDim k), f ((sectorStates k).get i)
      = ∑ s ∈ Finset.univ.filter (fun s => occupied s = k), f s := by
  have h : Finset.univ.filter (fun s => occupied s = k) = (sectorStates k).toFinset := by
    ext s
    simp [mem_sectorStates]
  rw [h, List.sum_toFinset _ (nodup_sectorStates k)]
  exact Fin.sum_univ_fun_getElem (sectorStates k) f

theorem occupied_le (s : ClusterConf) : occupied s ≤ 12 := by
  simpa [occupied] using Finset.card_filter_le (Finset.univ : Finset (Fin 12)) fun v => s v

/-- The flip of all spins. -/
def flipAll {V : Type*} (s : V → Bool) : V → Bool := fun v => !s v

theorem occupied_flipAll (s : ClusterConf) : occupied (flipAll s) = 12 - occupied s := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 12)))
    (fun v => s v = true)
  have h' : occupied (flipAll s) = (Finset.univ.filter fun v => ¬ s v = true).card := by
    simp [occupied, flipAll]
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [h', occupied]
  omega

/-- A matrix that is symmetric, keeps the number of occupied sites, and does not change under the
flip of all spins. -/
structure IsBalanced {R : Type*} [Zero R] (M : Matrix ClusterConf ClusterConf R) : Prop where
  symm : ∀ s t, M s t = M t s
  conserve : ∀ s t, M s t ≠ 0 → occupied s = occupied t
  flip : ∀ s t, M (flipAll s) (flipAll t) = M s t

/-- **Reduction to the sectors.** Such a matrix is positive definite when its blocks for `0, …, 6`
occupied sites are positive definite. -/
theorem IsBalanced.posDef {M : Matrix ClusterConf ClusterConf ℝ} (hM : IsBalanced M)
    (h : ∀ k ≤ 6, (sectorBlock k M).PosDef) : M.PosDef := by
  -- the flip of all spins maps the sector `k` to the sector `12 - k`
  have hall : ∀ k ≤ 12, (sectorBlock k M).PosDef := by
    intro k hk
    by_cases hk6 : k ≤ 6
    · exact h k hk6
    have hex : ∀ i : Fin (sectorDim k), ∃ j : Fin (sectorDim (12 - k)),
        (sectorStates (12 - k)).get j = flipAll ((sectorStates k).get i) := by
      intro i
      refine List.mem_iff_get.mp (mem_sectorStates.mpr ?_)
      rw [occupied_flipAll, occupied_get]
    choose e he using hex
    have hinj : Function.Injective e := by
      intro i j hij
      apply sectorStates_get_injective k
      have h1 : flipAll ((sectorStates k).get i) = flipAll ((sectorStates k).get j) := by
        rw [← he, ← he, hij]
      funext v
      simpa [flipAll] using congrFun h1 v
    have hsub : sectorBlock k M = (sectorBlock (12 - k) M).submatrix e e := by
      ext i j
      show M _ _ = M ((sectorStates (12 - k)).get (e i)) ((sectorStates (12 - k)).get (e j))
      rw [he, he, hM.flip]
    rw [hsub]
    exact (h (12 - k) (by omega)).submatrix hinj
  refine posDef_of_sum_pos (by ext s t; exact hM.symm t s) fun x hx => ?_
  -- the quadratic form is the sum of the quadratic forms of the sectors
  have hsplit : ∑ s, ∑ t, x s * M s t * x t = ∑ k ∈ Finset.range 13,
      ∑ i, ∑ j, x ((sectorStates k).get i) * sectorBlock k M i j * x ((sectorStates k).get j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 13)
      (g := fun s : ClusterConf => occupied s)
      (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (occupied_le s)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sum_sector k fun s => ∑ t, x s * M s t * x t]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := sum_sector k fun t => x ((sectorStates k).get i) * M ((sectorStates k).get i) t * x t
    refine Eq.trans ?_ h1.symm
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
    have hzero : M ((sectorStates k).get i) t = 0 := by
      by_contra hne
      have := hM.conserve _ _ hne
      rw [occupied_get] at this
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.symm⟩)
    rw [hzero, mul_zero, zero_mul]
  rw [hsplit]
  obtain ⟨s, hs⟩ : ∃ s, x s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  have hterm : ∀ k ≤ 12, 0 ≤ ∑ i, ∑ j,
      x ((sectorStates k).get i) * sectorBlock k M i j * x ((sectorStates k).get j) := by
    intro k hk
    by_cases h0 : (fun i => x ((sectorStates k).get i)) = 0
    · have h0' : ∀ i, x ((sectorStates k).get i) = 0 := fun i => congrFun h0 i
      simp only [h0', zero_mul, Finset.sum_const_zero, le_refl]
    · exact (sum_pos_of_posDef (hall k hk) h0).le
  refine Finset.sum_pos' (fun k hk => hterm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    ⟨occupied s, Finset.mem_range.mpr (Nat.lt_succ_of_le (occupied_le s)), ?_⟩
  refine sum_pos_of_posDef (hall _ (occupied_le s))
    (x := fun i => x ((sectorStates (occupied s)).get i)) fun h0 => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_sectorStates.mpr (rfl : occupied s = occupied s))
  exact hs (by rw [← hi]; exact congrFun h0 i)

/-! ## The elimination -/

/-- The matrix after one step of the elimination. -/
def schurStep {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => A i.succ j.succ - ⌈((A 0 i.succ * A 0 j.succ : ℤ) : ℚ) / A 0 0⌉
    - if i = j then (n : ℤ) else 0

theorem lowerSchurPositive_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    LowerSchurPositive (n + 1) A ↔ 0 < A 0 0 ∧ LowerSchurPositive n (schurStep A) := Iff.rfl

theorem schurStep_isSymm {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : A.IsSymm) :
    (schurStep A).IsSymm := by
  ext i j
  show A j.succ i.succ - ⌈((A 0 j.succ * A 0 i.succ : ℤ) : ℚ) / A 0 0⌉
      - (if j = i then (n : ℤ) else 0)
    = A i.succ j.succ - ⌈((A 0 i.succ * A 0 j.succ : ℤ) : ℚ) / A 0 0⌉ - if i = j then (n : ℤ) else 0
  rw [hA.apply i.succ j.succ, mul_comm (A 0 j.succ)]
  simp only [eq_comm]

/-- The exact Schur complement is the matrix after one step plus a positive definite matrix. -/
theorem schurComplement_posDef {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : A.IsSymm)
    (h : ((schurStep A).map (Int.cast : ℤ → ℝ)).PosDef) :
    (Matrix.of fun i j : Fin n =>
      (A i.succ j.succ : ℝ) - (A 0 i.succ : ℝ) * A 0 j.succ / A 0 0).PosDef := by
  let E : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    ((⌈((A 0 i.succ * A 0 j.succ : ℤ) : ℚ) / A 0 0⌉ : ℤ) : ℝ)
      - (A 0 i.succ : ℝ) * A 0 j.succ / A 0 0 + if i = j then (n : ℝ) else 0
  -- the rounding error of a product is in `[0, 1)`
  have hround : ∀ i j : Fin n,
      0 ≤ ((⌈((A 0 i.succ * A 0 j.succ : ℤ) : ℚ) / A 0 0⌉ : ℤ) : ℝ)
        - (A 0 i.succ : ℝ) * A 0 j.succ / A 0 0 ∧
      ((⌈((A 0 i.succ * A 0 j.succ : ℤ) : ℚ) / A 0 0⌉ : ℤ) : ℝ)
        - (A 0 i.succ : ℝ) * A 0 j.succ / A 0 0 < 1 := by
    intro i j
    have h1 := Int.le_ceil (((A 0 i.succ * A 0 j.succ : ℤ) : ℚ) / A 0 0)
    have h2 := Int.ceil_lt_add_one (((A 0 i.succ * A 0 j.succ : ℤ) : ℚ) / A 0 0)
    have h1' := (Rat.cast_le (K := ℝ)).mpr h1
    have h2' := (Rat.cast_lt (K := ℝ)).mpr h2
    push_cast at h1' h2' ⊢
    constructor <;> linarith
  have hE : E.PosDef := by
    refine posDef_of_diagonal_ge ?_ ?_ ?_
    · ext i j
      show ((⌈((A 0 j.succ * A 0 i.succ : ℤ) : ℚ) / A 0 0⌉ : ℤ) : ℝ)
        - (A 0 j.succ : ℝ) * A 0 i.succ / A 0 0 + (if j = i then (n : ℝ) else 0) = E i j
      rw [mul_comm (A 0 j.succ), mul_comm (A 0 j.succ : ℝ)]
      simp only [E, eq_comm]
    · intro i
      have := (hround i i).1
      simp only [E, ite_true]
      linarith
    · intro i j hij
      simp only [E, hij, ite_false, add_zero]
      rw [abs_lt]
      exact ⟨by linarith [(hround i j).1], (hround i j).2⟩
  have hsplit : (Matrix.of fun i j : Fin n =>
      (A i.succ j.succ : ℝ) - (A 0 i.succ : ℝ) * A 0 j.succ / A 0 0)
        = (schurStep A).map (Int.cast : ℤ → ℝ) + E := by
    ext i j
    rw [Matrix.add_apply, of_apply, map_apply]
    simp only [schurStep, E]
    split_ifs <;> push_cast <;> ring
  rw [hsplit]
  exact h.add hE

/-- **A symmetric integer matrix that passes the elimination is positive definite.** -/
theorem LowerSchurPositive.posDef : ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ},
    LowerSchurPositive n A → A.IsSymm → (A.map (Int.cast : ℤ → ℝ)).PosDef
  | 0, A, _, _ => posDef_of_sum_pos (by ext i; exact i.elim0) fun x hx =>
      absurd (Subsingleton.elim x 0) hx
  | n + 1, A, h, hA => by
    rw [lowerSchurPositive_succ] at h
    obtain ⟨hp, hrest⟩ := h
    have hS := schurComplement_posDef hA (hrest.posDef (schurStep_isSymm hA))
    have hp' : (0 : ℝ) < A 0 0 := by exact_mod_cast hp
    refine posDef_of_sum_pos (hA.map _) fun x hx => ?_
    -- complete the square in the first variable
    set β : ℝ := ∑ j : Fin n, (A 0 j.succ : ℝ) * x j.succ with hβ
    set S : ℝ := ∑ i : Fin n, ∑ j : Fin n, x i.succ *
      ((A i.succ j.succ : ℝ) - (A 0 i.succ : ℝ) * A 0 j.succ / A 0 0) * x j.succ with hSdef
    have hsq : β ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
        x i.succ * ((A 0 i.succ : ℝ) * A 0 j.succ) * x j.succ := by
      rw [sq, hβ, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hcol : ∑ i : Fin n, x i.succ * (A i.succ 0 : ℝ) * x 0 = β * x 0 := by
      rw [hβ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hA.apply 0 i.succ]; ring
    have hrow : ∑ j : Fin n, x 0 * (A 0 j.succ : ℝ) * x j.succ = x 0 * β := by
      rw [hβ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hCS : ∑ i : Fin n, ∑ j : Fin n, x i.succ * (A i.succ j.succ : ℝ) * x j.succ
        = S + β ^ 2 / A 0 0 := by
      rw [hsq, hSdef, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have htotal : ∑ i, ∑ j, x i * (A.map (Int.cast : ℤ → ℝ)) i j * x j
        = A 0 0 * (x 0 + β / A 0 0) ^ 2 + S := by
      simp only [map_apply, Fin.sum_univ_succ (n := n), Finset.sum_add_distrib]
      rw [hcol, hrow, hCS]
      field_simp
      ring
    rw [htotal]
    by_cases hy : (fun i : Fin n => x i.succ) = 0
    · -- only the first component is nonzero
      have hzero : ∀ i : Fin n, x i.succ = 0 := fun i => congrFun hy i
      have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        funext i
        refine Fin.cases h0 (fun j => hzero j) i
      have hβ0 : β = 0 := by simp [hβ, hzero]
      have hS0 : S = 0 := by simp [hSdef, hzero]
      rw [hβ0, hS0, zero_div, add_zero, add_zero]
      positivity
    · have hSpos : 0 < S := by
        have := sum_pos_of_posDef hS hy
        simpa only [of_apply] using this
      have : 0 ≤ (A 0 0 : ℝ) * (x 0 + β / A 0 0) ^ 2 := by positivity
      linarith

end HoneycombXXZ
