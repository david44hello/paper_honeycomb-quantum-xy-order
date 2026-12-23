-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.ClusterBalancedAux

/-!
# The matrices of the certificates are positive definite

* `SegmentRecord.integerBlock_le`: the integer matrix is below `2⁵¹` times the block of the matrix
  `M_a(Δ)` in the order of symmetric matrices.
* `SegmentRecord.clusterWitness_posDef`: `M_a(Δ)` is positive definite at an end point `Δ` when the
  integer matrices for `0, …, 6` occupied sites pass the elimination.
* `SegmentRecord.clusterWitnessReal_posDef`: then `M_a(Δ)` is positive definite for all real `Δ` in
  the segment.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace HoneycombXXZ

-- the lists of configurations are never evaluated
attribute [local irreducible] sectorStates

/-! ## Entries of lists of matrices -/

theorem list_sum_apply {m n R : Type*} [AddCommMonoid R] (L : List (Matrix m n R)) (i : m) (j : n) :
    L.sum i j = (L.map fun M => M i j).sum := by
  induction L with
  | nil => rfl
  | cons M L ih => rw [List.sum_cons, Matrix.add_apply, ih, List.map_cons, List.sum_cons]

/-- Rounding down all coefficients of a list changes the sum by a list of matrices that become
positive when one unit is added to each. -/
theorem list_sum_rounding {ι V : Type*} [AddCommGroup V] [Module ℝ V] (L : List ι) (N : ℝ)
    (a b : ι → ℝ) (F W : ι → V) (u : V) :
    N • (L.map fun i => a i • F i).sum - (L.map fun i => b i • F i - W i).sum + (L.length : ℝ) • u
      = (L.map fun i => (N * a i - b i) • F i + W i + u).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [← ih]
    module

namespace SegmentRecord

variable (r : SegmentRecord)

/-- The entries of the matrix. -/
theorem witnessAt_apply {K : Type*} [Field K] (Δ σ : K) (s t : ClusterConf) :
    r.witnessAt Δ σ s t = r.constant.eval Δ σ * (if s = t then 1 else 0)
      + (r.localTerms.map fun c => c.2.eval Δ σ * (c.1.matrix s t : K)).sum
      + ∑ n : Fin 30, (r.stationaryNull n : K) *
          ((stationaryMatrix n false s t : K) + Δ * (stationaryMatrix n true s t : K)) := by
  simp only [witnessAt, termSum, stationarySum, Matrix.add_apply, Matrix.smul_apply,
    list_sum_apply, List.map_map, Matrix.sum_apply, map_apply, smul_eq_mul, Matrix.one_apply,
    Function.comp_def]

theorem coef_eval_cast (c : Coef) (Δ σ : ℚ) :
    ((c.eval Δ σ : ℚ) : ℝ) = c.eval (Δ : ℝ) (σ : ℝ) := by
  simp [Coef.eval]

/-- The rational matrix at an end point is the real matrix at the same point. -/
theorem clusterWitness_map (Δ : ℚ) :
    (r.clusterWitness Δ).map (Rat.cast : ℚ → ℝ) = r.witnessAt (Δ : ℝ) (capScale Δ : ℝ) := by
  ext s t
  rw [map_apply, clusterWitness, witnessAt_apply, witnessAt_apply]
  push_cast [Rat.cast_list_sum, List.map_map, Function.comp_def, coef_eval_cast]
  by_cases hst : s = t <;> simp only [hst, ite_true, ite_false, Rat.cast_one, Rat.cast_zero]

/-! ## The integer matrices are lower bounds -/

/-- The real block of a local term. -/
def termBlock (k : ℕ) (t : LocalTerm (Fin 12)) : Matrix (Fin (sectorDim k)) (Fin (sectorDim k)) ℝ :=
  (sectorBlock k t.matrix).map Int.cast

/-- The real block of a commutator. -/
def commutatorBlock (k : ℕ) (c : Fin 30 × Bool) :
    Matrix (Fin (sectorDim k)) (Fin (sectorDim k)) ℝ :=
  (sectorBlock k (stationaryMatrix c.1 c.2)).map Int.cast

/-- The sum over the nonzero local terms. -/
theorem sum_activeTerms (Δ : ℚ) (k : ℕ) :
    ((r.activeTerms Δ).map fun t => (r.coeff Δ t : ℝ) • termBlock k t).sum
      = (r.localTerms.map fun c => (c.2.eval Δ (capScale Δ) : ℝ) • termBlock k c.1).sum := by
  have h1 := sum_filter_coeff (r.coeff Δ) (termBlock k) (r.localTerms.map Prod.fst).dedup
  have h2 := sum_totalCoeff r.localTerms Δ (capScale Δ) (termBlock k)
  simp only [← coef_eval_cast, Rat.cast_smul_eq_qsmul]
  exact h1.trans h2

/-- The sum over the nonzero commutators. -/
theorem sum_activeCommutators (Δ : ℚ) (k : ℕ) :
    ((r.activeCommutators Δ).map fun c => (r.stationaryCoeff Δ c : ℝ) • commutatorBlock k c).sum
      = ∑ n : Fin 30, (r.stationaryNull n : ℝ) •
          (commutatorBlock k (n, false) + (Δ : ℝ) • commutatorBlock k (n, true)) := by
  have h1 := sum_filter_coeff (r.stationaryCoeff Δ) (commutatorBlock k)
    (List.finRange 30 ×ˢ [false, true])
  simp only [Rat.cast_smul_eq_qsmul]
  refine h1.trans ?_
  have hnodup : (List.finRange 30 ×ˢ [false, true]).Nodup :=
    (List.nodup_finRange 30).product (by decide)
  have huniv : (List.finRange 30 ×ˢ [false, true]).toFinset = Finset.univ := by
    ext c
    rcases c with ⟨n, b⟩
    cases b <;> simp
  rw [← List.sum_toFinset _ hnodup, huniv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_bool]
  simp only [stationaryCoeff, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_smul]
  rw [add_comm, smul_add]

/-- The block of the real matrix as a sum over the nonzero terms. -/
theorem sectorBlock_witness (Δ : ℚ) (k : ℕ) :
    sectorBlock k ((r.clusterWitness Δ).map (Rat.cast : ℚ → ℝ))
      = ((r.constant.eval Δ (capScale Δ) : ℚ) : ℝ) • 1
        + ((r.activeTerms Δ).map fun t => (r.coeff Δ t : ℝ) • termBlock k t).sum
        + ((r.activeCommutators Δ).map fun c =>
            (r.stationaryCoeff Δ c : ℝ) • commutatorBlock k c).sum := by
  rw [sum_activeTerms, sum_activeCommutators, clusterWitness_map]
  ext i j
  show r.witnessAt (Δ : ℝ) (capScale Δ : ℝ) _ _ = _
  rw [witnessAt_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, list_sum_apply, List.map_map,
    Matrix.sum_apply, smul_eq_mul, Matrix.one_apply, Function.comp_def, termBlock, commutatorBlock,
    map_apply, sectorBlock, submatrix_apply, (sectorStates_get_injective k).eq_iff, coef_eval_cast]

/-- The cast of a combination of integer matrices. It is stated for arbitrary matrices, so no checker has
to look into the matrices of the certificate. -/
theorem map_combination {ι κ : Type*} {n : ℕ} (d : ℤ) (L : List ι) (L' : List κ) (x : ι → ℤ)
    (M : ι → Matrix (Fin n) (Fin n) ℤ) (y : κ → ℤ) (N : κ → Matrix (Fin n) (Fin n) ℤ) (m : κ → ℕ) :
    (d • (1 : Matrix (Fin n) (Fin n) ℤ) + (L.map fun t => x t • M t).sum
        + (L'.map fun c => y c • N c - (m c : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).sum).map
          (Int.cast : ℤ → ℝ)
      = (d : ℝ) • 1 + (L.map fun t => (x t : ℝ) • (M t).map (Int.cast : ℤ → ℝ) - 0).sum
        + (L'.map fun c => (y c : ℝ) • (N c).map (Int.cast : ℤ → ℝ)
            - (m c : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).sum := by
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, list_sum_apply, List.map_map,
    smul_eq_mul, Matrix.one_apply, Function.comp_def, Matrix.sub_apply, Matrix.zero_apply, sub_zero]
  push_cast [Int.cast_list_sum, List.map_map, Function.comp_def]
  rfl

/-- The integer matrix as a sum over the nonzero terms. -/
theorem integerBlock_map (Δ : ℚ) (k : ℕ) :
    (r.integerBlock Δ k).map (Int.cast : ℤ → ℝ)
      = (r.integerDiagonal Δ : ℝ) • 1
        + ((r.activeTerms Δ).map fun t =>
            (scaledFloor (r.coeff Δ t) : ℝ) • termBlock k t - 0).sum
        + ((r.activeCommutators Δ).map fun c =>
            (scaledFloor (r.stationaryCoeff Δ c) : ℝ) • commutatorBlock k c
              - (maxRowSum (sectorBlock k (stationaryMatrix c.1 c.2)) : ℝ) •
                (1 : Matrix (Fin (sectorDim k)) (Fin (sectorDim k)) ℝ)).sum := by
  unfold integerBlock termBlock commutatorBlock
  exact map_combination (r.integerDiagonal Δ) (r.activeTerms Δ) (r.activeCommutators Δ)
    (fun t => scaledFloor (r.coeff Δ t)) (fun t => sectorBlock k t.matrix)
    (fun c => scaledFloor (r.stationaryCoeff Δ c)) (fun c => sectorBlock k (stationaryMatrix c.1 c.2))
    (fun c => maxRowSum (sectorBlock k (stationaryMatrix c.1 c.2)))

theorem rounding_mem (x : ℚ) :
    0 ≤ (2 : ℝ) ^ 51 * x - scaledFloor x ∧ (2 : ℝ) ^ 51 * x - scaledFloor x ≤ 1 := by
  have h1 := (Rat.cast_le (K := ℝ)).mpr (Int.floor_le (2 ^ 51 * x))
  have h2 := (Rat.cast_lt (K := ℝ)).mpr (Int.lt_floor_add_one (2 ^ 51 * x))
  push_cast at h1 h2
  unfold scaledFloor
  constructor <;> linarith

/-- A symmetric matrix with a coefficient in `[0, 1]` plus a bound of its row sums is positive. -/
theorem posSemidef_smul_add {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) {ρ x : ℝ}
    (hρ : ∀ i, ∑ j, |M i j| ≤ ρ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (x • M + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have h : x • M + ρ • (1 : Matrix (Fin n) (Fin n) ℝ) = diagonal (fun _ => ρ) + x • M := by
    rw [add_comm, smul_one_eq_diagonal]
  rw [h]
  refine posSemidef_diagonal_add (hM.smul x) fun i => ?_
  have hsum : ∑ j, |(x • M) i j| = x * ∑ j, |M i j| := by
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h0, Finset.mul_sum]
  rw [hsum]
  have hnonneg : 0 ≤ ∑ j, |M i j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  calc x * ∑ j, |M i j| ≤ 1 * ∑ j, |M i j| := mul_le_mul_of_nonneg_right h1 hnonneg
    _ ≤ ρ := by rw [one_mul]; exact hρ i

theorem isSymm_sectorBlock_map {M : Matrix ClusterConf ClusterConf ℤ} (hM : IsBalanced M) (k : ℕ) :
    ((sectorBlock k M).map (Int.cast : ℤ → ℝ)).IsSymm := by
  ext i j
  show ((M _ _ : ℤ) : ℝ) = ((M _ _ : ℤ) : ℝ)
  rw [hM.symm]

theorem rowSum_le_maxRowSum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    ∑ j, |(M.map (Int.cast : ℤ → ℝ)) i j| ≤ maxRowSum M := by
  have h : ∑ j, (M i j).natAbs ≤ maxRowSum M :=
    Finset.le_sup (f := fun i => ∑ j, (M i j).natAbs) (Finset.mem_univ i)
  calc ∑ j, |(M.map (Int.cast : ℤ → ℝ)) i j| = ((∑ j, (M i j).natAbs : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_apply, Nat.cast_natAbs, Int.cast_abs]
    _ ≤ maxRowSum M := by exact_mod_cast h

/-- Every nonzero local term is the first component of a term of the record. -/
theorem isBalanced_of_mem_activeTerms {Δ : ℚ} {t : LocalTerm (Fin 12)} (h : t ∈ r.activeTerms Δ) :
    IsBalanced t.matrix := by
  have h1 := List.mem_dedup.mp (List.mem_of_mem_filter h)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h1
  exact isBalanced_of_mem_localTerms r hc

/-- **The integer matrix is a lower bound.** The matrix `2⁵¹ M_a(Δ)` on the configurations with `k`
occupied sites minus the integer matrix is positive semidefinite. -/
theorem integerBlock_le (Δ : ℚ) (k : ℕ) :
    ((2 : ℝ) ^ 51 • sectorBlock k ((r.clusterWitness Δ).map (Rat.cast : ℚ → ℝ))
      - (r.integerBlock Δ k).map (Int.cast : ℤ → ℝ)).PosSemidef := by
  set u : Matrix (Fin (sectorDim k)) (Fin (sectorDim k)) ℝ := 1 with hu
  have hterms := list_sum_rounding (r.activeTerms Δ) (2 ^ 51) (fun t => (r.coeff Δ t : ℝ))
    (fun t => (scaledFloor (r.coeff Δ t) : ℝ)) (termBlock k) (fun _ => 0) u
  have hcomm := list_sum_rounding (r.activeCommutators Δ) (2 ^ 51)
    (fun c => (r.stationaryCoeff Δ c : ℝ)) (fun c => (scaledFloor (r.stationaryCoeff Δ c) : ℝ))
    (commutatorBlock k)
    (fun c => (maxRowSum (sectorBlock k (stationaryMatrix c.1 c.2)) : ℝ) • u) u
  have hdiag : (r.integerDiagonal Δ : ℝ) = scaledFloor (r.constant.eval Δ (capScale Δ))
      - ((r.activeTerms Δ).length + (r.activeCommutators Δ).length) := by
    rw [integerDiagonal, Int.cast_sub, Int.cast_natCast, Nat.cast_add]
  -- the difference is a sum of positive semidefinite matrices, one for each rounded coefficient
  have hsplit : (2 : ℝ) ^ 51 • sectorBlock k ((r.clusterWitness Δ).map (Rat.cast : ℚ → ℝ))
      - (r.integerBlock Δ k).map (Int.cast : ℤ → ℝ)
      = ((2 : ℝ) ^ 51 * ((r.constant.eval Δ (capScale Δ) : ℚ) : ℝ)
          - scaledFloor (r.constant.eval Δ (capScale Δ))) • u
        + ((r.activeTerms Δ).map fun t =>
            ((2 : ℝ) ^ 51 * r.coeff Δ t - scaledFloor (r.coeff Δ t)) • termBlock k t + 0 + u).sum
        + ((r.activeCommutators Δ).map fun c =>
            ((2 : ℝ) ^ 51 * r.stationaryCoeff Δ c - scaledFloor (r.stationaryCoeff Δ c)) •
              commutatorBlock k c
              + (maxRowSum (sectorBlock k (stationaryMatrix c.1 c.2)) : ℝ) • u + u).sum := by
    rw [sectorBlock_witness, integerBlock_map, ← hterms, ← hcomm, hdiag]
    module
  rw [hsplit]
  refine ((PosSemidef.one.smul (rounding_mem _).1).add (posSemidef_list_sum _ fun M hM => ?_)).add
    (posSemidef_list_sum _ fun M hM => ?_)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hM
    have h := posSemidef_smul_add (ρ := 1)
      (isSymm_sectorBlock_map (r.isBalanced_of_mem_activeTerms ht) k)
      (fun i => by
        have := rowSum_sectorBlock_le t k i
        simp only [map_apply]
        exact_mod_cast this) (rounding_mem (r.coeff Δ t)).1 (rounding_mem (r.coeff Δ t)).2
    rw [one_smul] at h
    rw [add_zero]
    exact h
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hM
    exact (posSemidef_smul_add
      (isSymm_sectorBlock_map (stationaryMatrix_isBalanced c.1 c.2) k)
      (rowSum_le_maxRowSum _) (rounding_mem (r.stationaryCoeff Δ c)).1
      (rounding_mem (r.stationaryCoeff Δ c)).2).add PosSemidef.one

theorem isSymm_list_sum {n R : Type*} [AddCommMonoid R] (L : List (Matrix n n R))
    (h : ∀ M ∈ L, M.IsSymm) : L.sum.IsSymm := by
  induction L with
  | nil => exact isSymm_zero
  | cons M L ih =>
    rw [List.sum_cons]
    exact (h M List.mem_cons_self).add (ih fun N hN => h N (List.mem_cons_of_mem _ hN))

theorem isSymm_sectorBlock {M : Matrix ClusterConf ClusterConf ℤ} (hM : IsBalanced M) (k : ℕ) :
    (sectorBlock k M).IsSymm := by
  ext i j
  exact hM.symm _ _

/-- The integer matrices are symmetric. -/
theorem integerBlock_isSymm (Δ : ℚ) (k : ℕ) : (r.integerBlock Δ k).IsSymm := by
  unfold integerBlock
  refine ((isSymm_one.smul _).add (isSymm_list_sum _ fun M hM => ?_)).add
    (isSymm_list_sum _ fun M hM => ?_)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hM
    exact (isSymm_sectorBlock (r.isBalanced_of_mem_activeTerms ht) k).smul _
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hM
    exact ((isSymm_sectorBlock (stationaryMatrix_isBalanced c.1 c.2) k).smul _).sub
      (isSymm_one.smul _)

/-! ## Positive definite matrices -/

/-- **The integer check at an end point.** When the integer matrices for `0, …, 6` occupied sites
pass the elimination, the matrix `M_a(Δ)` of the certificate is positive definite. -/
theorem clusterWitness_posDef {Δ : ℚ}
    (h : ∀ k ≤ 6, LowerSchurPositive (sectorDim k) (r.integerBlock Δ k)) :
    ((r.clusterWitness Δ).map (Rat.cast : ℚ → ℝ)).PosDef := by
  have hbalanced : IsBalanced ((r.clusterWitness Δ).map (Rat.cast : ℚ → ℝ)) := by
    rw [clusterWitness_map]
    exact witnessAt_isBalanced r _ _
  refine hbalanced.posDef fun k hk => ?_
  have h1 := (LowerSchurPositive.posDef (n := sectorDim k) (A := r.integerBlock Δ k) (h k hk)
    (r.integerBlock_isSymm Δ k)).add_posSemidef (r.integerBlock_le Δ k)
  rw [add_sub_cancel] at h1
  have h2 := h1.smul (α := ℝ) (a := ((2 : ℝ) ^ 51)⁻¹) (by positivity)
  rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h2

/-- The matrix is affine in the coupling and the scale of the cap. -/
theorem witnessAt_affine (Δ₁ Δ₂ σ₁ σ₂ a b : ℝ) (hab : a + b = 1) :
    r.witnessAt (a * Δ₁ + b * Δ₂) (a * σ₁ + b * σ₂)
      = a • r.witnessAt Δ₁ σ₁ + b • r.witnessAt Δ₂ σ₂ := by
  have heval : ∀ c : Coef, c.eval (a * Δ₁ + b * Δ₂) (a * σ₁ + b * σ₂)
      = a * c.eval Δ₁ σ₁ + b * c.eval Δ₂ σ₂ := by
    intro c
    simp only [Coef.eval]
    linear_combination (-(c.1 : ℝ)) * hab
  ext s t
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, witnessAt_apply, heval]
  have hlist : (r.localTerms.map fun c => (a * c.2.eval Δ₁ σ₁ + b * c.2.eval Δ₂ σ₂)
        * (c.1.matrix s t : ℝ)).sum
      = a * (r.localTerms.map fun c => c.2.eval Δ₁ σ₁ * (c.1.matrix s t : ℝ)).sum
        + b * (r.localTerms.map fun c => c.2.eval Δ₂ σ₂ * (c.1.matrix s t : ℝ)).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun c _ => by ring)
  have hstat : ∑ n : Fin 30, (r.stationaryNull n : ℝ) * ((stationaryMatrix n false s t : ℝ)
        + (a * Δ₁ + b * Δ₂) * (stationaryMatrix n true s t : ℝ))
      = a * ∑ n : Fin 30, (r.stationaryNull n : ℝ) * ((stationaryMatrix n false s t : ℝ)
          + Δ₁ * (stationaryMatrix n true s t : ℝ))
        + b * ∑ n : Fin 30, (r.stationaryNull n : ℝ) * ((stationaryMatrix n false s t : ℝ)
          + Δ₂ * (stationaryMatrix n true s t : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    linear_combination (-(r.stationaryNull n : ℝ) * (stationaryMatrix n false s t : ℝ)) * hab
  rw [hlist, hstat]
  ring

/-- **Positivity on the whole segment.** When the integer matrices pass the elimination at both
ends, the matrix `M_a(Δ)` is positive definite for every real `Δ` in the segment. For `Z` this is the
matrix with the line `secant` in the place of `√(2/Δ)`. -/
theorem clusterWitnessReal_posDef (h : r.PivotCheck) (hlt : r.lo < r.hi) {Δ : ℝ}
    (hlo : (r.lo : ℝ) ≤ Δ) (hhi : Δ ≤ r.hi) : (r.clusterWitnessReal Δ).PosDef := by
  have h1 := r.clusterWitness_posDef (Δ := r.lo) (h r.lo List.mem_cons_self)
  have h2 := r.clusterWitness_posDef (Δ := r.hi)
    (h r.hi (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [clusterWitness_map] at h1 h2
  have hpos : (0 : ℝ) < r.hi - r.lo := by
    rw [sub_pos]; exact_mod_cast hlt
  -- the point is a convex combination of the two ends
  set b : ℝ := (Δ - r.lo) / (r.hi - r.lo) with hb
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hpos.le
  have hb1 : b ≤ 1 := by rw [hb, div_le_one hpos]; linarith
  have hΔ : Δ = (1 - b) * r.lo + b * r.hi := by
    rw [hb]; field_simp; ring
  have hσ : r.secant Δ = (1 - b) * (capScale r.lo : ℝ) + b * (capScale r.hi : ℝ) := by
    rw [secant, ← hb]; ring
  have hM : r.clusterWitnessReal Δ
      = (1 - b) • r.witnessAt (r.lo : ℝ) (capScale r.lo : ℝ)
        + b • r.witnessAt (r.hi : ℝ) (capScale r.hi : ℝ) := by
    rw [clusterWitnessReal, hσ, ← witnessAt_affine r _ _ _ _ _ _ (by ring), ← hΔ]
  rw [hM]
  rcases hb0.eq_or_lt with hzero | hbpos
  · rw [← hzero, sub_zero, one_smul, zero_smul, add_zero]
    exact h1
  · exact PosDef.posSemidef_add (h1.posSemidef.smul (by linarith)) (h2.smul hbpos)

end SegmentRecord

end HoneycombXXZ
