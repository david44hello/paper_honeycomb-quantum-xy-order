-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripRoundingAuxList

/-!
# The bonds that meet the gate: norms and errors
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

namespace Rounding

/-- The first position of a list. -/
def firstOf (ps : List ℕ) : ℕ := (sortNat ps).headD 0

/-- The length of the window of a list. -/
def widthOf (ps : List ℕ) : ℕ := (sortNat ps).getLastD 0 + 1 - firstOf ps

/-- The positions of the four gate sites and of one more site in a strip. -/
def outerList (up : Bool) (u : BrickSite) : List ℕ :=
  sideSites 10 up ++ [(stripPosition 10 u).toNat]

/-! ### Finite checks for the sixteen bonds -/

theorem goodList_sides : ∀ up, GoodList (sideSites 10 up) 4 (firstOf (sideSites 10 up))
    (widthOf (sideSites 10 up)) := by decide +kernel

theorem goodList_outer : ∀ b ∈ incidentBonds, ∀ up, ∀ u ∈ outerEnd b up,
    0 ≤ stripPosition 10 u ∧
      GoodList (outerList up u) 5 (firstOf (outerList up u)) (widthOf (outerList up u)) := by
  decide +kernel

theorem incident_shape : ∀ b ∈ incidentBonds, ((b.1, b.2.1) : BrickSite) ≠ brickEnd b ∧
    ((outerEnd b false = [] ∧ outerEnd b true = []) ∨
      ((outerEnd b false).length = 1 ∧ outerEnd b true = []) ∨
      (outerEnd b false = [] ∧ (outerEnd b true).length = 1)) := by decide +kernel

theorem card_incidentBonds : incidentBonds.card = 16 := by decide +kernel

theorem card_bareBonds : (bareBonds 10).card = 44 := by decide +kernel

theorem gateSite_side : (∀ up i, decide (0 ≤ (gateSite (sideIndex up i)).2) = up ∧
    stripPosition 10 (gateSite (sideIndex up i)) = ((sideSites 10 up).getD i 0 : ℕ)) ∧
    ∀ up j, decide (0 ≤ (gateSite j).2) = up → ∃ i, sideIndex up i = j := by decide +kernel

theorem gateSite_injective : Function.Injective gateSite := by decide +kernel

theorem mem_outerEnd {b : BrickBond} {up : Bool} {u : BrickSite} : u ∈ outerEnd b up ↔
    (u = (b.1, b.2.1) ∨ u = brickEnd b) ∧ (∀ j, gateSite j ≠ u) ∧ decide (0 ≤ u.2) = up := by
  simp [outerEnd]

/-- The spins of the eight gate sites as the spins of the two sides. -/
def splitSides : (Fin 8 → Bool) ≃ (Fin 4 → Bool) × (Fin 4 → Bool) :=
  Equiv.ofBijective (fun s => (s ∘ sideIndex false, s ∘ sideIndex true)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun s t h => funext fun j => ?_, by simp⟩
    obtain ⟨i, hi⟩ := gateSite_side.2 _ j rfl
    generalize decide (0 ≤ (gateSite j).2) = up at hi
    subst hi
    cases up
    · exact congrFun (congrArg Prod.fst h) i
    · exact congrFun (congrArg Prod.snd h) i

theorem splitSides_apply (s : Fin 8 → Bool) :
    splitSides s = (s ∘ sideIndex false, s ∘ sideIndex true) := rfl

/-! ### The operators on the gate -/

/-- The product of the matrices `realPauli a` on the ends of the bond in the gate. -/
def pauliR (a : Axis) (b : BrickBond) : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ :=
  fun s t => (gateOperator a b s t : ℝ)

theorem pauliR_apply (a : Axis) (b : BrickBond) (s t : Fin 8 → Bool) : pauliR a b s t
    = ∏ j, siteFactor a (gateSite j = (b.1, b.2.1) ∨ gateSite j = brickEnd b) (s j) (t j) := by
  rw [pauliR, gateOperator]
  push_cast
  exact Finset.prod_congr rfl fun j _ => by unfold siteFactor; split_ifs <;> simp

theorem siteFactor_orthogonal (a : Axis) (p : Prop) [Decidable p] (x y : Bool) :
    ∑ c, siteFactor a p c x * siteFactor a p c y = if x = y then 1 else 0 := by
  by_cases hp : p <;> cases a <;> cases x <;> cases y <;> simp [siteFactor, hp, realPauli]

theorem opB_pauliR (a : Axis) (b : BrickBond) : OpB (pauliR a b) 1 := opB_of_isometry <| by
  ext s t
  rw [mul_apply]
  simp only [transpose_apply, pauliR_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun j c =>
    siteFactor a (gateSite j = (b.1, b.2.1) ∨ gateSite j = brickEnd b) c (s j)
      * siteFactor a (gateSite j = (b.1, b.2.1) ∨ gateSite j = brickEnd b) c (t j)]
  simp only [siteFactor_orthogonal]
  by_cases h : s = t
  · subst h; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- The operator of a bond after the gate `Q`. -/
def heis (a : Axis) (b : BrickBond) (Q : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ) :
    Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ := Qᵀ * pauliR a b * Q

theorem opB_heis {a : Axis} {b : BrickBond} {Q : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hQ : OpB Q c) : OpB (heis a b Q) (c ^ 2) := by
  refine ((hQ.transpose.mul (opB_pauliR a b) hc zero_le_one).mul hQ (by simpa using hc) hc).mono
    (le_of_eq (by ring))

theorem opB_heis_sub {a : Axis} {b : BrickBond} {Q R : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hR : OpB R 1) (hQR : OpB (Q - R) c) :
    OpB (heis a b Q - heis a b R) ((2 + c) * c) := by
  have hQ : OpB Q (1 + c) := by have := hR.add hQR; rwa [add_sub_cancel] at this
  have h1 : heis a b Q - heis a b R
      = (Q - R)ᵀ * pauliR a b * Q + Rᵀ * pauliR a b * (Q - R) := by
    simp only [heis, transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [h1]
  have h2 := (hQR.transpose.mul (opB_pauliR a b) hc zero_le_one).mul hQ (by simpa using hc)
    (by positivity)
  have h3 := (hR.transpose.mul (opB_pauliR a b) zero_le_one zero_le_one).mul hQR (by norm_num) hc
  exact (h2.add h3).mono (le_of_eq (by ring))

/-! ### The matrices of the two sides -/

theorem sum_snoc {R : Type*} [AddCommMonoid R] {n : ℕ} (f : (Fin (n + 1) → Bool) → R) :
    ∑ u, f u = ∑ a : Bool, ∑ u : Fin n → Bool, f (Fin.snoc (α := fun _ => Bool) u a) := by
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

theorem spinCode_snoc (s : Fin 4 → Bool) (p : Bool) :
    spinCode (Fin.snoc (α := fun _ => Bool) s p : Fin 5 → Bool) = spinCode s + if p then 16 else 0 := by
  rw [spinCode, Fin.sum_univ_castSucc, Fin.snoc_last]
  simp only [Fin.snoc_castSucc]
  simp [spinCode]

/-- The matrix of a fifth spin contracted with `realPauli a`. -/
def traceOuter (a : Axis) (R : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℝ) :
    Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℝ := fun s t =>
  ∑ p : Bool, ∑ q : Bool, R (Fin.snoc (α := fun _ => Bool) s p) (Fin.snoc (α := fun _ => Bool) t q)
    * (realPauli a q p : ℝ)

/-- Contraction with a signed permutation matrix does not grow the trace norm. -/
theorem trB_traceOuter (a : Axis) {R : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℝ} {c : ℝ}
    (hR : TrB R c) : TrB (traceOuter a R) c := fun C k hk hC => by
  let C5 : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℝ := fun S T =>
    C (Fin.init (α := fun _ => Bool) S) (Fin.init (α := fun _ => Bool) T)
      * (realPauli a (T (Fin.last 4)) (S (Fin.last 4)) : ℝ)
  have h1 : ip (traceOuter a R) C = ip R C5 := by
    simp only [ip, traceOuter]
    rw [sum_snoc (n := 4)]
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) Finset.sum_comm
    simp only [sum_snoc (fun T : Fin 5 → Bool => _), C5, Fin.init_snoc, Fin.snoc_last]
    simp only [Finset.sum_mul]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => ?_)
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => by ring
  have h2 : OpB C5 k := fun x y => by
    let half : ((Fin 5 → Bool) → ℝ) → Bool → (Fin 4 → Bool) → ℝ := fun z p s =>
      z (Fin.snoc (α := fun _ => Bool) s p)
    have hlen : ∀ z : (Fin 5 → Bool) → ℝ,
        len (half z false) ^ 2 + len (half z true) ^ 2 = len z ^ 2 := fun z => by
      rw [len_sq, len_sq, len_sq, dotProduct, dotProduct, dotProduct, sum_snoc (n := 4), Fintype.sum_bool,
        add_comm]
    have h3 : x ⬝ᵥ C5 *ᵥ y = ∑ p : Bool, ∑ q : Bool,
        (realPauli a q p : ℝ) * (half x p ⬝ᵥ C *ᵥ half y q) := by
      simp only [dotProduct, mulVec, C5]
      rw [sum_snoc (n := 4)]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [sum_snoc (fun T : Fin 5 → Bool => _), Fin.init_snoc, Fin.snoc_last, Finset.mul_sum]
      refine Finset.sum_comm.trans ?_
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun t _ => by ring
    have hx := hlen x
    have hy := hlen y
    have key : ∀ y₁ y₂ : ℝ, y₁ ^ 2 + y₂ ^ 2 ≤ len y ^ 2 →
        k * (len (half x false) * y₁) + k * (len (half x true) * y₂) ≤ k * (len x * len y) :=
      fun y₁ y₂ h => by
        have h4 := three_mul_le (a₁ := len (half x false)) (a₂ := len (half x true)) (a₃ := 0)
          (b₁ := y₁) (b₂ := y₂) (b₃ := 0) (len_nonneg x) (len_nonneg y) (by linarith) (by linarith)
        have h5 := mul_le_mul_of_nonneg_left h4 hk
        linarith
    have hC' := fun p q => hC (half x p) (half y q)
    rw [h3]
    simp only [Fintype.sum_bool]
    cases a
    · -- the matrix exchanges the two spin values
      simp only [realPauli, ite_true, ite_false, reduceCtorEq, Int.cast_zero, Int.cast_one, zero_mul,
        one_mul, zero_add, add_zero]
      refine (abs_add_le _ _).trans ?_
      have := key _ _ (by linarith : len (half y true) ^ 2 + len (half y false) ^ 2 ≤ _)
      linarith [hC' false true, hC' true false]
    · simp only [realPauli, ite_true, ite_false, reduceCtorEq, Int.cast_zero, Int.cast_one, zero_mul,
        one_mul, zero_add, add_zero, Int.cast_neg, Bool.false_eq_true, neg_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      have := key _ _ (by linarith : len (half y true) ^ 2 + len (half y false) ^ 2 ≤ _)
      linarith [hC' false true, hC' true false]
    · simp only [realPauli, ite_true, ite_false, reduceCtorEq, Int.cast_zero, Int.cast_one, zero_mul,
        one_mul, zero_add, add_zero, Int.cast_neg, Bool.false_eq_true, neg_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      have := key _ _ (by linarith : len (half y false) ^ 2 + len (half y true) ^ 2 ≤ _)
      linarith [hC' false false, hC' true true]
  rw [h1]
  exact hR C5 k hk h2

section Data

variable (D : StripInput 10)

/-- The exact matrix of one side. -/
def exactSide (a : Axis) (b : BrickBond) (up : Bool) : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℝ :=
  match outerEnd b up with
  | [] => exact D (sideSites 10 up) 4 (firstOf (sideSites 10 up)) (widthOf (sideSites 10 up))
  | u :: _ => traceOuter a
      (exact D (outerList up u) 5 (firstOf (outerList up u)) (widthOf (outerList up u)))

/-- The computed matrix of one side. -/
def sideR (a : Axis) (b : BrickBond) (up : Bool) : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℝ :=
  fun s t => (D.sideMatrix (by norm_num) a b up s t : ℝ) / 2 ^ 58

variable {D} {χ : ℕ} {β : ℝ}

theorem trB_exactSide (a : Axis) {b : BrickBond} (hb : b ∈ incidentBonds) (up : Bool) :
    TrB (exactSide D a b up) 1 := by
  unfold exactSide
  have h := goodList_outer b hb up
  generalize outerEnd b up = l at h
  cases l with
  | nil => exact trB_exact (goodList_sides up)
  | cons u l => exact trB_traceOuter a (trB_exact (h u List.mem_cons_self).2)

theorem sum_abs_pauli (a : Axis) : ∑ p : Bool, ∑ q : Bool, |realPauli a q p| = 2 := by
  cases a <;> decide +kernel

theorem entryBound_nonneg (hdim : ∀ i, D.dim i ≤ χ) (hb : ∀ i, D.gramBound i ≤ β) :
    0 ≤ entryBound χ β := by
  have hβ0 : 0 ≤ β := (gramBound_nonneg D 0).trans (hb 0)
  have := iterate_stepErr_nonneg (χ := χ) (β := β) (e := 0) (by positivity) hβ0 le_rfl 50
  unfold entryBound entryErr; positivity

theorem abs_sideR_sub_le (hdim : ∀ i, D.dim i ≤ χ) (hβ' : ∀ i, D.gramBound i ≤ β) (hβ : β ≤ 3)
    (a : Axis) {b : BrickBond} (hb : b ∈ incidentBonds) (up : Bool) (s t : Fin 4 → Bool) :
    |(sideR D a b up - exactSide D a b up) s t| ≤ 2 * entryBound χ β := by
  have h0 := entryBound_nonneg hdim hβ'
  rw [Matrix.sub_apply]
  unfold exactSide sideR StripInput.sideMatrix
  have h := goodList_outer b hb up
  generalize outerEnd b up = l at h
  cases l with
  | nil =>
    exact (abs_reduced_sub_le hdim hβ' hβ (goodList_sides up) s t).trans (by linarith)
  | cons u l =>
    have hg := (h u List.mem_cons_self).2
    simp only [traceOuter]
    have h1 : ((∑ p : Bool, ∑ q : Bool, D.reduced (by norm_num)
        (sideSites 10 up ++ [(stripPosition 10 u).toNat]) (spinCode s + if p then 16 else 0)
        (spinCode t + if q then 16 else 0) * realPauli a q p : ℤ) : ℝ) / 2 ^ 58
        - ∑ p : Bool, ∑ q : Bool, exact D (outerList up u) 5 (firstOf (outerList up u))
          (widthOf (outerList up u)) (Fin.snoc (α := fun _ => Bool) s p)
          (Fin.snoc (α := fun _ => Bool) t q) * (realPauli a q p : ℝ)
        = ∑ p : Bool, ∑ q : Bool, ((D.reduced (by norm_num) (outerList up u)
          (spinCode (Fin.snoc (α := fun _ => Bool) s p : Fin 5 → Bool))
          (spinCode (Fin.snoc (α := fun _ => Bool) t q : Fin 5 → Bool)) : ℝ) / 2 ^ 58
          - exact D (outerList up u) 5 (firstOf (outerList up u))
          (widthOf (outerList up u)) (Fin.snoc (α := fun _ => Bool) s p)
          (Fin.snoc (α := fun _ => Bool) t q)) * (realPauli a q p : ℝ) := by
      push_cast
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [spinCode_snoc, spinCode_snoc, outerList]
      ring
    rw [h1]
    calc _ ≤ ∑ p : Bool, ∑ q : Bool, entryBound χ β * |(realPauli a q p : ℝ)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_reduced_sub_le hdim hβ' hβ hg _ _) (abs_nonneg _)
      _ = entryBound χ β * 2 := by
          simp only [← Finset.mul_sum]
          congr 1
          exact_mod_cast sum_abs_pauli a
      _ = _ := by ring

/-- The error of a side in trace norm. -/
def sideBound (ε : ℝ) : ℝ := 32 * Real.sqrt 32 * ε

theorem trB_sideR_sub (hdim : ∀ i, D.dim i ≤ χ) (hβ' : ∀ i, D.gramBound i ≤ β) (hβ : β ≤ 3)
    (a : Axis) {b : BrickBond} (hb : b ∈ incidentBonds) (up : Bool) :
    TrB (sideR D a b up - exactSide D a b up) (sideBound (entryBound χ β)) := by
  have h0 := entryBound_nonneg hdim hβ'
  have hcard : ((Fintype.card (Fin 4 → Bool) : ℕ) : ℝ) = 16 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
  have h1 := frob_le_of_entry (d := 16) (by positivity) (abs_sideR_sub_le hdim hβ' hβ a hb up)
    hcard.le hcard.le
  refine (trB_frob _).mono ?_
  have h2 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h3 : 4 ≤ Real.sqrt 32 := by rw [← h2]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [hcard, h2, sideBound]
  have h4 := mul_le_mul_of_nonneg_right h3 h0
  linarith

/-- The error of the gate part for one bond and one axis. -/
def gateErr (γ ε : ℝ) : ℝ :=
  (2 + γ) * γ + (1 + γ) ^ 2 * (2 * sideBound ε + sideBound ε ^ 2)

variable (D) in
/-- The exact and the computed value of a bond that meets the gate, without the factor `-1/4`. -/
def gateForm (A B : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℝ)
    (H : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ) : ℝ :=
  ∑ s : Fin 8 → Bool, ∑ t : Fin 8 → Bool, A (s ∘ sideIndex false) (t ∘ sideIndex false)
    * B (s ∘ sideIndex true) (t ∘ sideIndex true) * H t s

theorem abs_gateForm_le {A B : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℝ}
    {H : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ} {x y k : ℝ} (hA : TrB A x) (hB : TrB B y)
    (hy : 0 ≤ y) (hk : 0 ≤ k) (hH : OpB H k) : |gateForm A B H| ≤ x * y * k :=
  hA.tensor hB hy splitSides hk hH.transpose

theorem gate_close {γ : ℝ} (hdim : ∀ i, D.dim i ≤ χ) (hβ' : ∀ i, D.gramBound i ≤ β) (hβ : β ≤ 3)
    (hγ : Real.sqrt (squareSum D.gateResidual) / 2 ^ 50 ≤ γ) (a : Axis) {b : BrickBond}
    (hb : b ∈ incidentBonds) :
    |gateForm (sideR D a b false) (sideR D a b true) (heis a b (proxyR D))
      - gateForm (exactSide D a b false) (exactSide D a b true) (heis a b (gateR D))|
      ≤ gateErr γ (entryBound χ β) := by
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
  have h0 := entryBound_nonneg hdim hβ'
  have hη : 0 ≤ sideBound (entryBound χ β) := by unfold sideBound; positivity
  set η := sideBound (entryBound χ β) with hηdef
  have hQ : OpB (gateR D) 1 := opB_of_isometry (cayley_orthogonal (skewR_transpose D))
  have hQ' : OpB (proxyR D - gateR D) γ := (opB_proxy_sub D).mono hγ
  have hP : OpB (proxyR D) (1 + γ) := by have := hQ.add hQ'; rwa [add_sub_cancel] at this
  have hH := opB_heis (a := a) (b := b) (by positivity) hP
  have hH' := opB_heis_sub (a := a) (b := b) hγ0 hQ hQ'
  have hA₀ := trB_exactSide (D := D) a hb false
  have hA₁ := trB_exactSide (D := D) a hb true
  have hE₀ := trB_sideR_sub hdim hβ' hβ a hb false
  have hE₁ := trB_sideR_sub hdim hβ' hβ a hb true
  set A₀ := exactSide D a b false
  set A₁ := exactSide D a b true
  set B₀ := sideR D a b false
  set B₁ := sideR D a b true
  have hsplit : gateForm B₀ B₁ (heis a b (proxyR D)) - gateForm A₀ A₁ (heis a b (gateR D))
      = gateForm A₀ A₁ (heis a b (proxyR D) - heis a b (gateR D))
        + (gateForm (B₀ - A₀) A₁ (heis a b (proxyR D)) + gateForm A₀ (B₁ - A₁) (heis a b (proxyR D))
          + gateForm (B₀ - A₀) (B₁ - A₁) (heis a b (proxyR D))) := by
    simp only [gateForm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Matrix.sub_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 := abs_gateForm_le hA₀ hA₁ zero_le_one (by positivity) hH'
  have h2 := abs_gateForm_le hE₀ hA₁ zero_le_one (by positivity) hH
  have h3 := abs_gateForm_le hA₀ hE₁ hη (by positivity) hH
  have h4 := abs_gateForm_le hE₀ hE₁ hη (by positivity) hH
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add h1 ((abs_add_three _ _ _).trans
    (add_le_add_three h2 h3 h4))).trans (le_of_eq ?_))
  rw [gateErr, ← hηdef]; ring

/-- The integer sum of the program in terms of the real matrices. -/
theorem gateSum_eq (a : Axis) (b : BrickBond) :
    (D.gateSum (by norm_num) a b : ℝ) = (2 ^ 58) ^ 2 * (2 ^ 25) ^ 2
      * gateForm (sideR D a b false) (sideR D a b true) (heis a b (proxyR D)) := by
  have h1 : ∀ s t, ((D.proxyᵀ * gateOperator a b * D.proxy) t s : ℝ)
      = (2 ^ 25) ^ 2 * heis a b (proxyR D) t s := fun s t => by
    simp only [heis, mul_apply, transpose_apply, pauliR, proxyR]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by field_simp
  rw [StripInput.gateSum, gateForm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h1, sideR, sideR]
  field_simp

end Data

end Rounding

end HoneycombXXZ
