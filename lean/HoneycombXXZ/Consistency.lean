-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Cluster
public import HoneycombXXZ.Circuits
public import HoneycombXXZ.Caps
public import HoneycombXXZ.StripInteger

/-!
# Small instances of the named computer checks

The named checks are statements about explicit numbers. For each pattern of a check this file proves
one small instance, so that none of the patterns is contradictory in itself: the circuit without
layers, the caps with the weight zero, and the strip data of the product state `|00…0⟩` with bond
dimension one.
-/

@[expose] public section

open scoped Matrix
open Matrix MeasureTheory

noncomputable section

namespace HoneycombXXZ

private lemma spin_apply_of {V : Type*} (a : Axis) (u : V) {s t : V → Bool}
    (h : ∀ v, v ≠ u → s v = t v) :
    spin a u s t = spinMatrix a (s u) (t u) :=
  embed_apply_of (fun _ : Unit => u) (fun s' t' => spinMatrix a (s' ()) (t' ()))
    (fun v hv => h v fun hvu => hv ⟨(), hvu.symm⟩)

private lemma spin_apply_of_not {V : Type*} (a : Axis) (u : V) {s t : V → Bool}
    (h : ∃ v, v ≠ u ∧ s v ≠ t v) :
    spin a u s t = 0 :=
  embed_apply_of_not (fun _ : Unit => u) (fun s' t' => spinMatrix a (s' ()) (t' ()))
    fun hall =>
      h.elim fun v ⟨hvu, hst⟩ => hst (hall v fun ⟨_, heq⟩ => hvu heq.symm)

private lemma spin_mul_spin_false {V : Type*} [Fintype V] [DecidableEq V] (a : Axis)
    {u v : V} (huv : u ≠ v) :
    (spin a u * spin a v) (fun _ => false) (fun _ => false) =
      spinMatrix a false false * spinMatrix a false false := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (fun _ : V => false)]
  · have h1 : spin a u (fun _ => false) (fun _ => false) = spinMatrix a false false :=
      spin_apply_of a u fun _ _ => rfl
    have h2 : spin a v (fun _ => false) (fun _ => false) = spinMatrix a false false :=
      spin_apply_of a v fun _ _ => rfl
    exact congr (congrArg (fun x y : ℂ => x * y) h1) h2
  · intro r hr
    have hex : ∃ w : V, r w ≠ false := by
      by_contra h
      apply hr
      funext w
      by_contra hw
      exact h ⟨w, hw⟩
    obtain ⟨w, hw⟩ := hex
    by_cases hwu : w = u
    · have h0 : spin a v r (fun _ => false) = 0 :=
        spin_apply_of_not a v ⟨w, by rw [hwu]; exact huv, hw⟩
      exact (congrArg (fun y : ℂ => spin a u (fun _ => false) r * y) h0).trans (mul_zero _)
    · have h0 : spin a u (fun _ => false) r = 0 :=
        spin_apply_of_not a u ⟨w, hwu, Ne.symm hw⟩
      exact (congrArg (fun x : ℂ => x * spin a v r (fun _ => false)) h0).trans (zero_mul _)

private lemma circuitBond_nil (a : Axis) (c : Cell) (α : Fin 3) :
    circuitBond [] a c α = spinMatrix a false false * spinMatrix a false false := by
  simp only [circuitBond, List.reverse_nil, circuitExpect]
  exact spin_mul_spin_false a (by simp)

/-- The product state: the circuit without layers has the classical energy `-(3/8) Δ`. -/
theorem circuitCheck_nil : CircuitCheck .Z [] 0 (-(3 / 8)) := by
  have hX : ∀ c α, circuitBond [] .X c α = 0 := by
    intro c α
    simp [circuitBond_nil, spinMatrix]
  have hY : ∀ c α, circuitBond [] .Y c α = 0 := by
    intro c α
    simp [circuitBond_nil, spinMatrix]
  have hZ : ∀ c α, circuitBond [] .Z c α = 1 / 4 := by
    intro c α
    have h : spinMatrix .Z false false = 1 / 2 := by simp [spinMatrix]
    rw [circuitBond_nil, h]
    norm_num
  refine ⟨?_, ?_⟩
  · simp [circuitComponent, hX, hY]
  · simp only [circuitComponent, hZ]
    norm_num

/-- The cap with the weight zero: all integrals vanish. -/
def zeroCap : CapData := ⟨fun _ => 0, 0, 1, 0⟩

theorem bandIntegral_zeroCap (F : ℝ → ℝ) : zeroCap.bandIntegral F = 0 := by
  simp [CapData.bandIntegral, CapData.bandWeight, zeroCap]

theorem planeCheck_zeroCap : zeroCap.PlaneCheck (fun _ => 0) (fun _ => 0) := by
  intro i
  fin_cases i <;> simp [bandIntegral_zeroCap]

theorem axisCheck_zeroCap : zeroCap.AxisCheck (fun _ => 0) (fun _ => 0) := by
  intro i
  fin_cases i <;> simp [bandIntegral_zeroCap]

/-- The strip data of the product state `|00…0⟩`, with bond dimension one and the identity gate. -/
def productInput (W : ℕ) : StripInput W where
  dim _ := 1
  label _ _ := 0
  tensor _ s _ _ := if s then 0 else 2 ^ 58
  weight _ _ := 2 ^ 58
  skew := 0
  proxy := Matrix.diagonal fun _ => 2 ^ 25
  weight_nonneg _ _ := by positivity
  weight_sum _ := by simp
  skew_transpose := by simp

section ProductInput

private lemma roundGrid_zero : roundGrid 0 = 0 := by
  unfold roundGrid
  norm_num

private lemma roundGrid_unit_sq : roundGrid ((2 ^ 58 : ℤ) * 2 ^ 58) = 2 ^ 58 := by
  unfold roundGrid
  norm_num

private lemma roundMul_apply_unique {l m n : Type*} [Fintype m] [Unique m]
    (A : Matrix l m ℤ) (B : Matrix m n ℤ) (i : l) (j : n) :
    roundMul A B i j = roundGrid (A i default * B default j) := by
  simp [roundMul, Fintype.sum_unique]

private lemma squareSum_zero {m n : Type*} [Fintype m] [Fintype n] :
    squareSum (0 : Matrix m n ℤ) = 0 := by
  simp [squareSum]

private lemma productInput_dim (W : ℕ) (i : Fin (2 * W)) :
    (productInput W).dim i = 1 := rfl

private lemma productInput_tensor_false (W : ℕ) (i : Fin (2 * W))
    (x : Fin ((productInput W).dim i)) (y : Fin ((productInput W).dim (nextSite i))) :
    (productInput W).tensor i false x y = (2 ^ 58 : ℤ) := rfl

private lemma productInput_tensor_true (W : ℕ) (i : Fin (2 * W))
    (x : Fin ((productInput W).dim i)) (y : Fin ((productInput W).dim (nextSite i))) :
    (productInput W).tensor i true x y = 0 := rfl

private lemma productInput_weight (W : ℕ) (i : Fin (2 * W))
    (x : Fin ((productInput W).dim i)) :
    (productInput W).weight i x = (2 ^ 58 : ℤ) := rfl

private lemma productInput_skew (W : ℕ) :
    (productInput W).skew = 0 := rfl

private lemma productInput_proxy (W : ℕ) :
    (productInput W).proxy = Matrix.diagonal fun _ => (2 ^ 25 : ℤ) := rfl

local instance productInput_dim_unique (W : ℕ) (i : Fin (2 * W)) :
    Unique (Fin ((productInput W).dim i)) :=
  inferInstanceAs (Unique (Fin 1))

private lemma productInput_gramResidual (W : ℕ) (i : Fin (2 * W)) :
    (productInput W).gramResidual i = 0 := by
  ext x y
  obtain rfl : x = y := Subsingleton.elim x y
  simp only [StripInput.gramResidual,
    Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
    roundMul_apply_unique, Matrix.transpose_apply, Matrix.diagonal_apply_eq,
    productInput_tensor_false, productInput_tensor_true,
    roundGrid_unit_sq, mul_zero, roundGrid_zero, add_zero, sub_self]

private lemma productInput_transferResidual (W : ℕ) (i : Fin (2 * W)) :
    (productInput W).transferResidual i = 0 := by
  ext x y
  obtain rfl : x = y := Subsingleton.elim x y
  simp only [StripInput.transferResidual, StripInput.push,
    Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
    roundMul_apply_unique, Matrix.transpose_apply, Matrix.diagonal_apply_eq,
    productInput_tensor_false, productInput_tensor_true, productInput_weight,
    roundGrid_unit_sq, zero_mul, mul_zero, roundGrid_zero, add_zero, sub_self]

private lemma productInput_gateResidual (W : ℕ) :
    (productInput W).gateResidual = 0 := by
  rw [StripInput.gateResidual, productInput_skew, productInput_proxy, add_zero, sub_zero,
    Matrix.diagonal_mul_diagonal]
  ext s t
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs
  · exact sub_self _
  · simp only [mul_zero, sub_self]

private lemma productInput_gramBound (W : ℕ) (i : Fin (2 * W)) :
    (productInput W).gramBound i = 1 / (2 : ℝ) ^ 58 := by
  rw [StripInput.gramBound, productInput_gramResidual, squareSum_zero, productInput_dim]
  simp only [Int.cast_zero, Real.sqrt_zero, zero_add, Nat.cast_one]

private lemma productInput_transferBound (W : ℕ) (i : Fin (2 * W)) :
    (productInput W).transferBound 1 i = 6 / (2 : ℝ) ^ 58 := by
  rw [StripInput.transferBound, productInput_transferResidual, squareSum_zero,
    productInput_dim, productInput_gramBound]
  simp only [Int.cast_zero, Real.sqrt_zero, zero_add, Nat.cast_one, mul_one, Real.sqrt_one]
  set u : ℝ := (2 : ℝ) ^ 58
  ring

end ProductInput

/-- The strip data of the product state pass the check, with the energies that the program would
print for them. -/
theorem stripCheck_productInput :
    StripCheck 10 (by norm_num) 1 (1 / 2 ^ 58) (120 / 2 ^ 58) 0
      ((productInput 10).energy (by norm_num)) := by
  refine ⟨productInput 10, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · intro i
    rw [productInput_dim]
  · intro i
    rw [productInput_gramBound]
    push_cast
    set u : ℝ := (2 : ℝ) ^ 58
    exact le_of_eq (by ring)
  · simp only [productInput_transferBound, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    set u : ℝ := (2 : ℝ) ^ 58
    exact le_of_eq (by ring)
  · rw [productInput_gateResidual, squareSum_zero]
    simp only [Int.cast_zero, Real.sqrt_zero, zero_div, Rat.cast_zero]
    exact le_rfl

/-- The elimination accepts a small matrix. -/
theorem lowerSchurPositive_example : LowerSchurPositive 2 !![3, 1; 1, 3] := by
  refine ⟨by norm_num, ?_, trivial⟩
  have h : ⌈((1 * 1 : ℤ) : ℚ) / ((3 : ℤ) : ℚ)⌉ = 1 := by
    rw [Int.ceil_eq_iff]
    norm_num
  change (0 : ℤ) < 3 - ⌈((1 * 1 : ℤ) : ℚ) / ((3 : ℤ) : ℚ)⌉ - (if (0 : Fin 1) = 0 then ((1 : ℕ) : ℤ) else 0)
  rw [h]
  norm_num

end HoneycombXXZ
