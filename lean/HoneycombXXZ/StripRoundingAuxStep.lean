-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripRoundingAuxNorm
public import HoneycombXXZ.StripInteger

/-!
# One step of the contraction: exact channel, unpatched map, rounded products
-/

@[expose] public section

open scoped Matrix
open Matrix

noncomputable section

namespace HoneycombXXZ

namespace Rounding

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The real data of one site: two matrices, the bound of the Gram defect, and the reset vector. -/
structure SiteData (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] where
  /-- the tensor for each of the two spin values -/
  T : Bool → Matrix m n ℝ
  /-- the bound of the Gram defect -/
  b : ℝ
  /-- the reset vector -/
  r : n → ℝ
  b_nonneg : 0 ≤ b
  r_unit : r ⬝ᵥ r = 1
  gram_le : ∀ x : m → ℝ,
    |x ⬝ᵥ (T false * (T false)ᵀ + T true * (T true)ᵀ - 1) *ᵥ x| ≤ b * (x ⬝ᵥ x)

/-- What happens to the spin of a site: its row and column value are fixed, or it is traced out. -/
inductive Mode
  | keep (s t : Bool)
  | skip

/-- The exchange of rows and columns. -/
def Mode.swap : Mode → Mode
  | .keep s t => .keep t s
  | .skip => .skip

namespace SiteData

variable (V : SiteData m n)

/-- The normalization `a = 1 / (1 + b)`. -/
def a : ℝ := 1 / (1 + V.b)

/-- The Gram matrix. -/
def G : Matrix m m ℝ := V.T false * (V.T false)ᵀ + V.T true * (V.T true)ᵀ

/-- The defect operator `1 - a G`. -/
def D : Matrix m m ℝ := 1 - V.a • V.G

theorem a_pos : 0 < V.a := by have := V.b_nonneg; unfold a; positivity

theorem a_mul : V.a * (1 + V.b) = 1 := by
  have := V.b_nonneg; unfold a; field_simp

theorem D_transpose : V.Dᵀ = V.D := by
  simp [D, G, transpose_sub, transpose_add, transpose_mul]

theorem dot_G (x : m → ℝ) :
    x ⬝ᵥ V.G *ᵥ x = len ((V.T false)ᵀ *ᵥ x) ^ 2 + len ((V.T true)ᵀ *ᵥ x) ^ 2 := by
  have h : ∀ A : Matrix m n ℝ, x ⬝ᵥ (A * Aᵀ) *ᵥ x = len (Aᵀ *ᵥ x) ^ 2 := fun A => by
    rw [len_sq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [G, add_mulVec, dotProduct_add, h, h]

theorem gram_bounds (x : m → ℝ) :
    (1 - V.b) * len x ^ 2 ≤ x ⬝ᵥ V.G *ᵥ x ∧ x ⬝ᵥ V.G *ᵥ x ≤ (1 + V.b) * len x ^ 2 := by
  have h := V.gram_le x
  have h1 : x ⬝ᵥ (V.T false * (V.T false)ᵀ + V.T true * (V.T true)ᵀ - 1) *ᵥ x
      = x ⬝ᵥ V.G *ᵥ x - len x ^ 2 := by
    rw [sub_mulVec, dotProduct_sub, one_mulVec, len_sq]; rfl
  rw [h1, ← len_sq, abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem dot_D (x : m → ℝ) : x ⬝ᵥ V.D *ᵥ x = len x ^ 2 - V.a * (x ⬝ᵥ V.G *ᵥ x) := by
  rw [D, sub_mulVec, dotProduct_sub, one_mulVec, len_sq, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem D_posSemidef : V.D.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, D_transpose]
  · rw [star_trivial, dot_D]
    have h1 := mul_le_mul_of_nonneg_left (V.gram_bounds x).2 V.a_pos.le
    rw [← mul_assoc, V.a_mul, one_mul] at h1
    linarith

omit [DecidableEq m] in
theorem dot_root {k : ℕ} (E : Matrix (Fin k) m ℝ) (x y : m → ℝ) :
    x ⬝ᵥ (Eᵀ * E) *ᵥ y = (E *ᵥ x) ⬝ᵥ (E *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The defect operator has a root, and the lengths add up. -/
theorem exists_defect_root : ∃ (k : ℕ) (E : Matrix (Fin k) m ℝ), V.D = Eᵀ * E ∧
    ∀ x : m → ℝ, V.a * (len ((V.T false)ᵀ *ᵥ x) ^ 2 + len ((V.T true)ᵀ *ᵥ x) ^ 2)
      + len (E *ᵥ x) ^ 2 = len x ^ 2 := by
  obtain ⟨k, E, hE⟩ := exists_root V.D_posSemidef
  refine ⟨k, E, hE, fun x => ?_⟩
  have h1 : len (E *ᵥ x) ^ 2 = x ⬝ᵥ V.D *ᵥ x := by
    rw [hE, dot_root, len_sq]
  rw [h1, dot_D, dot_G]; ring

/-- `‖1 - a G‖ ≤ 2 b`. -/
theorem opB_D : OpB V.D (2 * V.b) := fun x y => by
  obtain ⟨k, E, hE, hlen⟩ := V.exists_defect_root
  have hb := V.b_nonneg
  have h : ∀ z : m → ℝ, len (E *ᵥ z) ^ 2 ≤ 2 * V.b * len z ^ 2 := fun z => by
    have h1 := hlen z
    rw [← dot_G] at h1
    have h2 := mul_le_mul_of_nonneg_left (V.gram_bounds z).1 V.a_pos.le
    have h3 : V.a * (1 - V.b) = 1 - 2 * V.b * V.a := by linear_combination V.a_mul
    have h4 : V.a ≤ 1 := by
      have := V.a_mul; nlinarith [V.a_pos]
    have h5 : 2 * V.b * V.a * len z ^ 2 ≤ 2 * V.b * 1 * len z ^ 2 := by gcongr
    nlinarith
  rw [hE, dot_root]
  refine (abs_dot_le _ _).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by have := len_mul_nonneg x y; positivity)).2
  calc _ = len (E *ᵥ x) ^ 2 * len (E *ᵥ y) ^ 2 := by ring
    _ ≤ (2 * V.b * len x ^ 2) * (2 * V.b * len y ^ 2) :=
        mul_le_mul (h x) (h y) (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- `‖Tₛ‖ ≤ 2` if `b ≤ 3`. -/
theorem opB_T (hb : V.b ≤ 3) (s : Bool) : OpB (V.T s) 2 := by
  have h : OpB (V.T s)ᵀ 2 := opB_of_len fun x => by
    have h1 := (V.gram_bounds x).2
    rw [dot_G] at h1
    have h2 : len ((V.T s)ᵀ *ᵥ x) ^ 2 ≤ (2 * len x) ^ 2 := by
      cases s <;> nlinarith [sq_nonneg (len ((V.T false)ᵀ *ᵥ x)), sq_nonneg (len ((V.T true)ᵀ *ᵥ x)),
        sq_nonneg (len x)]
    exact (abs_le_of_sq_le_sq' h2 (by have := len_nonneg x; positivity)).2
  simpa using h.transpose

/-! ### The two maps and their adjoints -/

/-- The block of the prepared state with the spin values `s` and `t`. -/
def blk (s t : Bool) (X : Matrix m m ℝ) : Matrix n n ℝ :=
  V.a • ((V.T s)ᵀ * X * V.T t) + (if s = false ∧ t = false then ip V.D X else 0) • vecMulVec V.r V.r

/-- The adjoint of `blk`. -/
def bk (s t : Bool) (Y : Matrix n n ℝ) : Matrix m m ℝ :=
  V.a • (V.T s * Y * (V.T t)ᵀ) + (if s = false ∧ t = false then V.r ⬝ᵥ Y *ᵥ V.r else 0) • V.D

/-- One exact step from left to right. -/
def fwd : Mode → Matrix m m ℝ → Matrix n n ℝ
  | .keep s t, X => V.blk s t X
  | .skip, X => V.blk false false X + V.blk true true X

/-- One exact step from right to left. -/
def bwd : Mode → Matrix n n ℝ → Matrix m m ℝ
  | .keep s t, Y => V.bk s t Y
  | .skip, Y => V.bk false false Y + V.bk true true Y

/-- The step without normalization and reset, from left to right. -/
def fwdT : Mode → Matrix m m ℝ → Matrix n n ℝ
  | .keep s t, X => (V.T s)ᵀ * X * V.T t
  | .skip, X => (V.T false)ᵀ * X * V.T false + (V.T true)ᵀ * X * V.T true

/-- The step without normalization and reset, from right to left. -/
def bwdT : Mode → Matrix n n ℝ → Matrix m m ℝ
  | .keep s t, Y => V.T s * Y * (V.T t)ᵀ
  | .skip, Y => V.T false * Y * (V.T false)ᵀ + V.T true * Y * (V.T true)ᵀ

omit [Fintype l] [DecidableEq n] in
theorem ip_vecMulVec (r : n → ℝ) (Y : Matrix n n ℝ) : ip (vecMulVec r r) Y = r ⬝ᵥ Y *ᵥ r := by
  simp only [ip, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ip_blk (s t : Bool) (X : Matrix m m ℝ) (Y : Matrix n n ℝ) :
    ip (V.blk s t X) Y = ip X (V.bk s t Y) := by
  rw [blk, bk, add_ip, ip_add, smul_ip, ip_smul, smul_ip, ip_smul, ip_mul_mul, transpose_transpose,
    ip_vecMulVec, ip_comm X V.D]
  split_ifs <;> ring

theorem ip_fwd (μ : Mode) (X : Matrix m m ℝ) (Y : Matrix n n ℝ) :
    ip (V.fwd μ X) Y = ip X (V.bwd μ Y) := by
  cases μ with
  | keep s t => exact V.ip_blk s t X Y
  | skip => simp only [fwd, bwd, add_ip, ip_add, ip_blk]

theorem ip_fwdT (μ : Mode) (X : Matrix m m ℝ) (Y : Matrix n n ℝ) :
    ip (V.fwdT μ X) Y = ip X (V.bwdT μ Y) := by
  cases μ with
  | keep s t => simp only [fwdT, bwdT, ip_mul_mul, transpose_transpose]
  | skip => simp only [fwdT, bwdT, add_ip, ip_add, ip_mul_mul, transpose_transpose]

theorem blk_transpose (s t : Bool) (X : Matrix m m ℝ) : (V.blk s t X)ᵀ = V.blk t s Xᵀ := by
  have h : ip V.D Xᵀ = ip V.D X := by rw [← ip_transpose, transpose_transpose, D_transpose]
  rw [blk, blk, transpose_add, transpose_smul, transpose_smul, transpose_mul, transpose_mul,
    transpose_transpose, transpose_vecMulVec, h, Matrix.mul_assoc]
  simp only [and_comm]

theorem fwd_transpose (μ : Mode) (X : Matrix m m ℝ) : (V.fwd μ X)ᵀ = V.fwd μ.swap Xᵀ := by
  cases μ with
  | keep s t => exact V.blk_transpose s t X
  | skip => simp only [fwd, Mode.swap, transpose_add, blk_transpose]

theorem bk_transpose (s t : Bool) (Y : Matrix n n ℝ) : (V.bk s t Y)ᵀ = V.bk t s Yᵀ := by
  have h : V.r ⬝ᵥ Yᵀ *ᵥ V.r = V.r ⬝ᵥ Y *ᵥ V.r := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [bk, bk, transpose_add, transpose_smul, transpose_smul, transpose_mul, transpose_mul,
    transpose_transpose, D_transpose, h, Matrix.mul_assoc]
  simp only [and_comm]

theorem bwd_transpose (μ : Mode) (Y : Matrix n n ℝ) : (V.bwd μ Y)ᵀ = V.bwd μ.swap Yᵀ := by
  cases μ with
  | keep s t => exact V.bk_transpose s t Y
  | skip => simp only [bwd, Mode.swap, transpose_add, bk_transpose]

theorem bk_sub (s t : Bool) (Y Z : Matrix n n ℝ) : V.bk s t (Y - Z) = V.bk s t Y - V.bk s t Z := by
  simp only [bk, Matrix.mul_sub, Matrix.sub_mul, smul_sub, sub_mulVec, dotProduct_sub]
  split_ifs
  · rw [sub_smul]; abel
  · simp

theorem bwd_sub (μ : Mode) (Y Z : Matrix n n ℝ) : V.bwd μ (Y - Z) = V.bwd μ Y - V.bwd μ Z := by
  cases μ with
  | keep s t => exact V.bk_sub s t Y Z
  | skip => simp only [bwd, bk_sub]; abel

/-! ### Norms of the adjoint maps -/

theorem abs_dot_mul_mul {A B : Matrix m n ℝ} {Y : Matrix n n ℝ} {k : ℝ} (hY : OpB Y k)
    (x y : m → ℝ) : |x ⬝ᵥ (A * Y * Bᵀ) *ᵥ y| ≤ k * (len (Aᵀ *ᵥ x) * len (Bᵀ *ᵥ y)) := by
  have h : x ⬝ᵥ (A * Y * Bᵀ) *ᵥ y = (Aᵀ *ᵥ x) ⬝ᵥ Y *ᵥ (Bᵀ *ᵥ y) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [h]; exact hY _ _

theorem abs_reset_le {Y : Matrix n n ℝ} {k : ℝ} (hY : OpB Y k) : |V.r ⬝ᵥ Y *ᵥ V.r| ≤ k := by
  have h := hY V.r V.r
  rwa [← sq, len_sq, V.r_unit, mul_one] at h

/-- The unnormalized step backwards grows norms at most by the factor `1 + b`. -/
theorem opB_bwdT {Y : Matrix n n ℝ} {k : ℝ} (hk : 0 ≤ k) (hY : OpB Y k) (μ : Mode) :
    OpB (V.bwdT μ Y) ((1 + V.b) * k) := fun x y => by
  have hb := V.b_nonneg
  have hx := (V.gram_bounds x).2
  have hy := (V.gram_bounds y).2
  rw [dot_G] at hx hy
  have hs : Real.sqrt (1 + V.b) ^ 2 = 1 + V.b := Real.sq_sqrt (by positivity)
  have hx0 := len_nonneg x
  have hy0 := len_nonneg y
  -- the sum over the two spins by Cauchy-Schwarz
  have key : ∀ p₁ p₂ q₁ q₂ : ℝ, p₁ ^ 2 + p₂ ^ 2 ≤ (1 + V.b) * len x ^ 2 →
      q₁ ^ 2 + q₂ ^ 2 ≤ (1 + V.b) * len y ^ 2 → k * (p₁ * q₁) + k * (p₂ * q₂)
        ≤ (1 + V.b) * k * (len x * len y) := fun p₁ p₂ q₁ q₂ h1 h2 => by
    have h3 := three_mul_le (a₁ := p₁) (a₂ := p₂) (a₃ := 0) (b₁ := q₁) (b₂ := q₂) (b₃ := 0)
      (A := Real.sqrt (1 + V.b) * len x) (B := Real.sqrt (1 + V.b) * len y) (by positivity)
      (by positivity) (by rw [mul_pow, hs]; linarith) (by rw [mul_pow, hs]; linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 hk
    calc _ = k * (p₁ * q₁ + p₂ * q₂ + 0 * 0) := by ring
      _ ≤ _ := h4
      _ = Real.sqrt (1 + V.b) ^ 2 * k * (len x * len y) := by ring
      _ = _ := by rw [hs]
  cases μ with
  | keep s t =>
    refine (abs_dot_mul_mul hY x y).trans ?_
    have h1 := key (len ((V.T s)ᵀ *ᵥ x)) 0 (len ((V.T t)ᵀ *ᵥ y)) 0
      (by cases s <;> nlinarith [sq_nonneg (len ((V.T false)ᵀ *ᵥ x)),
            sq_nonneg (len ((V.T true)ᵀ *ᵥ x))])
      (by cases t <;> nlinarith [sq_nonneg (len ((V.T false)ᵀ *ᵥ y)),
            sq_nonneg (len ((V.T true)ᵀ *ᵥ y))])
    linarith
  | skip =>
    simp only [bwdT, add_mulVec, dotProduct_add]
    refine (abs_add_le _ _).trans ?_
    exact (add_le_add (abs_dot_mul_mul hY x y) (abs_dot_mul_mul hY x y)).trans (key _ _ _ _ hx hy)

/-- The exact step backwards does not grow norms. -/
theorem opB_bwd {Y : Matrix n n ℝ} {k : ℝ} (hk : 0 ≤ k) (hY : OpB Y k) (μ : Mode) :
    OpB (V.bwd μ Y) k := fun x y => by
  obtain ⟨j, E, hE, hlen⟩ := V.exists_defect_root
  have hx0 := len_nonneg x
  have hy0 := len_nonneg y
  have ha := V.a_pos.le
  have hs : Real.sqrt V.a ^ 2 = V.a := Real.sq_sqrt ha
  have key : ∀ p₁ p₂ q₁ q₂ : ℝ, V.a * (p₁ ^ 2 + p₂ ^ 2) + len (E *ᵥ x) ^ 2 ≤ len x ^ 2 →
      V.a * (q₁ ^ 2 + q₂ ^ 2) + len (E *ᵥ y) ^ 2 ≤ len y ^ 2 →
      V.a * (k * (p₁ * q₁)) + V.a * (k * (p₂ * q₂)) + k * (len (E *ᵥ x) * len (E *ᵥ y))
        ≤ k * (len x * len y) := fun p₁ p₂ q₁ q₂ h1 h2 => by
    have h3 := three_mul_le (a₁ := Real.sqrt V.a * p₁) (a₂ := Real.sqrt V.a * p₂)
      (a₃ := len (E *ᵥ x)) (b₁ := Real.sqrt V.a * q₁) (b₂ := Real.sqrt V.a * q₂)
      (b₃ := len (E *ᵥ y)) hx0 hy0 (by rw [mul_pow, mul_pow, hs]; linarith)
      (by rw [mul_pow, mul_pow, hs]; linarith)
    calc _ = k * (Real.sqrt V.a ^ 2 * (p₁ * q₁) + Real.sqrt V.a ^ 2 * (p₂ * q₂)
            + len (E *ᵥ x) * len (E *ᵥ y)) := by rw [hs]; ring
      _ = k * (Real.sqrt V.a * p₁ * (Real.sqrt V.a * q₁) + Real.sqrt V.a * p₂ * (Real.sqrt V.a * q₂)
            + len (E *ᵥ x) * len (E *ᵥ y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hk
  have hD : |x ⬝ᵥ V.D *ᵥ y| ≤ len (E *ᵥ x) * len (E *ᵥ y) := by
    rw [hE, dot_root]; exact abs_dot_le _ _
  have hDn := len_mul_nonneg (E *ᵥ x) (E *ᵥ y)
  -- one block
  have hbk : ∀ s t, |x ⬝ᵥ V.bk s t Y *ᵥ y|
      ≤ V.a * (k * (len ((V.T s)ᵀ *ᵥ x) * len ((V.T t)ᵀ *ᵥ y)))
        + if s = false ∧ t = false then k * (len (E *ᵥ x) * len (E *ᵥ y)) else 0 := fun s t => by
    rw [bk, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (abs_dot_mul_mul hY x y) ha
    · split_ifs
      · rw [abs_mul]; exact mul_le_mul (V.abs_reset_le hY) hD (abs_nonneg _) hk
      · simp
  have hx := hlen x
  have hy := hlen y
  cases μ with
  | keep s t =>
    refine (hbk s t).trans ?_
    have h1 : ∀ (z : m → ℝ) (u : Bool), V.a * (len ((V.T u)ᵀ *ᵥ z) ^ 2 + 0 ^ 2)
        + len (E *ᵥ z) ^ 2 ≤ len z ^ 2 := fun z u => by
      rw [← hlen z]
      have h2 := mul_nonneg ha (sq_nonneg (len ((V.T false)ᵀ *ᵥ z)))
      have h3 := mul_nonneg ha (sq_nonneg (len ((V.T true)ᵀ *ᵥ z)))
      cases u <;> linarith
    have h2 := key _ 0 _ 0 (h1 x s) (h1 y t)
    have h3 : (if s = false ∧ t = false then k * (len (E *ᵥ x) * len (E *ᵥ y)) else 0)
        ≤ k * (len (E *ᵥ x) * len (E *ᵥ y)) := by
      split_ifs
      · exact le_rfl
      · positivity
    linarith
  | skip =>
    simp only [bwd, add_mulVec, dotProduct_add]
    refine (abs_add_le _ _).trans ?_
    have h1 := hbk false false
    have h2 := hbk true true
    simp only [and_self, if_true, Bool.true_eq_false, if_false, add_zero] at h1 h2
    have h3 := key _ _ _ _ hx.le hy.le
    linarith

/-- Normalization and reset change the step backwards at most by `3 b`. -/
theorem opB_bwdT_sub {Y : Matrix n n ℝ} {k : ℝ} (hk : 0 ≤ k) (hY : OpB Y k) (μ : Mode) :
    OpB (V.bwdT μ Y - V.bwd μ Y) (3 * V.b * k) := by
  have hb := V.b_nonneg
  have ha := V.a_pos.le
  have h1 : ∃ c : ℝ, |c| ≤ k ∧ V.bwdT μ Y - V.bwd μ Y = (1 - V.a) • V.bwdT μ Y - c • V.D := by
    cases μ with
    | keep s t =>
      refine ⟨if s = false ∧ t = false then V.r ⬝ᵥ Y *ᵥ V.r else 0, ?_, ?_⟩
      · split_ifs
        · exact V.abs_reset_le hY
        · simpa using hk
      · simp only [bwdT, bwd, bk, sub_smul, one_smul]; abel
    | skip =>
      refine ⟨V.r ⬝ᵥ Y *ᵥ V.r, V.abs_reset_le hY, ?_⟩
      simp only [bwdT, bwd, bk, sub_smul, one_smul, smul_add, and_self, if_true, Bool.true_eq_false,
        if_false, zero_smul, add_zero]
      abel
  obtain ⟨c, hc, h⟩ := h1
  rw [h]
  have h2 : 1 - V.a = V.a * V.b := by linear_combination -V.a_mul
  refine (((V.opB_bwdT hk hY μ).smul (1 - V.a)).sub (V.opB_D.smul c)).mono ?_
  rw [h2, abs_of_nonneg (by positivity)]
  have h3 : V.a * V.b * ((1 + V.b) * k) = V.b * k := by linear_combination V.b * k * V.a_mul
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2 * V.b)
  linarith

/-! ### Norms of the forward maps, by duality -/

theorem trB_fwd {X : Matrix m m ℝ} {c : ℝ} (hX : TrB X c) (μ : Mode) : TrB (V.fwd μ X) c :=
  fun Y k hk hY => by rw [ip_fwd]; exact hX _ k hk (V.opB_bwd hk hY μ)

theorem trB_fwdT_sub {X : Matrix m m ℝ} {c : ℝ} (hX : TrB X c) (μ : Mode) :
    TrB (V.fwdT μ X - V.fwd μ X) (3 * V.b * c) := fun Y k hk hY => by
  rw [sub_ip, ip_fwd, ip_fwdT, ← ip_sub]
  have hb := V.b_nonneg
  have h := hX _ (3 * V.b * k) (by positivity) (V.opB_bwdT_sub hk hY μ)
  linarith

end SiteData

/-! ### Rounded products -/

/-- An integer matrix in units of `2⁻⁵⁸`. -/
def toR (M : Matrix m n ℤ) : Matrix m n ℝ := fun i j => (M i j : ℝ) / 2 ^ 58

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem toR_transpose (M : Matrix m n ℤ) : toR Mᵀ = (toR M)ᵀ := rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem toR_add (M N : Matrix m n ℤ) : toR (M + N) = toR M + toR N := by
  ext i j; simp [toR, add_div]

theorem roundGrid_error (z : ℤ) : |(roundGrid z : ℝ) - z / 2 ^ 58| ≤ 1 / 2 := by
  have h : -(2 ^ 57 : ℤ) ≤ 2 ^ 58 * roundGrid z - z ∧ 2 ^ 58 * roundGrid z - z ≤ 2 ^ 57 := by
    unfold roundGrid
    norm_num only
    split_ifs <;> constructor <;> omega
  have h1 : (roundGrid z : ℝ) - z / 2 ^ 58 = ((2 ^ 58 * roundGrid z - z : ℤ) : ℝ) / 2 ^ 58 := by
    rw [eq_div_iff (by positivity)]; push_cast; ring
  have h2 := (Int.cast_le (R := ℝ)).2 h.1
  have h3 := (Int.cast_le (R := ℝ)).2 h.2
  rw [h1, abs_le, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  generalize ((2 ^ 58 * roundGrid z - z : ℤ) : ℝ) = w at h2 h3 ⊢
  norm_num at h2 h3 ⊢
  constructor <;> linarith

omit [Fintype l] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- One rounded product: every entry is wrong by at most half a unit. -/
theorem toR_roundMul (A : Matrix l m ℤ) (B : Matrix m n ℤ) (i : l) (j : n) :
    |(toR (roundMul A B) - toR A * toR B) i j| ≤ 1 / (2 * 2 ^ 58) := by
  have h := roundGrid_error (∑ k, A i k * B k j)
  have h1 : (toR (roundMul A B) - toR A * toR B) i j
      = ((roundGrid (∑ k, A i k * B k j) : ℝ) - ((∑ k, A i k * B k j : ℤ) : ℝ) / 2 ^ 58) / 2 ^ 58 := by
    rw [Matrix.sub_apply, mul_apply]
    simp only [toR, roundMul]
    push_cast
    rw [sub_div, Finset.sum_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 58), div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  field_simp

section Rounded

variable (V : SiteData m n) {t : Bool → Matrix m n ℤ} (ht : ∀ s, V.T s = toR (t s))

/-- The rounded step from left to right. -/
def pushMode (t : Bool → Matrix m n ℤ) : Mode → Matrix m m ℤ → Matrix n n ℤ
  | .keep a b, M => roundMul (roundMul (t a)ᵀ M) (t b)
  | .skip, M => roundMul (roundMul (t false)ᵀ M) (t false) + roundMul (roundMul (t true)ᵀ M) (t true)

/-- The rounded step from right to left. -/
def pullMode (t : Bool → Matrix m n ℤ) : Mode → Matrix n n ℤ → Matrix m m ℤ
  | .keep a b, M => roundMul (roundMul (t a) M) (t b)ᵀ
  | .skip, M => roundMul (roundMul (t false) M) (t false)ᵀ + roundMul (roundMul (t true) M) (t true)ᵀ

include ht

/-- The rounding error of `Uᵃᵀ M Uᵇ` in trace norm. -/
theorem trB_push_error {χ : ℝ} (hm : (Fintype.card m : ℝ) ≤ χ) (hn : (Fintype.card n : ℝ) ≤ χ)
    (hb : V.b ≤ 3) (a b : Bool) (M : Matrix m m ℤ) :
    TrB (toR (roundMul (roundMul (t a)ᵀ M) (t b)) - (V.T a)ᵀ * toR M * V.T b)
      (Real.sqrt (Fintype.card n) * (3 * χ / (2 * 2 ^ 58))) := by
  have hU : (0 : ℝ) ≤ 1 / (2 * 2 ^ 58) := by positivity
  set R₁ := toR (roundMul (t a)ᵀ M) - toR (t a)ᵀ * toR M with h1
  set R₂ := toR (roundMul (roundMul (t a)ᵀ M) (t b)) - toR (roundMul (t a)ᵀ M) * toR (t b) with h2
  have h3 : toR (roundMul (roundMul (t a)ᵀ M) (t b)) - (V.T a)ᵀ * toR M * V.T b
      = (1 : Matrix n n ℝ) * R₁ * V.T b + R₂ := by
    rw [h1, h2, ht, ht, toR_transpose, Matrix.one_mul, Matrix.sub_mul]; abel
  have hR₁ := (trB_frob' R₁).mono (mul_le_mul_of_nonneg_left
    (frob_le_of_entry hU (toR_roundMul _ _) hn hm) (Real.sqrt_nonneg _))
  have hR₂ := (trB_frob' R₂).mono (mul_le_mul_of_nonneg_left
    (frob_le_of_entry hU (toR_roundMul _ _) hn hn) (Real.sqrt_nonneg _))
  rw [h3]
  refine ((hR₁.mul_mul opB_one (V.opB_T hb b) zero_le_one zero_le_two).add hR₂).mono (le_of_eq ?_)
  ring

/-- The rounding error of `Uᵃ M Uᵇᵀ` in operator norm. -/
theorem opB_pull_error {χ : ℝ} (hm : (Fintype.card m : ℝ) ≤ χ) (hn : (Fintype.card n : ℝ) ≤ χ)
    (hb : V.b ≤ 3) (a b : Bool) (M : Matrix n n ℤ) :
    OpB (toR (roundMul (roundMul (t a) M) (t b)ᵀ) - V.T a * toR M * (V.T b)ᵀ)
      (3 * χ / (2 * 2 ^ 58)) := by
  have hU : (0 : ℝ) ≤ 1 / (2 * 2 ^ 58) := by positivity
  have hχ : 0 ≤ χ := (Nat.cast_nonneg _).trans hm
  set R₁ := toR (roundMul (t a) M) - toR (t a) * toR M with h1
  set R₂ := toR (roundMul (roundMul (t a) M) (t b)ᵀ) - toR (roundMul (t a) M) * toR (t b)ᵀ with h2
  have h3 : toR (roundMul (roundMul (t a) M) (t b)ᵀ) - V.T a * toR M * (V.T b)ᵀ
      = R₁ * (V.T b)ᵀ + R₂ := by
    rw [h1, h2, ht, ht, toR_transpose, Matrix.sub_mul]; abel
  have hR₁ := (opB_frob R₁).mono (frob_le_of_entry hU (toR_roundMul _ _) hm hn)
  have hR₂ := (opB_frob R₂).mono (frob_le_of_entry hU (toR_roundMul _ _) hm hm)
  rw [h3]
  refine ((hR₁.mul (V.opB_T hb b).transpose (by positivity) zero_le_two).add hR₂).mono (le_of_eq ?_)
  ring

theorem trB_pushMode_error {χ : ℝ} (hm : (Fintype.card m : ℝ) ≤ χ) (hn : (Fintype.card n : ℝ) ≤ χ)
    (hb : V.b ≤ 3) (μ : Mode) (M : Matrix m m ℤ) :
    TrB (toR (pushMode t μ M) - V.fwdT μ (toR M))
      (Real.sqrt (Fintype.card n) * (3 * χ / 2 ^ 58)) := by
  have hχ : 0 ≤ χ := (Nat.cast_nonneg _).trans hm
  cases μ with
  | keep a b =>
    refine (trB_push_error V ht hm hn hb a b M).mono (mul_le_mul_of_nonneg_left ?_
      (Real.sqrt_nonneg _))
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
  | skip =>
    have h := (trB_push_error V ht hm hn hb false false M).add
      (trB_push_error V ht hm hn hb true true M)
    have h1 : toR (pushMode t .skip M) - V.fwdT .skip (toR M)
        = (toR (roundMul (roundMul (t false)ᵀ M) (t false)) - (V.T false)ᵀ * toR M * V.T false)
          + (toR (roundMul (roundMul (t true)ᵀ M) (t true)) - (V.T true)ᵀ * toR M * V.T true) := by
      simp only [pushMode, SiteData.fwdT, toR_add]; abel
    rw [h1]
    exact h.mono (le_of_eq (by ring))

theorem opB_pullMode_error {χ : ℝ} (hm : (Fintype.card m : ℝ) ≤ χ) (hn : (Fintype.card n : ℝ) ≤ χ)
    (hb : V.b ≤ 3) (μ : Mode) (M : Matrix n n ℤ) :
    OpB (toR (pullMode t μ M) - V.bwdT μ (toR M)) (3 * χ / 2 ^ 58) := by
  have hχ : 0 ≤ χ := (Nat.cast_nonneg _).trans hm
  cases μ with
  | keep a b =>
    refine (opB_pull_error V ht hm hn hb a b M).mono ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
  | skip =>
    have h := (opB_pull_error V ht hm hn hb false false M).add
      (opB_pull_error V ht hm hn hb true true M)
    have h1 : toR (pullMode t .skip M) - V.bwdT .skip (toR M)
        = (toR (roundMul (roundMul (t false) M) (t false)ᵀ) - V.T false * toR M * (V.T false)ᵀ)
          + (toR (roundMul (roundMul (t true) M) (t true)ᵀ) - V.T true * toR M * (V.T true)ᵀ) := by
      simp only [pullMode, SiteData.bwdT, toR_add]; abel
    rw [h1]
    exact h.mono (le_of_eq (by ring))

/-- The error of one step. -/
theorem fwd_step {χ β e : ℝ} (hm : (Fintype.card m : ℝ) ≤ χ) (hn : (Fintype.card n : ℝ) ≤ χ)
    (hbβ : V.b ≤ β) (hβ : β ≤ 3) (he : 0 ≤ e) (μ : Mode) {M : Matrix m m ℤ} {X : Matrix m m ℝ}
    (hX : TrB X 1) (hM : TrB (toR M - X) e) :
    TrB (toR (pushMode t μ M) - V.fwd μ X)
      (e + 3 * β * (1 + e) + 3 * χ * Real.sqrt χ / 2 ^ 58) := fun Y k hk hY => by
  have hχ : 0 ≤ χ := (Nat.cast_nonneg _).trans hm
  have h1 := trB_pushMode_error V ht hm hn (hbβ.trans hβ) μ M Y k hk hY
  have hM1 : TrB (toR M) (1 + e) := by
    have := hX.add hM; rwa [add_sub_cancel] at this
  have h2 := V.trB_fwdT_sub hM1 μ Y k hk hY
  have h3 := V.trB_fwd hM μ Y k hk hY
  have h4 : ip (toR (pushMode t μ M) - V.fwd μ X) Y
      = ip (toR (pushMode t μ M) - V.fwdT μ (toR M)) Y + ip (V.fwdT μ (toR M) - V.fwd μ (toR M)) Y
        + ip (V.fwd μ (toR M - X)) Y := by
    simp only [sub_ip, SiteData.ip_fwd]; ring
  rw [h4]
  refine (abs_add_three _ _ _).trans ((add_le_add_three h1 h2 h3).trans ?_)
  have h5 : Real.sqrt (Fintype.card n) * (3 * χ / 2 ^ 58) ≤ 3 * χ * Real.sqrt χ / 2 ^ 58 := by
    have := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hn) (by positivity : 0 ≤ 3 * χ / 2 ^ 58)
    refine this.trans (le_of_eq (by ring))
  have h6 : 3 * V.b * (1 + e) ≤ 3 * β * (1 + e) := by gcongr
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hk
  linarith

theorem bwd_step {χ β e : ℝ} (hm : (Fintype.card m : ℝ) ≤ χ) (hn : (Fintype.card n : ℝ) ≤ χ)
    (hχ1 : 1 ≤ χ) (hbβ : V.b ≤ β) (hβ : β ≤ 3) (he : 0 ≤ e) (μ : Mode) {M : Matrix n n ℤ}
    {Y : Matrix n n ℝ} (hY : OpB Y 1) (hM : OpB (toR M - Y) e) :
    OpB (toR (pullMode t μ M) - V.bwd μ Y)
      (e + 3 * β * (1 + e) + 3 * χ * Real.sqrt χ / 2 ^ 58) := by
  have h1 := opB_pullMode_error V ht hm hn (hbβ.trans hβ) μ M
  have hM1 : OpB (toR M) (1 + e) := by
    have := hY.add hM; rwa [add_sub_cancel] at this
  have h2 := V.opB_bwdT_sub (by positivity) hM1 μ
  have h3 := V.opB_bwd he hM μ
  have h4 : toR (pullMode t μ M) - V.bwd μ Y
      = (toR (pullMode t μ M) - V.bwdT μ (toR M)) + (V.bwdT μ (toR M) - V.bwd μ (toR M))
        + V.bwd μ (toR M - Y) := by
    rw [SiteData.bwd_sub]; abel
  rw [h4]
  refine ((h1.add h2).add h3).mono ?_
  have h5 : 3 * χ / 2 ^ 58 ≤ 3 * χ * Real.sqrt χ / 2 ^ 58 := by
    have h6 : 1 ≤ Real.sqrt χ := Real.one_le_sqrt.2 hχ1
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h6 : 3 * V.b * (1 + e) ≤ 3 * β * (1 + e) := by gcongr
  linarith

end Rounded

end Rounding

end HoneycombXXZ
