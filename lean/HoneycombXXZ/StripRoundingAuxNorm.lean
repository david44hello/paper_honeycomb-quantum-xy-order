-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripDefs

/-!
# Real matrices: operator bounds, dual trace bounds, and the split of a symmetric matrix

`OpB C c` says that the operator norm of `C` is at most `c`, `TrB L c` that the trace norm of `L`
is at most `c`; the trace norm is used as the dual norm for the pairing `ip L R = ∑ L x y * R x y`.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

namespace Rounding

variable {l m n p : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p]

/-! ### The Euclidean length -/

/-- The Euclidean length of a vector. -/
def len (x : n → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ x)

theorem dot_self_nonneg (x : n → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem len_nonneg (x : n → ℝ) : 0 ≤ len x := Real.sqrt_nonneg _

theorem len_sq (x : n → ℝ) : len x ^ 2 = x ⬝ᵥ x := Real.sq_sqrt (dot_self_nonneg x)

theorem abs_dot_le (x y : n → ℝ) : |x ⬝ᵥ y| ≤ len x * len y := by
  rw [len, len, ← Real.sqrt_mul (dot_self_nonneg x)]
  refine Real.abs_le_sqrt ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simpa [dotProduct, sq] using this

/-- Cauchy-Schwarz for three pairs of numbers. -/
theorem three_mul_le {a₁ a₂ a₃ b₁ b₂ b₃ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ A ^ 2) (h2 : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 ≤ B ^ 2) :
    a₁ * b₁ + a₂ * b₂ + a₃ * b₃ ≤ A * B := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hA hB) |>.2
  have h3 : (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) ^ 2
      ≤ (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) := by
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg (a₁ * b₃ - a₃ * b₁),
      sq_nonneg (a₂ * b₃ - a₃ * b₂)]
  have h4 : 0 ≤ b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 := by positivity
  calc _ ≤ _ := h3
    _ ≤ A ^ 2 * B ^ 2 := mul_le_mul h1 h2 h4 (sq_nonneg A)
    _ = (A * B) ^ 2 := by ring

/-! ### Bounds of the operator norm -/

/-- The operator norm of `C` is at most `c`. -/
def OpB (C : Matrix m n ℝ) (c : ℝ) : Prop := ∀ x y, |x ⬝ᵥ C *ᵥ y| ≤ c * (len x * len y)

theorem len_mul_nonneg (x : m → ℝ) (y : n → ℝ) : 0 ≤ len x * len y :=
  mul_nonneg (len_nonneg x) (len_nonneg y)

theorem OpB.mono {C : Matrix m n ℝ} {c d : ℝ} (h : OpB C c) (hcd : c ≤ d) : OpB C d := fun x y =>
  (h x y).trans (mul_le_mul_of_nonneg_right hcd (len_mul_nonneg x y))

theorem OpB.transpose {C : Matrix m n ℝ} {c : ℝ} (h : OpB C c) : OpB Cᵀ c := fun x y => by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, mul_comm (len x)]
  exact h y x

theorem OpB.add {C D : Matrix m n ℝ} {c d : ℝ} (hC : OpB C c) (hD : OpB D d) :
    OpB (C + D) (c + d) := fun x y => by
  rw [add_mulVec, dotProduct_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hC x y) (hD x y))

theorem OpB.neg {C : Matrix m n ℝ} {c : ℝ} (hC : OpB C c) : OpB (-C) c := fun x y => by
  rw [neg_mulVec, dotProduct_neg, abs_neg]; exact hC x y

theorem OpB.sub {C D : Matrix m n ℝ} {c d : ℝ} (hC : OpB C c) (hD : OpB D d) :
    OpB (C - D) (c + d) := by rw [sub_eq_add_neg]; exact hC.add hD.neg

theorem OpB.smul {C : Matrix m n ℝ} {c : ℝ} (hC : OpB C c) (r : ℝ) : OpB (r • C) (|r| * c) :=
  fun x y => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x y) (abs_nonneg r)

theorem OpB.len_mulVec_le {C : Matrix m n ℝ} {c : ℝ} (hC : OpB C c) (hc : 0 ≤ c) (y : n → ℝ) :
    len (C *ᵥ y) ≤ c * len y := by
  by_contra hlt
  push Not at hlt
  have h0 : 0 < len (C *ᵥ y) := (mul_nonneg hc (len_nonneg y)).trans_lt hlt
  have h1 := hC (C *ᵥ y) y
  rw [← len_sq, abs_of_nonneg (sq_nonneg _)] at h1
  nlinarith

theorem opB_of_len {C : Matrix m n ℝ} {c : ℝ} (h : ∀ y, len (C *ᵥ y) ≤ c * len y) : OpB C c :=
  fun x y => (abs_dot_le _ _).trans <| by
    have := mul_le_mul_of_nonneg_left (h y) (len_nonneg x)
    linarith

theorem OpB.mul {C : Matrix l m ℝ} {D : Matrix m n ℝ} {c d : ℝ} (hC : OpB C c) (hD : OpB D d)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : OpB (C * D) (c * d) := opB_of_len fun y => by
  rw [← mulVec_mulVec]
  refine (hC.len_mulVec_le hc _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD.len_mulVec_le hd y) hc

theorem opB_one [DecidableEq n] : OpB (1 : Matrix n n ℝ) 1 := opB_of_len fun y => by simp

theorem opB_of_isometry [DecidableEq n] {C : Matrix m n ℝ} (h : Cᵀ * C = 1) : OpB C 1 :=
  opB_of_len fun y => by
    rw [one_mul, len, len, dotProduct_mulVec, vecMul_mulVec, h, vecMul_one]

/-! ### The Frobenius norm -/

/-- The Frobenius norm. -/
def frob (M : Matrix m n ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, M i j ^ 2)

theorem frob_nonneg (M : Matrix m n ℝ) : 0 ≤ frob M := Real.sqrt_nonneg _

theorem sum_sq_nonneg (M : Matrix m n ℝ) : 0 ≤ ∑ i, ∑ j, M i j ^ 2 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frob_transpose (M : Matrix m n ℝ) : frob Mᵀ = frob M := by
  unfold frob; rw [Finset.sum_comm]; rfl

/-- The pairing of two real matrices. -/
def ip (L R : Matrix m n ℝ) : ℝ := ∑ x, ∑ y, L x y * R x y

theorem ip_eq_trace (L R : Matrix m n ℝ) : ip L R = (Lᵀ * R).trace := by
  simp only [ip, trace, diag, mul_apply, transpose_apply]
  rw [Finset.sum_comm]

theorem ip_comm (L R : Matrix m n ℝ) : ip L R = ip R L := by simp only [ip, mul_comm]

theorem ip_transpose (L R : Matrix m n ℝ) : ip Lᵀ Rᵀ = ip L R := by
  simp only [ip, transpose_apply]; exact Finset.sum_comm

theorem ip_add (L R S : Matrix m n ℝ) : ip L (R + S) = ip L R + ip L S := by
  simp only [ip, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem ip_smul (L R : Matrix m n ℝ) (c : ℝ) : ip L (c • R) = c * ip L R := by
  simp only [ip, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem ip_neg (L R : Matrix m n ℝ) : ip L (-R) = -ip L R := by
  simp only [ip, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem ip_sub (L R S : Matrix m n ℝ) : ip L (R - S) = ip L R - ip L S := by
  rw [sub_eq_add_neg, ip_add, ip_neg, sub_eq_add_neg]

theorem add_ip (L R S : Matrix m n ℝ) : ip (L + R) S = ip L S + ip R S := by
  rw [ip_comm, ip_add, ip_comm S, ip_comm S]

theorem smul_ip (L R : Matrix m n ℝ) (c : ℝ) : ip (c • L) R = c * ip L R := by
  rw [ip_comm, ip_smul, ip_comm]

theorem sub_ip (L R S : Matrix m n ℝ) : ip (L - R) S = ip L S - ip R S := by
  rw [ip_comm, ip_sub, ip_comm S, ip_comm S]

theorem neg_ip (L R : Matrix m n ℝ) : ip (-L) R = -ip L R := by rw [ip_comm, ip_neg, ip_comm]

/-- Factors on both sides move to the other argument. -/
theorem ip_mul_mul (A : Matrix l m ℝ) (M : Matrix m n ℝ) (B : Matrix n p ℝ) (Y : Matrix l p ℝ) :
    ip (A * M * B) Y = ip M (Aᵀ * Y * Bᵀ) := by
  rw [ip_eq_trace, ip_eq_trace, transpose_mul, transpose_mul, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem abs_ip_le_frob (L R : Matrix m n ℝ) : |ip L R| ≤ frob L * frob R := by
  rw [frob, frob, ← Real.sqrt_mul (sum_sq_nonneg L), ip]
  refine Real.abs_le_sqrt ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n)) (fun q => L q.1 q.2)
    fun q => R q.1 q.2
  simpa only [Fintype.sum_prod_type] using this

/-- The operator norm is at most the Frobenius norm. -/
theorem opB_frob (M : Matrix m n ℝ) : OpB M (frob M) := opB_of_len fun y => by
  rw [len, len, frob, ← Real.sqrt_mul (sum_sq_nonneg M)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) y
  simpa [mulVec, dotProduct, sq] using this

/-- `‖Y‖_F² ≤ n k²` for a matrix with `n` columns and operator norm at most `k`. -/
theorem frob_le_of_opB [DecidableEq n] {Y : Matrix m n ℝ} {k : ℝ} (hY : OpB Y k) (hk : 0 ≤ k) :
    frob Y ≤ Real.sqrt (Fintype.card n) * k := by
  rw [frob, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Finset.sum_comm]
  have h : ∀ j : n, ∑ i, Y i j ^ 2 ≤ k ^ 2 := fun j => by
    have h1 := hY.len_mulVec_le hk (Pi.single j 1)
    have h2 : len (Pi.single j (1 : ℝ) : n → ℝ) = 1 := by simp [len]
    rw [h2, mul_one] at h1
    have h3 := pow_le_pow_left₀ (len_nonneg _) h1 2
    rw [len_sq] at h3
    simpa [dotProduct, sq] using h3
  calc ∑ j, ∑ i, Y i j ^ 2 ≤ ∑ _j : n, k ^ 2 := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp

/-! ### Bounds of the trace norm -/

/-- The trace norm of `L` is at most `c`. -/
def TrB (L : Matrix m n ℝ) (c : ℝ) : Prop := ∀ Y k, 0 ≤ k → OpB Y k → |ip L Y| ≤ c * k

theorem TrB.mono {L : Matrix m n ℝ} {c d : ℝ} (h : TrB L c) (hcd : c ≤ d) : TrB L d :=
  fun Y k hk hY => (h Y k hk hY).trans (mul_le_mul_of_nonneg_right hcd hk)

theorem TrB.add {L R : Matrix m n ℝ} {c d : ℝ} (hL : TrB L c) (hR : TrB R d) :
    TrB (L + R) (c + d) := fun Y k hk hY => by
  rw [add_ip, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hL Y k hk hY) (hR Y k hk hY))

theorem TrB.transpose {L : Matrix m n ℝ} {c : ℝ} (hL : TrB L c) : TrB Lᵀ c := fun Y k hk hY => by
  rw [← ip_transpose, transpose_transpose]; exact hL _ k hk hY.transpose

theorem TrB.mul_mul {L : Matrix m n ℝ} {c a b : ℝ} (hL : TrB L c) {A : Matrix l m ℝ}
    {B : Matrix n p ℝ} (hA : OpB A a) (hB : OpB B b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    TrB (A * L * B) (c * (a * b)) := fun Y k hk hY => by
  rw [ip_mul_mul]
  have h := hL _ (a * k * b) (by positivity)
    ((hA.transpose.mul hY ha hk).mul hB.transpose (by positivity) hb)
  calc _ ≤ _ := h
    _ = _ := by ring

theorem trB_frob [DecidableEq n] (M : Matrix m n ℝ) :
    TrB M (Real.sqrt (Fintype.card n) * frob M) := fun Y k hk hY => by
  refine (abs_ip_le_frob M Y).trans ?_
  have := mul_le_mul_of_nonneg_left (frob_le_of_opB hY hk) (frob_nonneg M)
  linarith

theorem trB_frob' [DecidableEq m] (M : Matrix m n ℝ) :
    TrB M (Real.sqrt (Fintype.card m) * frob M) := by
  have := (trB_frob Mᵀ).transpose
  rwa [transpose_transpose, frob_transpose] at this

/-- The Frobenius norm of a matrix with entries at most `r`. -/
theorem frob_le_of_entry {M : Matrix m n ℝ} {r d : ℝ} (hr : 0 ≤ r) (h : ∀ i j, |M i j| ≤ r)
    (hm : (Fintype.card m : ℝ) ≤ d) (hn : (Fintype.card n : ℝ) ≤ d) : frob M ≤ d * r := by
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans hm
  rw [frob, Real.sqrt_le_left (by positivity)]
  calc ∑ i, ∑ j, M i j ^ 2 ≤ ∑ _i : m, ∑ _j : n, r ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    _ = Fintype.card m * (Fintype.card n * r ^ 2) := by simp
    _ ≤ d * (d * r ^ 2) := by gcongr
    _ = (d * r) ^ 2 := by ring

/-! ### Tensor products -/

variable {S P Q : Type*} [Fintype S] [Fintype P] [Fintype Q]

/-- The trace norm of a tensor product. -/
theorem TrB.tensor {A : Matrix P P ℝ} {B : Matrix Q Q ℝ} {a b k : ℝ} (hA : TrB A a) (hB : TrB B b)
    (hb : 0 ≤ b) (e : S ≃ P × Q) {M : Matrix S S ℝ} (hk : 0 ≤ k) (hM : OpB M k) :
    |∑ s, ∑ t, A (e s).1 (e t).1 * B (e s).2 (e t).2 * M s t| ≤ a * b * k := by
  -- pair first with `B`, this leaves a matrix of norm at most `b k`
  let N : Matrix P P ℝ := fun u v => ip B fun x y => M (e.symm (u, x)) (e.symm (v, y))
  have hN : OpB N (b * k) := fun x y => by
    let L : Matrix Q Q ℝ := fun u v => ∑ i, ∑ j, x i * y j * M (e.symm (i, u)) (e.symm (j, v))
    have hL : OpB L (k * (len x * len y)) := fun z w => by
      have h1 := hM (fun s => x (e s).1 * z (e s).2) fun s => y (e s).1 * w (e s).2
      have h2 : ∀ (f : P → ℝ) (g : Q → ℝ),
          len (fun s => f (e s).1 * g (e s).2) = len f * len g := fun f g => by
        rw [len, len, len, ← Real.sqrt_mul (dot_self_nonneg f)]
        congr 1
        simp only [dotProduct]
        rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
        simp only [Equiv.apply_symm_apply]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h2, h2] at h1
      have h3 : z ⬝ᵥ L *ᵥ w = (fun s => x (e s).1 * z (e s).2) ⬝ᵥ
          M *ᵥ fun s => y (e s).1 * w (e s).2 := by
        simp only [dotProduct, mulVec, L]
        rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Equiv.apply_symm_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Equiv.apply_symm_apply]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h3]
      calc _ ≤ _ := h1
        _ = _ := by ring
    have h4 : x ⬝ᵥ N *ᵥ y = ip B L := by
      simp only [dotProduct, mulVec, N, ip, L, Finset.mul_sum, Finset.sum_mul]
      have h5 : ∀ F : P → P → Q → Q → ℝ, ∑ i, ∑ j, ∑ u, ∑ v, F i j u v
          = ∑ u, ∑ v, ∑ i, ∑ j, F i j u v := fun F => by
        calc _ = ∑ i, ∑ u, ∑ j, ∑ v, F i j u v :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ u, ∑ i, ∑ j, ∑ v, F i j u v := Finset.sum_comm
          _ = ∑ u, ∑ i, ∑ v, ∑ j, F i j u v :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [h5]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h4]
    have := hB L _ (mul_nonneg hk (len_mul_nonneg x y)) hL
    linarith
  have h := hA N (b * k) (mul_nonneg hb hk) hN
  have h6 : ∑ s, ∑ t, A (e s).1 (e t).1 * B (e s).2 (e t).2 * M s t = ip A N := by
    have h7 : ∀ F : S → ℝ, ∑ s, F s = ∑ u, ∑ x, F (e.symm (u, x)) := fun F => by
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [ip, N, Finset.mul_sum]
    rw [h7]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) Finset.sum_comm
    rw [h7]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.apply_symm_apply]; ring
  rw [h6, mul_assoc]
  exact h

/-! ### Positive semidefinite matrices -/

/-- A positive semidefinite real matrix is `Eᵀ E`. -/
theorem exists_root {D : Matrix n n ℝ} (hD : D.PosSemidef) :
    ∃ (k : ℕ) (E : Matrix (Fin k) n ℝ), D = Eᵀ * E := by
  obtain ⟨k, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hD
  refine ⟨k, Matrix.of fun i x => v i x, ?_⟩
  ext x y
  rw [hv, Matrix.sum_apply, mul_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [vecMulVec_apply]

theorem posSemidef_map {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (P.map Complex.ofReal).PosSemidef := by
  obtain ⟨k, E, rfl⟩ := exists_root hP
  have h : (Eᵀ * E).map Complex.ofReal = (E.map Complex.ofReal)ᴴ * E.map Complex.ofReal := by
    ext x y
    simp [mul_apply, conjTranspose_apply]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- Every split `M = P - N` bounds the trace norm. -/
theorem traceNorm_le {M P N : Matrix n n ℝ} (hP : P.PosSemidef) (hN : N.PosSemidef)
    (h : M = P - N) : traceNorm (M.map Complex.ofReal) ≤ P.trace + N.trace := by
  refine csInf_le ⟨0, ?_⟩ ⟨P.map Complex.ofReal, N.map Complex.ofReal, posSemidef_map hP,
    posSemidef_map hN, ?_, ?_⟩
  · rintro t ⟨P', N', hP', hN', -, rfl⟩
    exact add_nonneg (Complex.nonneg_iff.1 hP'.trace_nonneg).1
      (Complex.nonneg_iff.1 hN'.trace_nonneg).1
  · subst h; ext x y; simp
  · simp [trace]

/-- A symmetric matrix of trace norm at most `c` splits into two positive semidefinite matrices
with traces of sum at most `c` (spectral theorem). -/
theorem exists_split [DecidableEq n] {A : Matrix n n ℝ} (hA : Aᵀ = A) {c : ℝ} (h : TrB A c) :
    ∃ P N : Matrix n n ℝ, P.PosSemidef ∧ N.PosSemidef ∧ A = P - N ∧ P.trace + N.trace ≤ c := by
  have hH : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  set V : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ) with hV
  set ev := hH.eigenvalues with hev
  have hVV : Vᵀ * V = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hVV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hVV
  have hspec : A = V * diagonal ev * Vᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    exact this
  -- matrices with the same eigenvectors
  have htr : ∀ f : n → ℝ, (V * diagonal f * Vᵀ).trace = ∑ i, f i := fun f => by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul, trace_diagonal]
  have hpos : ∀ f : n → ℝ, (∀ i, 0 ≤ f i) → (V * diagonal f * Vᵀ).PosSemidef := fun f hf => by
    have := (PosSemidef.diagonal (R := ℝ) (d := f) hf).mul_mul_conjTranspose_same V
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨_, _, hpos (fun i => max (ev i) 0) fun i => le_max_right _ _,
    hpos (fun i => max (-ev i) 0) fun i => le_max_right _ _, ?_, ?_⟩
  · rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    conv_lhs => rw [hspec]
    congr 3
    funext i
    rcases le_total (ev i) 0 with h0 | h0 <;> simp [h0]
  · rw [htr, htr, ← Finset.sum_add_distrib]
    let g : n → ℝ := fun i => if 0 ≤ ev i then 1 else -1
    have hC : OpB (V * diagonal g * Vᵀ) 1 := by
      have h1 : OpB (diagonal g) 1 := opB_of_isometry <| by
        rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
        congr 1; funext i; simp only [g]; split_ifs <;> norm_num
      have h2 : OpB V 1 := opB_of_isometry hVV
      simpa using (h2.mul h1 zero_le_one zero_le_one).mul h2.transpose (by norm_num) zero_le_one
    have h3 := h _ 1 zero_le_one hC
    have h4 : ip A (V * diagonal g * Vᵀ) = ∑ i, (max (ev i) 0 + max (-ev i) 0) := by
      rw [ip_eq_trace, hA]
      conv_lhs => rw [hspec]
      have : V * diagonal ev * Vᵀ * (V * diagonal g * Vᵀ)
          = V * diagonal (fun i => ev i * g i) * Vᵀ := by
        rw [← diagonal_mul_diagonal]
        calc _ = V * diagonal ev * (Vᵀ * V) * diagonal g * Vᵀ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [this, htr]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [g]
      split_ifs with h0
      · simp [h0]
      · push Not at h0; simp [h0.le]
    rw [h4, mul_one] at h3
    exact (le_abs_self _).trans h3

end Rounding

end HoneycombXXZ
