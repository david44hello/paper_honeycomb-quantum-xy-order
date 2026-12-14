-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Integer Lower Schur Complements, Ordered-Gap Monotonicity, Fourth-Shell Identity, and Dual Floor

Proves `app_B_schur_and_ordered_gap_proof`:
1. Exact signed-integer lower Schur complement positivity theorem (`AllLowerSchurPivotsPos A → A ≻ 0`);
2. Ordered-gap coordinate bounds, exact `HasDerivAt` partial derivatives of `y_+²` in `a` and `ξ`,
   and their nonpositivity signs on `[0, 1]²`;
3. Exact fourth-shell angular harmonic identity `3 (H_L - H_S)` in `(U_c, V_c)`;
4. Exact integer dual Gram floor formula.
-/

namespace HoneycombXY

open scoped Matrix BigOperators

private lemma integerLowerSchurStep_isSymm {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hsymm : A.IsSymm) :
    (integerLowerSchurStep A).IsSymm := by
  ext i j
  have hij : A i.succ j.succ = A j.succ i.succ := by
    have := congrFun (congrFun hsymm j.succ) i.succ
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.transpose_apply, integerLowerSchurStep, Matrix.of_apply, hij, mul_comm, eq_comm]

private lemma ceilDiv_gap_bounds (x p : ℤ) (hp : 0 < p) :
    (0 : ℝ) ≤ ((-((-x) / p) : ℤ) : ℝ) - (x : ℝ) / (p : ℝ) ∧
    ((-((-x) / p) : ℤ) : ℝ) - (x : ℝ) / (p : ℝ) ≤ 1 := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hmod_nonneg : 0 ≤ (-x) % p := Int.emod_nonneg (-x) (ne_of_gt hp)
  have hmod_lt : (-x) % p < p := Int.emod_lt_of_pos (-x) hp
  have hdiv : (-x) % p + p * ((-x) / p) = -x := Int.emod_add_mul_ediv (-x) p
  have h1 : (0 : ℤ) ≤ p * (-((-x) / p)) - x := by linarith
  have h2 : p * (-((-x) / p)) - x ≤ p := by linarith
  have h1R : (0 : ℝ) ≤ (p : ℝ) * ((-((-x) / p) : ℤ) : ℝ) - (x : ℝ) := by exact_mod_cast h1
  have h2R : (p : ℝ) * ((-((-x) / p) : ℤ) : ℝ) - (x : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
  constructor
  · have : (0 : ℝ) ≤ ((p : ℝ) * ((-((-x) / p) : ℤ) : ℝ) - (x : ℝ)) / (p : ℝ) :=
      div_nonneg h1R (le_of_lt hpR)
    have heq : ((p : ℝ) * ((-((-x) / p) : ℤ) : ℝ) - (x : ℝ)) / (p : ℝ)
        = ((-((-x) / p) : ℤ) : ℝ) - (x : ℝ) / (p : ℝ) := by
      field_simp [ne_of_gt hpR]
    linarith
  · have : ((p : ℝ) * ((-((-x) / p) : ℤ) : ℝ) - (x : ℝ)) / (p : ℝ) ≤ 1 := by
      rw [div_le_one hpR]
      exact h2R
    have heq : ((p : ℝ) * ((-((-x) / p) : ℤ) : ℝ) - (x : ℝ)) / (p : ℝ)
        = ((-((-x) / p) : ℤ) : ℝ) - (x : ℝ) / (p : ℝ) := by
      field_simp [ne_of_gt hpR]
    linarith

private lemma int_symm_map_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hsymm : A.IsSymm) : (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
  have h := congrFun (congrFun hsymm i) j
  simp only [Matrix.transpose_apply] at h
  exact_mod_cast h

private lemma lowerSchur_posDef :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      A.IsSymm → AllLowerSchurPivotsPos A → (A.map (Int.cast : ℤ → ℝ)).PosDef
  | 0, A, hsymm, _ => by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨int_symm_map_isHermitian A hsymm, ?_⟩
    intro x hx
    exact False.elim (hx (Subsingleton.elim x 0))
  | n + 1, A, hsymm, ⟨hp, hrest⟩ => by
    have hA'_symm : (integerLowerSchurStep A).IsSymm := integerLowerSchurStep_isSymm A hsymm
    have hA'_pos : ((integerLowerSchurStep A).map (Int.cast : ℤ → ℝ)).PosDef :=
      lowerSchur_posDef n (integerLowerSchurStep A) hA'_symm hrest
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨int_symm_map_isHermitian A hsymm, ?_⟩
    intro x hx
    simp only [star_trivial]
    set p : ℤ := A 0 0
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    let x0 : ℝ := x 0
    let y : Fin n → ℝ := fun i => x i.succ
    let b : Fin n → ℝ := fun i => (A i.succ 0 : ℝ)
    let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (A i.succ j.succ : ℝ)
    let A'R : Matrix (Fin n) (Fin n) ℝ := (integerLowerSchurStep A).map (Int.cast : ℤ → ℝ)
    have hsymm_0 : ∀ j : Fin n, (A 0 j.succ : ℝ) = b j := by
      intro j
      have h := congrFun (congrFun hsymm 0) j.succ
      simp only [Matrix.transpose_apply] at h
      simp only [b]
      exact_mod_cast h.symm
    have hschur :
        dotProduct x ((A.map (Int.cast : ℤ → ℝ)).mulVec x)
        = (p : ℝ) * (x0 + dotProduct b y / (p : ℝ)) ^ 2
          + (dotProduct y (C.mulVec y) - (dotProduct b y) ^ 2 / (p : ℝ)) := by
      have hexp : dotProduct x ((A.map (Int.cast : ℤ → ℝ)).mulVec x)
          = (p : ℝ) * x0 ^ 2 + 2 * x0 * dotProduct b y + dotProduct y (C.mulVec y) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Matrix.map_apply,
          C, Matrix.of_apply, x0, y]
        have h1 : ∑ j : Fin n, (A 0 j.succ : ℝ) * x j.succ = ∑ j : Fin n, b j * x j.succ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsymm_0 j]
        have h2 : ∑ i : Fin n, x i.succ * ((A i.succ 0 : ℝ) * x 0 + ∑ j : Fin n, (A i.succ j.succ : ℝ) * x j.succ)
            = x 0 * (∑ i : Fin n, b i * x i.succ)
              + ∑ i : Fin n, x i.succ * ∑ j : Fin n, (A i.succ j.succ : ℝ) * x j.succ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [b]
          ring
        rw [h1, h2]
        ring
      rw [hexp]
      have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
      field_simp [hpne]
      ring
    have hge_A' : dotProduct y (A'R.mulVec y)
        ≤ dotProduct y (C.mulVec y) - (dotProduct b y) ^ 2 / (p : ℝ) := by
      let δ : Fin n → Fin n → ℝ := fun i j =>
        ((-(-(A i.succ 0 * A j.succ 0) / p) : ℤ) : ℝ) - b i * b j / (p : ℝ)
      have hδ : ∀ i j : Fin n, 0 ≤ δ i j ∧ δ i j ≤ 1 := by
        intro i j
        have h := ceilDiv_gap_bounds (A i.succ 0 * A j.succ 0) p hp
        simpa only [δ, b, Int.cast_mul] using h
      have hdiff :
          (dotProduct y (C.mulVec y) - (dotProduct b y) ^ 2 / (p : ℝ)) - dotProduct y (A'R.mulVec y)
          = ∑ i : Fin n, ∑ j : Fin n,
              (δ i j + (if i = j then (n : ℝ) else 0)) * (y i * y j) := by
        have hb2 : (dotProduct b y) ^ 2 / (p : ℝ)
            = ∑ i : Fin n, ∑ j : Fin n, (b i * b j / (p : ℝ)) * (y i * y j) := by
          simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hb2]
        simp only [dotProduct, Matrix.mulVec, C, A'R, integerLowerSchurStep,
          Matrix.map_apply, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [δ]
        by_cases hij : i = j <;> simp [hij] <;> ring
      have hterm_ge : ∀ i j : Fin n,
          -((y i ^ 2 + y j ^ 2) / 2) ≤ δ i j * (y i * y j) := by
        intro i j
        obtain ⟨h0, h1⟩ := hδ i j
        have hsq1 : 0 ≤ (1 - δ i j) * ((y i ^ 2 + y j ^ 2) / 2) := by
          exact mul_nonneg (by linarith) (by positivity)
        have hsq2 : 0 ≤ δ i j * ((y i + y j) ^ 2 / 2) := by
          exact mul_nonneg h0 (by positivity)
        linarith
      have hsum_δ :
          -((n : ℝ) * ∑ i : Fin n, y i ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, δ i j * (y i * y j) := by
        have hsum_bound :
            ∑ i : Fin n, ∑ j : Fin n, -((y i ^ 2 + y j ^ 2) / 2)
            ≤ ∑ i : Fin n, ∑ j : Fin n, δ i j * (y i * y j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_ge i j
        have hsum_eval :
            ∑ i : Fin n, ∑ j : Fin n, -((y i ^ 2 + y j ^ 2) / 2)
            = -((n : ℝ) * ∑ i : Fin n, y i ^ 2) := by
          have hinner : ∀ i : Fin n,
              ∑ j : Fin n, -((y i ^ 2 + y j ^ 2) / 2)
              = -(n : ℝ) * (y i ^ 2 / 2) - (∑ j : Fin n, y j ^ 2) / 2 := by
            intro i
            have : ∀ j : Fin n, -((y i ^ 2 + y j ^ 2) / 2) = -(y i ^ 2 / 2) + -(y j ^ 2 / 2) := by
              intro j; ring
            simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.sum_div]
            ring
          simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
          ring
        linarith
      have hsum_diag :
          ∑ i : Fin n, ∑ j : Fin n, (if i = j then (n : ℝ) else 0) * (y i * y j)
          = (n : ℝ) * ∑ i : Fin n, y i ^ 2 := by
        have : ∀ i : Fin n,
            ∑ j : Fin n, (if i = j then (n : ℝ) else 0) * (y i * y j) = (n : ℝ) * y i ^ 2 := by
          intro i
          simp [Finset.sum_ite_eq, sq]
        simp_rw [this, ← Finset.mul_sum]
      have hsplit :
          ∑ i : Fin n, ∑ j : Fin n, (δ i j + (if i = j then (n : ℝ) else 0)) * (y i * y j)
          = (∑ i : Fin n, ∑ j : Fin n, δ i j * (y i * y j))
            + (∑ i : Fin n, ∑ j : Fin n, (if i = j then (n : ℝ) else 0) * (y i * y j)) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      linarith
    rw [hschur]
    by_cases hy : y = 0
    · have hx0 : x0 ≠ 0 := by
        intro h0
        apply hx
        ext k
        refine Fin.cases h0 (fun i => ?_) k
        exact congrFun hy i
      have hby : dotProduct b y = 0 := by simp [hy]
      have hCy : dotProduct y (C.mulVec y) = 0 := by simp [hy]
      rw [hby, hCy]
      simp only [zero_div, add_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
      exact mul_pos hpR (sq_pos_of_ne_zero hx0)
    · have hA'y : 0 < dotProduct y (A'R.mulVec y) := by
        simpa only [star_trivial] using hA'_pos.dotProduct_mulVec_pos hy
      have hterm0 : 0 ≤ (p : ℝ) * (x0 + dotProduct b y / (p : ℝ)) ^ 2 := by positivity
      linarith

private lemma sin_cos_sum_identity (X Y : ℝ) :
    Real.sin X * Real.cos X + Real.sin (X + Y) * Real.cos (X + Y)
    = Real.sin (2 * X + Y) * Real.cos Y := by
  have h1 : 2 * X + Y = X + (X + Y) := by ring
  rw [h1]
  simp only [Real.sin_add, Real.cos_add]
  have hY : Real.sin Y ^ 2 + Real.cos Y ^ 2 = 1 := Real.sin_sq_add_cos_sq Y
  linear_combination -(Real.sin X * Real.cos X) * hY

private lemma sin_cos_diff_identity (X Y : ℝ) :
    Real.sin (X + Y) * Real.cos (X + Y) - Real.sin X * Real.cos X + 2 * Real.sin Y * Real.cos Y
    = Real.sin Y * (Real.cos (2 * X + Y) + 2 * Real.cos Y) := by
  have h1 : 2 * X + Y = X + (X + Y) := by ring
  rw [h1]
  simp only [Real.sin_add, Real.cos_add]
  have hY : Real.sin Y ^ 2 + Real.cos Y ^ 2 = 1 := Real.sin_sq_add_cos_sq Y
  linear_combination (Real.sin X * Real.cos X) * hY

private lemma hasDerivAt_sin_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => Real.sin (f t) ^ 2) (2 * Real.sin (f x) * Real.cos (f x) * f') x := by
  have h := (hf.sin).mul (hf.sin)
  have hfun : (fun t => Real.sin (f t) ^ 2) = (fun t => Real.sin (f t) * Real.sin (f t)) := by
    ext t; ring
  rw [hfun]
  convert h using 1
  ring

private lemma deriv_yPlusSqAB_a (r ξ : ℝ) :
    HasDerivAt (fun x => yPlusSqAB x (gapB r ξ))
      (-(8 * Real.pi / 9) * Real.sin (Real.pi * r) * Real.cos (Real.pi * gapB r ξ))
      (gapA r ξ) := by
  unfold yPlusSqAB
  have ha1 : HasDerivAt (fun x => Real.pi * x) Real.pi (gapA r ξ) := by
    simpa using (hasDerivAt_id (gapA r ξ)).const_mul Real.pi
  have ha2 : HasDerivAt (fun x => Real.pi * (x + gapB r ξ)) Real.pi (gapA r ξ) := by
    simpa using ((hasDerivAt_id (gapA r ξ)).add_const (gapB r ξ)).const_mul Real.pi
  have hs1 := hasDerivAt_sin_sq ha1
  have hs2 : HasDerivAt (fun _ : ℝ => Real.sin (Real.pi * gapB r ξ) ^ 2) 0 (gapA r ξ) :=
    hasDerivAt_const _ _
  have hs3 := hasDerivAt_sin_sq ha2
  have hcomb := (hasDerivAt_const (gapA r ξ) (1 : ℝ)).sub
    (((hs1.add hs2).add hs3).const_mul (4 / 9 : ℝ))
  convert hcomb using 1
  have hr : Real.pi * r = 2 * (Real.pi * gapA r ξ) + Real.pi * gapB r ξ := by
    simp only [gapA, gapB]; ring
  have hab : Real.pi * (gapA r ξ + gapB r ξ) = Real.pi * gapA r ξ + Real.pi * gapB r ξ := by ring
  rw [hr, hab]
  have hid := sin_cos_sum_identity (Real.pi * gapA r ξ) (Real.pi * gapB r ξ)
  linarith [congrArg (fun z => -(8 * Real.pi / 9) * z) hid]

private lemma deriv_yPlusSqAB_xi (r ξ : ℝ) :
    HasDerivAt (fun t => yPlusSqAB (gapA r t) (gapB r t))
      (-(8 * Real.pi * r / 54) * Real.sin (Real.pi * gapB r ξ)
        * (Real.cos (Real.pi * r) + 2 * Real.cos (Real.pi * gapB r ξ)))
      ξ := by
  unfold yPlusSqAB gapA gapB
  have h1 : HasDerivAt (fun t => Real.pi * (r * (3 - t) / 6)) (-(Real.pi * r / 6)) ξ := by
    have hlin : (fun t => Real.pi * (r * (3 - t) / 6))
        = (fun t => (Real.pi * r / 2) + (-(Real.pi * r / 6)) * t) := by
      ext t; ring
    rw [hlin]
    simpa using ((hasDerivAt_id' ξ).const_mul (-(Real.pi * r / 6))).const_add (Real.pi * r / 2)
  have h2 : HasDerivAt (fun t => Real.pi * (r * t / 3)) (Real.pi * r / 3) ξ := by
    have hlin : (fun t => Real.pi * (r * t / 3)) = (fun t => (Real.pi * r / 3) * t) := by
      ext t; ring
    rw [hlin]
    simpa using (hasDerivAt_id' ξ).const_mul (Real.pi * r / 3)
  have h3 : HasDerivAt (fun t => Real.pi * (r * (3 - t) / 6 + r * t / 3)) (Real.pi * r / 6) ξ := by
    have hlin : (fun t => Real.pi * (r * (3 - t) / 6 + r * t / 3))
        = (fun t => (Real.pi * r / 2) + (Real.pi * r / 6) * t) := by
      ext t; ring
    rw [hlin]
    simpa using ((hasDerivAt_id' ξ).const_mul (Real.pi * r / 6)).const_add (Real.pi * r / 2)
  have hs1 := hasDerivAt_sin_sq h1
  have hs2 := hasDerivAt_sin_sq h2
  have hs3 := hasDerivAt_sin_sq h3
  have hcomb := (hasDerivAt_const ξ (1 : ℝ)).sub
    (((hs1.add hs2).add hs3).const_mul (4 / 9 : ℝ))
  convert hcomb using 1
  have hr : Real.pi * r = 2 * (Real.pi * (r * (3 - ξ) / 6)) + Real.pi * (r * ξ / 3) := by ring
  have hab : Real.pi * (r * (3 - ξ) / 6 + r * ξ / 3)
      = Real.pi * (r * (3 - ξ) / 6) + Real.pi * (r * ξ / 3) := by ring
  rw [hr, hab]
  have hid := sin_cos_diff_identity (Real.pi * (r * (3 - ξ) / 6)) (Real.pi * (r * ξ / 3))
  linarith [congrArg (fun z => -(8 * Real.pi * r / 54) * z) hid]

theorem app_B_schur_and_ordered_gap_proof :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      A.IsSymm → AllLowerSchurPivotsPos A → (A.map (Int.cast : ℤ → ℝ)).PosDef) ∧
    (∀ r ξ : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ ξ → ξ ≤ 1 →
      let a := gapA r ξ
      let b := gapB r ξ
      0 ≤ b ∧ b ≤ a ∧ a ≤ 1 - a - b ∧ 2 * a + b = r ∧
      HasDerivAt (fun x => yPlusSqAB x b)
        (-(8 * Real.pi / 9) * Real.sin (Real.pi * r) * Real.cos (Real.pi * b)) a ∧
      HasDerivAt (fun t => yPlusSqAB (gapA r t) (gapB r t))
        (-(8 * Real.pi * r / 54) * Real.sin (Real.pi * b)
          * (Real.cos (Real.pi * r) + 2 * Real.cos (Real.pi * b))) ξ ∧
      -(8 * Real.pi / 9) * Real.sin (Real.pi * r) * Real.cos (Real.pi * b) ≤ 0 ∧
      -(8 * Real.pi * r / 54) * Real.sin (Real.pi * b)
        * (Real.cos (Real.pi * r) + 2 * Real.cos (Real.pi * b)) ≤ 0) ∧
    (∀ a b : ℝ,
      let k1 := 2 * Real.pi * a
      let k2 := -(2 * Real.pi * b)
      let Uc := Real.cos (Real.pi * (a + b))
      let Vc := Real.cos (Real.pi * (a - b))
      3 * (angularHL k1 k2 - angularHS k1 k2)
        = (2 * Vc ^ 2 - 1) * (4 * Uc ^ 2 - 3)
          + 8 * Uc ^ 4 - 8 * Uc ^ 2 + 1
          - 2 * Vc * (4 * Uc ^ 3 - 3 * Uc)) ∧
    (∀ {N : ℕ} (cAtom r0 pCl mZSq : ℝ) (r y : Fin N → ℝ),
      0 < cAtom → (∀ j, |y j| ≤ 1) →
      r0 ≤ 4 * cAtom * mZSq + (∑ j : Fin N, r j * y j) + pCl →
      (r0 - (∑ j : Fin N, |r j|) - pCl) / (4 * cAtom) ≤ mZSq) := by
  refine ⟨lowerSchur_posDef, ?_, ?_, ?_⟩
  · intro r ξ hr0 hr1 hξ0 hξ1
    have hb0 : 0 ≤ gapB r ξ := by unfold gapB; positivity
    have hba : gapB r ξ ≤ gapA r ξ := by unfold gapA gapB; nlinarith
    have h2ab : 2 * gapA r ξ + gapB r ξ = r := by unfold gapA gapB; ring
    have ha1 : gapA r ξ ≤ 1 - gapA r ξ - gapB r ξ := by linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsin_r : 0 ≤ Real.sin (Real.pi * r) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
    have hb_le_third : gapB r ξ ≤ 1 / 3 := by unfold gapB; nlinarith
    have hsin_b : 0 ≤ Real.sin (Real.pi * gapB r ξ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
    have hcos_b_ge : 1 / 2 ≤ Real.cos (Real.pi * gapB r ξ) := by
      have h1 : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi * gapB r ξ) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by linarith) (by nlinarith)
      rw [Real.cos_pi_div_three] at h1
      exact h1
    have hcos_r_ge : -1 ≤ Real.cos (Real.pi * r) := Real.neg_one_le_cos _
    refine ⟨hb0, hba, ha1, h2ab, deriv_yPlusSqAB_a r ξ, deriv_yPlusSqAB_xi r ξ, ?_, ?_⟩
    · have hprod : 0 ≤ (8 * Real.pi / 9) * Real.sin (Real.pi * r) * Real.cos (Real.pi * gapB r ξ) := by
        positivity
      linarith
    · have hbracket : 0 ≤ Real.cos (Real.pi * r) + 2 * Real.cos (Real.pi * gapB r ξ) := by
        linarith
      have hprod : 0 ≤ (8 * Real.pi * r / 54) * Real.sin (Real.pi * gapB r ξ)
          * (Real.cos (Real.pi * r) + 2 * Real.cos (Real.pi * gapB r ξ)) := by
        positivity
      linarith
  · intro a b
    dsimp only
    set P : ℝ := Real.pi * (a - b)
    set Q : ℝ := Real.pi * (a + b)
    have h2k1 : 2 * (2 * Real.pi * a) = 2 * Q + 2 * P := by simp only [P, Q]; ring
    have h2k2 : 2 * (-(2 * Real.pi * b)) = 2 * P - 2 * Q := by simp only [P, Q]; ring
    have h2diff : 2 * (2 * Real.pi * a - (-(2 * Real.pi * b))) = 2 * (2 * Q) := by
      simp only [Q]; ring
    have hsum : 2 * Real.pi * a + (-(2 * Real.pi * b)) = 2 * P := by simp only [P]; ring
    have h3a : 2 * (2 * Real.pi * a) - (-(2 * Real.pi * b)) = (2 * Q + Q) + P := by
      simp only [P, Q]; ring
    have h3b : 2 * Real.pi * a - 2 * (-(2 * Real.pi * b)) = (2 * Q + Q) - P := by
      simp only [P, Q]; ring
    unfold angularHL angularHS
    rw [h3a, h3b, h2k1, h2k2, h2diff, hsum]
    rw [Real.cos_add (2 * Q) (2 * P), Real.cos_sub (2 * P) (2 * Q)]
    rw [Real.cos_add (2 * Q + Q) P, Real.cos_sub (2 * Q + Q) P]
    rw [Real.cos_add (2 * Q) Q, Real.cos_two_mul (2 * Q)]
    rw [Real.cos_two_mul Q, Real.sin_two_mul Q, Real.cos_two_mul P]
    have hQ : Real.sin Q ^ 2 + Real.cos Q ^ 2 = 1 := Real.sin_sq_add_cos_sq Q
    linear_combination (4 * Real.cos P * Real.cos Q) * hQ
  · intro N cAtom r0 pCl mZSq r y hc hy hr0
    have hsum : ∑ j : Fin N, r j * y j ≤ ∑ j : Fin N, |r j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc r j * y j ≤ |r j * y j| := le_abs_self _
        _ = |r j| * |y j| := abs_mul _ _
        _ ≤ |r j| * 1 := mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
        _ = |r j| := mul_one _
    rw [div_le_iff₀ (by linarith)]
    linarith

end HoneycombXY
