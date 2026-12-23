-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.ClusterPositive

/-!
# The matrix of a certificate in the form of the paper

* `SegmentRecord.witnessAt_eq`: the matrix is
  `W - A(Δ) - μ (2 T_X + Δ T_Z + (2/3) ε(Δ)) + (null terms) - b`.
* `SegmentRecord.sqrt_le_secant`: the line `secant` is above `√(2/Δ)` on the segment.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace HoneycombXXZ

/-! ## The form of the paper -/

namespace Coef

variable {K : Type*} [Field K] [CharZero K]

theorem eval_add (x y : Coef) (Δ σ : K) : (x + y).eval Δ σ = x.eval Δ σ + y.eval Δ σ := by
  simp only [Coef.eval, Prod.fst_add, Prod.snd_add, Rat.cast_add]; ring

theorem eval_sub (x y : Coef) (Δ σ : K) : (x - y).eval Δ σ = x.eval Δ σ - y.eval Δ σ := by
  simp only [Coef.eval, Prod.fst_sub, Prod.snd_sub, Rat.cast_sub]; ring

theorem eval_neg (x : Coef) (Δ σ : K) : (-x).eval Δ σ = -x.eval Δ σ := by
  simp only [Coef.eval, Prod.fst_neg, Prod.snd_neg, Rat.cast_neg]; ring

theorem eval_smul (q : ℚ) (x : Coef) (Δ σ : K) : (q • x).eval Δ σ = q * x.eval Δ σ := by
  simp only [Coef.eval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Rat.cast_mul]; ring

end Coef

namespace SegmentRecord

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem termSum_append (L M : List (LocalTerm (Fin 12) × Coef)) (Δ σ : K) :
    termSum (L ++ M) Δ σ = termSum L Δ σ + termSum M Δ σ := by
  simp only [termSum, List.map_append, List.sum_append]

theorem pairSign_bond : ∀ p ∈ clusterBonds, pairSign p = -1 := by decide +kernel

theorem length_clusterBonds : clusterBonds.length = 12 := by decide +kernel

/-- The mean over the bonds with a coefficient is a multiple of `T_X` or `T_Z`. -/
theorem termSum_bondMean (a : Comp) (c : Coef) (Δ σ : K) :
    termSum (shellMean a 4 c) Δ σ = c.eval Δ σ • ((-1 / 48 : ℚ) •
      (clusterBonds.map fun p => (pairTerm a p).matrix.map (Int.cast : ℤ → ℚ)).sum).map
        (Rat.cast : ℚ → K) := by
  have h1 : shellMean a 4 c = clusterBonds.map fun p => (pairTerm a p, (-1 / 48 : ℚ) • c) := by
    have hlen : (shellPairs 4).length = 12 := length_clusterBonds
    unfold shellMean clusterBonds
    refine List.map_congr_left fun p hp => ?_
    rw [pairSign_bond p hp, hlen]
    norm_num
  rw [h1]
  ext s t
  simp only [termSum, list_sum_apply, List.map_map, Function.comp_def, Matrix.smul_apply, map_apply,
    smul_eq_mul, Coef.eval_smul]
  rw [Rat.cast_mul, Rat.cast_list_sum, List.map_map, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  simp only [Function.comp_apply, Rat.cast_intCast]
  ring

variable (r : SegmentRecord)

/-- The static functional `W` of the certificate: the staggered correlations up to the fourth shell
with the coefficients of the polynomial weight, and the difference of the two harmonics. -/
def staticPart (Δ σ : K) : Matrix ClusterConf ClusterConf K :=
  ((r.shellWeight 0 / 4 : ℚ) : K) • (1 : Matrix ClusterConf ClusterConf K)
    + termSum r.staticTerms Δ σ + termSum r.angleTerms Δ σ

/-- **The matrix in the form of the paper**: the static functional, minus the cap operator, minus
`μ` times the energy expression, plus the observables with expectation zero, minus the lower bound. -/
theorem witnessAt_eq (Δ σ : K) :
    r.witnessAt Δ σ = r.staticPart Δ σ
      - (r.capConst.eval Δ σ • (1 : Matrix ClusterConf ClusterConf K)
          + r.capX.eval Δ σ • averageX.map (Rat.cast : ℚ → K)
          + r.capZ.eval Δ σ • averageZ.map (Rat.cast : ℚ → K))
      - (r.muQ : K) • ((2 : K) • averageX.map (Rat.cast : ℚ → K)
          + Δ • averageZ.map (Rat.cast : ℚ → K)
          + (2 / 3 * ((r.energyConst : K) + (r.energySlope : K) * Δ)) •
            (1 : Matrix ClusterConf ClusterConf K))
      + (termSum r.pairNullTerms Δ σ + termSum r.fourNullTerms Δ σ) + r.stationarySum Δ
      - (r.target : K) • (1 : Matrix ClusterConf ClusterConf K) := by
  have hX : ∀ c : Coef, termSum (shellMean .X 4 c) Δ σ
      = c.eval Δ σ • averageX.map (Rat.cast : ℚ → K) := fun c => termSum_bondMean .X c Δ σ
  have hZ : ∀ c : Coef, termSum (shellMean .Z 4 c) Δ σ
      = c.eval Δ σ • averageZ.map (Rat.cast : ℚ → K) := fun c => termSum_bondMean .Z c Δ σ
  have hconst : r.constant.eval Δ σ = ((r.shellWeight 0 / 4 : ℚ) : K) - r.target
      - r.capConst.eval Δ σ
      - r.muQ * (2 / 3 * ((r.energyConst : K) + (r.energySlope : K) * Δ)) := by
    rw [constant, Coef.eval_sub, Coef.eval_sub, Coef.eval_smul]
    simp only [Coef.eval, energy, Rat.cast_sub, Rat.cast_zero, Rat.cast_mul]
    push_cast
    ring
  have h1 : Coef.eval ((-2 * r.muQ, 0, 0) : Coef) Δ σ = -(2 * (r.muQ : K)) := by
    simp only [Coef.eval]; push_cast; ring
  have h2 : Coef.eval ((0, -r.muQ, 0) : Coef) Δ σ = -((r.muQ : K) * Δ) := by
    simp only [Coef.eval]; push_cast; ring
  rw [witnessAt, localTerms, hconst]
  simp only [termSum_append, capTerms, energyTerms, hX, hZ, Coef.eval_neg, h1, h2, staticPart]
  module

/-! ## The line above the square root -/

/-- The scale at an end point is an upper bound of `√(2/Δ)`. -/
theorem two_le_capScale_sq {Δ : ℚ} (hΔ : 0 < Δ) : 2 ≤ (capScale Δ) ^ 2 * Δ := by
  by_cases h2 : Δ = 2
  · simp [capScale, h2]
  rw [capScale, ite_eq_right_of_eq_false _ _ (by simp [h2])]
  set n : ℕ := 2 * 10 ^ 20 * Δ.den / Δ.num.toNat with hn
  have hnum : 0 < Δ.num.toNat := by
    have := Rat.num_pos.mpr hΔ
    omega
  have h3 : 2 * 10 ^ 20 * Δ.den < Δ.num.toNat * (n + 1) := Nat.lt_mul_div_succ _ hnum
  have h4 : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have h5 : 2 * 10 ^ 20 * Δ.den ≤ Δ.num.toNat * (Nat.sqrt n + 1) ^ 2 :=
    h3.le.trans (Nat.mul_le_mul_left _ h4)
  have h6 : (2 : ℚ) * 10 ^ 20 * Δ.den ≤ (Δ.num.toNat : ℚ) * ((Nat.sqrt n + 1 : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast h5
  have hden : (0 : ℚ) < Δ.den := by exact_mod_cast Δ.pos
  have hcast : (Δ.num.toNat : ℚ) = Δ * Δ.den := by
    have h7 : ((Δ.num.toNat : ℤ) : ℚ) = Δ.num := by
      rw [Int.toNat_of_nonneg (Rat.num_pos.mpr hΔ).le]
    rw [← Int.cast_natCast, h7, Rat.mul_den_eq_num]
  rw [hcast] at h6
  have h8 : (2 : ℚ) * 10 ^ 20 ≤ Δ * ((Nat.sqrt n + 1 : ℕ) : ℚ) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hden
    linarith
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem capScale_pos (Δ : ℚ) : 0 < capScale Δ := by
  unfold capScale
  split_ifs
  · norm_num
  · positivity

/-- The tangent of `t ↦ √(2/t)` at `Δ` is below the function. -/
theorem tangent_le {p q t Δ : ℝ} (hp : 0 < p) (hq : 0 < q) (hΔ : 0 < Δ)
    (hpt : 2 ≤ p ^ 2 * t) (hqΔ : q ^ 2 * Δ = 2) : q * (3 / 2 - t / (2 * Δ)) ≤ p := by
  have h1 : 1 / (2 * Δ) = q ^ 2 / 4 := by
    field_simp; linarith
  have h2 : t / (2 * Δ) = t * q ^ 2 / 4 := by
    rw [div_eq_mul_one_div, h1]; ring
  have h3 : 2 / p ^ 2 ≤ t := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h4 : q ^ 3 * (2 / p ^ 2) ≤ q ^ 3 * t := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 0 ≤ (p - q) ^ 2 * (2 * p + q) / (2 * p ^ 2) := by positivity
  have h6 : (p - q) ^ 2 * (2 * p + q) / (2 * p ^ 2) = p - q * 3 / 2 + q ^ 3 * (2 / p ^ 2) / 4 := by
    field_simp; ring
  rw [h2]
  linarith

/-- **The line through the scales at the ends is above `√(2/Δ)` on the whole segment.** -/
theorem sqrt_le_secant (hpos : 0 < r.lo) (hlt : r.lo < r.hi) {Δ : ℝ} (hlo : (r.lo : ℝ) ≤ Δ)
    (hhi : Δ ≤ r.hi) : Real.sqrt (2 / Δ) ≤ r.secant Δ := by
  have hlo0 : (0 : ℝ) < r.lo := by exact_mod_cast hpos
  have hΔ : 0 < Δ := hlo0.trans_le hlo
  have hwidth : (0 : ℝ) < r.hi - r.lo := by rw [sub_pos]; exact_mod_cast hlt
  set q := Real.sqrt (2 / Δ) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hqΔ : q ^ 2 * Δ = 2 := by
    rw [hq, Real.sq_sqrt (by positivity)]; field_simp
  have h1 : q * (3 / 2 - r.lo / (2 * Δ)) ≤ capScale r.lo :=
    tangent_le (by exact_mod_cast capScale_pos r.lo) hq0 hΔ
      (by exact_mod_cast two_le_capScale_sq hpos) hqΔ
  have h2 : q * (3 / 2 - r.hi / (2 * Δ)) ≤ capScale r.hi :=
    tangent_le (by exact_mod_cast capScale_pos r.hi) hq0 hΔ
      (by exact_mod_cast two_le_capScale_sq (hpos.trans hlt)) hqΔ
  set b : ℝ := (Δ - r.lo) / (r.hi - r.lo) with hb
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hwidth.le
  have hb1 : b ≤ 1 := by rw [hb, div_le_one hwidth]; linarith
  have hΔb : (1 - b) * r.lo + b * r.hi = Δ := by
    rw [hb]; field_simp; ring
  have h3 : r.secant Δ = (1 - b) * (capScale r.lo : ℝ) + b * (capScale r.hi : ℝ) := by
    rw [secant, ← hb]; ring
  have h4 : (1 - b) * (q * (3 / 2 - r.lo / (2 * Δ))) + b * (q * (3 / 2 - r.hi / (2 * Δ))) = q := by
    have h5 : (1 - b) * (q * (3 / 2 - r.lo / (2 * Δ))) + b * (q * (3 / 2 - r.hi / (2 * Δ)))
        = q * (3 / 2 - ((1 - b) * r.lo + b * r.hi) / (2 * Δ)) := by ring
    rw [h5, hΔb]
    field_simp; ring
  rw [h3, ← h4]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hb0)

end SegmentRecord

end HoneycombXXZ
