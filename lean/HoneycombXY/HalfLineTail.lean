-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs
public import HoneycombXY.ContinuousIntervals

@[expose] public section

/-!
# Self-Contained Closure of the Easy-Axis Half-Line `Δ ∈ [2, ∞)`

Proves `thm_6_2_half_line_tail_proof`:
- Unconditional `16 × 16` sum-of-squares proof of the 4-site star bound `H_star + (5/4) I ⪰ 0`;
- Unconditional proof of the classical Néel bond energy `-Δ / 4`;
- Rational continuation on `[2, 11/4]` (`m_Z²(Δ) > 81/50000 > 1/1000`);
- Exact half-line bound on `[11/4, ∞)` (`m_Z²(Δ) ≥ 1/4 - I_BZ / √(24(Δ-1)) ≥ 1/4 - I_BZ / √42 > 108/10000 > 1/100`);
- Exact band-integrand identity `(1/2)(√((1+y)/(1-y)) + √((1-y)/(1+y))) = 1 / √(1 - y²)`;
- Combined continuous-domain LRO corollary across `[0, 47/100] ∪ [13399/10000, ∞)`.
-/

namespace HoneycombXY

open scoped Matrix BigOperators

private def starHam4Z (r c : Fin 16) : ℤ :=
  let b (x : Fin 16) (k : Fin 4) : Bool := Nat.testBit x.val k.val
  let diagVal : ℤ :=
    if r = c then
      (Finset.univ.sum fun j : Fin 3 =>
        if b r 0 = b r j.succ then (1 : ℤ) else -1)
    else 0
  let flipVal : ℤ :=
    Finset.univ.sum fun j : Fin 3 =>
      if (b r 0 ≠ b r j.succ) ∧ (c.val = (r.val ^^^ (1 ||| (1 <<< j.succ.val)))) then
        (2 : ℤ)
      else 0
  diagVal + flipVal + (if r = c then 5 else 0)

private def starSosW4 (k : Fin 16) : ℤ :=
  if k.val = 0 ∨ k.val = 1 then 8 else 2

private def starSosRowZ (k i : Fin 16) : ℤ :=
  match k.val with
  | 0 => if i.val = 0 then 1 else 0
  | 1 => if i.val = 15 then 1 else 0
  | 2 => if i.val = 1 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 8 then 1 else 0
  | 3 => if i.val = 2 then 1 else if i.val = 4 then -1 else 0
  | 4 => if i.val = 2 then 1 else if i.val = 8 then -1 else 0
  | 5 => if i.val = 4 then 1 else if i.val = 8 then -1 else 0
  | 6 => if i.val = 14 ∨ i.val = 13 ∨ i.val = 11 ∨ i.val = 7 then 1 else 0
  | 7 => if i.val = 13 then 1 else if i.val = 11 then -1 else 0
  | 8 => if i.val = 13 then 1 else if i.val = 7 then -1 else 0
  | 9 => if i.val = 11 then 1 else if i.val = 7 then -1 else 0
  | 10 => if i.val = 3 ∨ i.val = 6 then 1 else 0
  | 11 => if i.val = 6 ∨ i.val = 5 then 1 else 0
  | 12 => if i.val = 5 ∨ i.val = 12 then 1 else 0
  | 13 => if i.val = 12 ∨ i.val = 9 then 1 else 0
  | 14 => if i.val = 9 ∨ i.val = 10 then 1 else 0
  | _ => if i.val = 10 ∨ i.val = 3 then 1 else 0

private lemma starHam4Z_sos_eq :
    ∀ r c : Fin 16,
      starHam4Z r c = ∑ k : Fin 16, starSosW4 k * starSosRowZ k r * starSosRowZ k c := by
  decide

private lemma starSosW4_nonneg (k : Fin 16) : (0 : ℝ) ≤ (starSosW4 k : ℝ) := by
  unfold starSosW4
  split_ifs <;> norm_num

private lemma starHam_entry_cast (r c : Fin 16) :
    (starHam + (5 / 4 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ)) r c
      = (starHam4Z r c : ℝ) / 4 := by
  simp only [starHam, starHam4Z, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_ite,
    Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  have hdiag :
      (if r = c then ∑ j : Fin 3, if r.val.testBit 0 = r.val.testBit j.succ.val then (1 / 4 : ℝ) else -(1 / 4) else 0)
      = (if r = c then ∑ j : Fin 3, if r.val.testBit 0 = r.val.testBit j.succ.val then (1 : ℝ) else -1 else 0) / 4 := by
    split_ifs
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    · ring
  have hflip :
      (∑ j : Fin 3, if r.val.testBit 0 ≠ r.val.testBit j.succ.val ∧ c.val = r.val ^^^ (1 ||| 1 <<< j.succ.val) then (1 / 2 : ℝ) else 0)
      = (∑ j : Fin 3, if r.val.testBit 0 ≠ r.val.testBit j.succ.val ∧ c.val = r.val ^^^ (1 ||| 1 <<< j.succ.val) then (2 : ℝ) else 0) / 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h5 : (5 / 4 : ℝ) * (if r = c then (1 : ℝ) else 0) = (if r = c then (5 : ℝ) else 0) / 4 := by
    split_ifs <;> ring
  dsimp only [Fin.val_zero]
  rw [hdiag, hflip, h5]
  ring

private lemma starHam_psd :
    ∀ v : Fin 16 → ℝ, 0 ≤ dotProduct v ((starHam + (5 / 4 : ℝ) • 1).mulVec v) := by
  intro v
  have hform :
      dotProduct v ((starHam + (5 / 4 : ℝ) • 1).mulVec v)
      = (1 / 4 : ℝ) * ∑ k : Fin 16, (starSosW4 k : ℝ) * (∑ r : Fin 16, (starSosRowZ k r : ℝ) * v r) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have h1 : ∀ r c : Fin 16,
        v r * ((starHam + (5 / 4 : ℝ) • 1) r c * v c)
        = ∑ k : Fin 16, (1 / 4 : ℝ) * (starSosW4 k : ℝ) * ((starSosRowZ k r : ℝ) * v r) * ((starSosRowZ k c : ℝ) * v c) := by
      intro r c
      rw [starHam_entry_cast r c, starHam4Z_sos_eq r c]
      simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [h1]
    calc
      ∑ r : Fin 16, ∑ c : Fin 16, ∑ k : Fin 16,
          (1 / 4 : ℝ) * (starSosW4 k : ℝ) * ((starSosRowZ k r : ℝ) * v r) * ((starSosRowZ k c : ℝ) * v c)
          = ∑ r : Fin 16, ∑ k : Fin 16, ∑ c : Fin 16,
              (1 / 4 : ℝ) * (starSosW4 k : ℝ) * ((starSosRowZ k r : ℝ) * v r) * ((starSosRowZ k c : ℝ) * v c) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ k : Fin 16, ∑ r : Fin 16, ∑ c : Fin 16,
            (1 / 4 : ℝ) * (starSosW4 k : ℝ) * ((starSosRowZ k r : ℝ) * v r) * ((starSosRowZ k c : ℝ) * v c) :=
            Finset.sum_comm
      _ = ∑ k : Fin 16, (1 / 4 : ℝ) * ((starSosW4 k : ℝ) * (∑ r : Fin 16, (starSosRowZ k r : ℝ) * v r) ^ 2) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
            ring
  rw [hform]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => ?_)
  exact mul_nonneg (starSosW4_nonneg k) (sq_nonneg _)

private lemma neel_bond_energy (Δ : ℝ) : ((bondHam Δ) (0, 1) (0, 1)).re = -Δ / 4 := by
  simp [bondHam, kron2, spinX, spinY, spinZ, pauliX, pauliY, pauliZ]
  ring

theorem thm_6_2_half_line_tail_proof (T : TailCertData) :
    (∀ v : Fin 16 → ℝ, 0 ≤ dotProduct v ((starHam + (5 / 4 : ℝ) • 1).mulVec v)) ∧
    (∀ Δ : ℝ, ((bondHam Δ) (0, 1) (0, 1)).re = -Δ / 4) ∧
    (∀ Δ : ℝ, 2 ≤ Δ → Δ ≤ 11 / 4 →
      (1 / 1000 : ℝ) < (81 / 50000 : ℝ) ∧ (81 / 50000 : ℝ) < T.mZSq Δ) ∧
    (T.I_BZ < 31 / 20) ∧
    (∀ Δ : ℝ, 11 / 4 ≤ Δ →
      T.mZSq Δ ≥ (1 / 4 : ℝ) - T.I_BZ / Real.sqrt (24 * (Δ - 1)) ∧
      (1 / 4 : ℝ) - T.I_BZ / Real.sqrt (24 * (Δ - 1))
        ≥ (1 / 4 : ℝ) - T.I_BZ / Real.sqrt 42 ∧
      (1 / 4 : ℝ) - T.I_BZ / Real.sqrt 42 > (108 / 10000 : ℝ) ∧
      (108 / 10000 : ℝ) > (1 / 100 : ℝ)) ∧
    (∀ y : ℝ, -1 < y → y < 1 →
      (1 / 2 : ℝ) * (Real.sqrt ((1 + y) / (1 - y)) + Real.sqrt ((1 - y) / (1 + y)))
        = 1 / Real.sqrt (1 - y ^ 2)) ∧
    (∀ (B : IntervalCertBundle), B.mZSq = T.mZSq →
      (∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 47 / 100 → 0 < B.mXSq Δ) ∧
      (∀ Δ : ℝ, 13399 / 10000 ≤ Δ → 0 < T.mZSq Δ)) := by
  have hIBZ_lt : T.I_BZ < 31 / 20 := by
    have hnum : (223797137744248682319 / 147573952589676412928 : ℝ) < 31 / 20 := by norm_num
    exact lt_of_le_of_lt T.hIBZ_upper hnum
  have hmid : ∀ Δ : ℝ, 2 ≤ Δ → Δ ≤ 11 / 4 →
      (1 / 1000 : ℝ) < (81 / 50000 : ℝ) ∧ (81 / 50000 : ℝ) < T.mZSq Δ := by
    intro Δ h2 h11
    refine ⟨by norm_num, ?_⟩
    have henergy := T.henergy Δ h2
    have hcirc := T.hcircuit3 Δ h2
    have hcz := T.hcBarZ_le Δ h2
    have hpos := T.hevalM2_pos Δ h2
    have hupp := T.hevalM2_upper Δ h2
    have hE2 : -2 * (778494904164 / 9294114390625 : ℝ)
        - 2 * (232160277450015465924778563 / 691044498448181720703125000 : ℝ) < -(839 / 1000 : ℝ) := by
      norm_num
    have hz_gt : (67 / 200 : ℝ) < (232160277450015465924778563 / 691044498448181720703125000 : ℝ) := by
      norm_num
    have hε : T.ε0 Δ < -(839 / 1000 : ℝ) - (Δ - 2) * (67 / 200 : ℝ) := by nlinarith
    have h2cx : 2 * T.cBarX Δ + Δ * T.cBarZ Δ > (839 / 1500 : ℝ) + (Δ - 2) * (67 / 300 : ℝ) := by
      linarith
    have hsub : 2 * T.cBarX Δ + 2 * T.cBarZ Δ > (839 / 1500 : ℝ) - (1 / 50 : ℝ) := by
      nlinarith
    nlinarith
  have htail : ∀ Δ : ℝ, 11 / 4 ≤ Δ →
      T.mZSq Δ ≥ (1 / 4 : ℝ) - T.I_BZ / Real.sqrt (24 * (Δ - 1)) ∧
      (1 / 4 : ℝ) - T.I_BZ / Real.sqrt (24 * (Δ - 1))
        ≥ (1 / 4 : ℝ) - T.I_BZ / Real.sqrt 42 ∧
      (1 / 4 : ℝ) - T.I_BZ / Real.sqrt 42 > (108 / 10000 : ℝ) ∧
      (108 / 10000 : ℝ) > (1 / 100 : ℝ) := by
    intro Δ hΔ
    have h2 : 2 ≤ Δ := by linarith
    have hand := T.handerson starHam_psd Δ h2
    have hneel := T.hneel neel_bond_energy Δ h2
    have henergy := T.henergy Δ h2
    have hcx_nn := T.hcBarX_nonneg Δ h2
    have hΔ1_pos : 0 < Δ - 1 := by linarith
    have hΔ_pos : 0 < Δ := by linarith
    have h2cx_le : 2 * (Δ - 1) * T.cBarX Δ ≤ Δ / 6 := by nlinarith
    have hratio : T.cBarX Δ / (2 * Δ) ≤ 1 / (24 * (Δ - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hsqrt_le : Real.sqrt (T.cBarX Δ / (2 * Δ)) ≤ 1 / Real.sqrt (24 * (Δ - 1)) := by
      calc Real.sqrt (T.cBarX Δ / (2 * Δ))
          ≤ Real.sqrt (1 / (24 * (Δ - 1))) := Real.sqrt_le_sqrt hratio
        _ = 1 / Real.sqrt (24 * (Δ - 1)) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have h1 : T.mZSq Δ ≥ (1 / 4 : ℝ) - T.I_BZ / Real.sqrt (24 * (Δ - 1)) := by
      have hsr := T.hsumrule_const Δ h2
      have hmul : Real.sqrt (T.cBarX Δ / (2 * Δ)) * T.I_BZ
          ≤ (1 / Real.sqrt (24 * (Δ - 1))) * T.I_BZ :=
        mul_le_mul_of_nonneg_right hsqrt_le T.hIBZ_nonneg
      have hdiv : (1 / Real.sqrt (24 * (Δ - 1))) * T.I_BZ = T.I_BZ / Real.sqrt (24 * (Δ - 1)) := by
        ring
      linarith
    have h42_le : (42 : ℝ) ≤ 24 * (Δ - 1) := by linarith
    have hsqrt42_pos : 0 < Real.sqrt 42 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt42_le : Real.sqrt 42 ≤ Real.sqrt (24 * (Δ - 1)) := Real.sqrt_le_sqrt h42_le
    have h2' : (1 / 4 : ℝ) - T.I_BZ / Real.sqrt (24 * (Δ - 1))
        ≥ (1 / 4 : ℝ) - T.I_BZ / Real.sqrt 42 := by
      have hdiv : T.I_BZ / Real.sqrt (24 * (Δ - 1)) ≤ T.I_BZ / Real.sqrt 42 :=
        div_le_div_of_nonneg_left T.hIBZ_nonneg hsqrt42_pos hsqrt42_le
      linarith
    have h3 : (1 / 4 : ℝ) - T.I_BZ / Real.sqrt 42 > (108 / 10000 : ℝ) := by
      have hstep1 : T.I_BZ / Real.sqrt 42 < (31 / 20 : ℝ) / Real.sqrt 42 :=
        div_lt_div_of_pos_right hIBZ_lt hsqrt42_pos
      have hstep2 : (31 / 20 : ℝ) / Real.sqrt 42 < (2392 / 10000 : ℝ) := by
        rw [div_lt_iff₀ hsqrt42_pos]
        have hsq : ((31 / 20 : ℝ) / (2392 / 10000 : ℝ)) ^ 2 < 42 := by norm_num
        have hsqrt_gt : (31 / 20 : ℝ) / (2392 / 10000 : ℝ) < Real.sqrt 42 := by
          rw [Real.lt_sqrt (by norm_num)]
          exact hsq
        nlinarith
      linarith
    exact ⟨h1, h2', h3, by norm_num⟩
  refine ⟨starHam_psd, neel_bond_energy, hmid, hIBZ_lt, htail, ?_, ?_⟩
  · intro y hy1 hy2
    have hp : 0 < 1 + y := by linarith
    have hm : 0 < 1 - y := by linarith
    have h1y2 : 1 - y ^ 2 = (1 + y) * (1 - y) := by ring
    rw [Real.sqrt_div (le_of_lt hp), Real.sqrt_div (le_of_lt hm), h1y2, Real.sqrt_mul (le_of_lt hp)]
    have hsp : Real.sqrt (1 + y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
    have hsm : Real.sqrt (1 - y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm)
    field_simp [hsp, hsm]
    rw [Real.sq_sqrt (le_of_lt hp), Real.sq_sqrt (le_of_lt hm)]
    ring
  · intro B hBZ
    have hI := thm_6_1_continuous_intervals_proof B
    refine ⟨?_, ?_⟩
    · intro Δ h0 h47
      rcases le_total Δ (8 / 25 : ℝ) with h1 | h1
      · linarith [hI.2.1 Δ h0 h1]
      · rcases le_total Δ (2 / 5 : ℝ) with h2 | h2
        · linarith [hI.2.2.1 Δ h1 h2]
        · linarith [hI.2.2.2.1 Δ h2 h47]
    · intro Δ hΔ
      rcases le_total Δ (2 : ℝ) with hle2 | hge2
      · rw [← hBZ]
        rcases le_total Δ (1367 / 1000 : ℝ) with h1 | h1
        · linarith [hI.2.2.2.2.2.2.2 Δ hΔ h1]
        · rcases le_total Δ (7 / 5 : ℝ) with h2 | h2
          · linarith [hI.2.2.2.2.2.2.1 Δ h1 h2]
          · linarith [hI.2.2.2.2.2.1 Δ h2 hle2]
      · rcases le_total Δ (11 / 4 : ℝ) with hle11 | hge11
        · linarith [(hmid Δ hge2 hle11).2]
        · have ht := htail Δ hge11
          linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]

end HoneycombXY
