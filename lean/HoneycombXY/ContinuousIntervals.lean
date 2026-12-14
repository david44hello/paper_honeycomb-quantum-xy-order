-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs

@[expose] public section

/-!
# Continuous-Interval Long-Range Order Across `[0, 47/100] ∪ [13399/10000, 2]`

Proves `thm_6_1_continuous_intervals_proof`:
- Point-witness deduction at `Δ = 0` and `Δ = 2`;
- Affine positive-definite continuation on easy-plane segments;
- Algebraic convexity of `√(2/Δ)` and linear upper secant continuation on easy-axis segments;
- Piecewise stitching across all 10 certified anisotropy segments.
-/

namespace HoneycombXY

open scoped Matrix

private lemma pointWitness6_lt {N : ℕ} (W : PointWitness6 N) : W.b < W.mSqVal := by
  have hpos : 0 < W.evalM := W.heval_pos W.hPos
  have hmu : 0 ≤ W.μ * W.energyGain := mul_nonneg W.hμ_nonneg W.henergy_nonneg
  linarith [W.heval_upper]

private lemma posDef_affine_segment {N : ℕ} (M0 M1 : Matrix (Fin N) (Fin N) ℝ)
    {ΔL ΔR Δ : ℝ} (hL : ΔL ≤ Δ) (hR : Δ ≤ ΔR)
    (hPosL : (M0 + ΔL • M1).PosDef) (hPosR : (M0 + ΔR • M1).PosDef) :
    (M0 + Δ • M1).PosDef := by
  rcases eq_or_lt_of_le (le_trans hL hR) with heq | hlt
  · have hΔ : Δ = ΔL := by linarith
    simpa only [hΔ] using hPosL
  · set t : ℝ := (Δ - ΔL) / (ΔR - ΔL)
    set s : ℝ := 1 - t
    have hden : 0 < ΔR - ΔL := sub_pos.mpr hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hL) (le_of_lt hden)
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hs0 : 0 ≤ s := by linarith
    have hcomb : M0 + Δ • M1 = s • (M0 + ΔL • M1) + t • (M0 + ΔR • M1) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, s, t]
      field_simp [ne_of_gt hden]
      ring
    rw [hcomb, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      have h1 : (M0 + ΔL • M1) j i = (M0 + ΔL • M1) i j := by
        simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hPosL.1 i) j
      have h2 : (M0 + ΔR • M1) j i = (M0 + ΔR • M1) i j := by
        simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hPosR.1 i) j
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, star_trivial]
      have h1' : M0 j i + ΔL * M1 j i = M0 i j + ΔL * M1 i j := by
        simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h1
      have h2' : M0 j i + ΔR * M1 j i = M0 i j + ΔR * M1 i j := by
        simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h2
      rw [h1', h2']
    · intro x hx
      rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul]
      simp only [smul_eq_mul]
      have hqL : 0 < dotProduct x ((M0 + ΔL • M1).mulVec x) := by
        simpa only [star_trivial] using hPosL.dotProduct_mulVec_pos hx
      have hqR : 0 < dotProduct x ((M0 + ΔR • M1).mulVec x) := by
        simpa only [star_trivial] using hPosR.dotProduct_mulVec_pos hx
      have hst : s + t = 1 := by simp only [s]; ring
      rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
      · have ht_one : t = 1 := by linarith
        rw [← hs_zero, ht_one]
        linarith
      · have h1 : 0 < s * dotProduct x ((M0 + ΔL • M1).mulVec x) := mul_pos hs_pos hqL
        have h2 : 0 ≤ t * dotProduct x ((M0 + ΔR • M1).mulVec x) := mul_nonneg ht0 (le_of_lt hqR)
        linarith

private lemma sqrt_two_div_le_secant {ΔL ΔR Δ yL yR : ℝ}
    (hΔL : 0 < ΔL) (hlt : ΔL < ΔR) (hL : ΔL ≤ Δ) (hR : Δ ≤ ΔR)
    (hyL : Real.sqrt (2 / ΔL) ≤ yL) (hyR : Real.sqrt (2 / ΔR) ≤ yR) :
    Real.sqrt (2 / Δ) ≤ yL + (yR - yL) * (Δ - ΔL) / (ΔR - ΔL) := by
  have hden : 0 < ΔR - ΔL := sub_pos.mpr hlt
  have hΔR : 0 < ΔR := lt_trans hΔL hlt
  have hΔ : 0 < Δ := lt_of_lt_of_le hΔL hL
  set t : ℝ := (Δ - ΔL) / (ΔR - ΔL)
  set s : ℝ := 1 - t
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hL) (le_of_lt hden)
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hs0 : 0 ≤ s := by linarith
  have hst : s + t = 1 := by simp only [s]; ring
  set u : ℝ := Real.sqrt (2 / ΔL)
  set v : ℝ := Real.sqrt (2 / ΔR)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos (by norm_num) hΔL)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (div_pos (by norm_num) hΔR)
  have hu_sq : u ^ 2 = 2 / ΔL := Real.sq_sqrt (le_of_lt (div_pos (by norm_num) hΔL))
  have hv_sq : v ^ 2 = 2 / ΔR := Real.sq_sqrt (le_of_lt (div_pos (by norm_num) hΔR))
  have hΔL_eq : ΔL = 2 / u ^ 2 := by
    rw [hu_sq]; field_simp [ne_of_gt hΔL]
  have hΔR_eq : ΔR = 2 / v ^ 2 := by
    rw [hv_sq]; field_simp [ne_of_gt hΔR]
  have hΔ_comb : Δ = s * ΔL + t * ΔR := by
    simp only [s, t]; field_simp [ne_of_gt hden]; ring
  have hΔ_uv : Δ = 2 * (s * v ^ 2 + t * u ^ 2) / (u ^ 2 * v ^ 2) := by
    rw [hΔ_comb, hΔL_eq, hΔR_eq]
    field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
  have hpoly : (s * u + t * v) ^ 2 * (s * v ^ 2 + t * u ^ 2) - (s + t) ^ 3 * (u ^ 2 * v ^ 2)
      = s * t * (u - v) ^ 2 * (s * u * (u + 2 * v) + t * v * (2 * u + v)) := by ring
  have hpoly_nn : 0 ≤ s * t * (u - v) ^ 2 * (s * u * (u + 2 * v) + t * v * (2 * u + v)) := by
    positivity
  have hmul_le : u ^ 2 * v ^ 2 ≤ (s * u + t * v) ^ 2 * (s * v ^ 2 + t * u ^ 2) := by
    rw [hst, one_pow, one_mul] at hpoly
    linarith
  have hdenom_pos : 0 < s * v ^ 2 + t * u ^ 2 := by nlinarith [sq_pos_of_pos hu_pos, sq_pos_of_pos hv_pos]
  have hsq_le : 2 / Δ ≤ (s * u + t * v) ^ 2 := by
    have h2div : 2 / Δ = u ^ 2 * v ^ 2 / (s * v ^ 2 + t * u ^ 2) := by
      rw [hΔ_uv]
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos, ne_of_gt hdenom_pos]
    rw [h2div, div_le_iff₀ hdenom_pos]
    exact hmul_le
  have hsqrt_le : Real.sqrt (2 / Δ) ≤ s * u + t * v :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
  have hsec_ge : s * u + t * v ≤ yL + (yR - yL) * (Δ - ΔL) / (ΔR - ΔL) := by
    have hlin : yL + (yR - yL) * (Δ - ΔL) / (ΔR - ΔL) = s * yL + t * yR := by
      simp only [s, t]; field_simp [ne_of_gt hden]; ring
    rw [hlin]
    nlinarith
  exact le_trans hsqrt_le hsec_ge

private lemma easyPlane_segment_lt {N : ℕ} (W : EasyPlaneSegmentWitness N)
    (Δ : ℝ) (hL : W.ΔL ≤ Δ) (hR : Δ ≤ W.ΔR) : W.b < W.mXSq Δ := by
  have hposM : (W.M0 + Δ • W.M1).PosDef :=
    posDef_affine_segment W.M0 W.M1 hL hR W.hPosL W.hPosR
  have heval : 0 < W.evalM Δ := W.heval_pos Δ hL hR hposM
  linarith [W.heval_upper Δ hL hR]

private lemma easyAxis_segment_lt {N : ℕ} (W : EasyAxisSegmentWitness N)
    (Δ : ℝ) (hL : W.ΔL ≤ Δ) (hR : Δ ≤ W.ΔR) : W.b < W.mZSq Δ := by
  have hposM : (W.M0 + Δ • W.M1).PosDef :=
    posDef_affine_segment W.M0 W.M1 hL hR W.hPosL W.hPosR
  have heval : 0 < W.evalM Δ := W.heval_pos Δ hL hR hposM
  have hsec : Real.sqrt (2 / Δ) ≤ W.yL + (W.yR - W.yL) * (Δ - W.ΔL) / (W.ΔR - W.ΔL) :=
    sqrt_two_div_le_secant W.hΔL_pos W.hΔ_lt hL hR W.hyL W.hyR
  have hA_nn : 0 ≤ W.α0 + W.αX * W.cBarX Δ :=
    add_nonneg W.hα0_nonneg (mul_nonneg W.hαX_nonneg (W.hcBarX_nonneg Δ hL hR))
  have hcorr : 0 ≤ (W.yL + (W.yR - W.yL) * (Δ - W.ΔL) / (W.ΔR - W.ΔL) - Real.sqrt (2 / Δ))
      * (W.α0 + W.αX * W.cBarX Δ) :=
    mul_nonneg (sub_nonneg.mpr hsec) hA_nn
  linarith [W.heval_upper Δ hL hR]

theorem thm_6_1_continuous_intervals_proof (B : IntervalCertBundle) :
    ((1 / 100 : ℝ) < B.mXSq 0) ∧
    (∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 8 / 25 → (1 / 1000 : ℝ) < B.mXSq Δ) ∧
    (∀ Δ : ℝ, 8 / 25 ≤ Δ → Δ ≤ 2 / 5 → (1 / 20000 : ℝ) < B.mXSq Δ) ∧
    (∀ Δ : ℝ, 2 / 5 ≤ Δ → Δ ≤ 47 / 100 → (1 / 100000 : ℝ) < B.mXSq Δ) ∧
    ((1 / 25 : ℝ) < B.mZSq 2) ∧
    (∀ Δ : ℝ, 7 / 5 ≤ Δ → Δ ≤ 2 → (1 / 1000 : ℝ) < B.mZSq Δ) ∧
    (∀ Δ : ℝ, 1367 / 1000 ≤ Δ → Δ ≤ 7 / 5 → (1 / 10000 : ℝ) < B.mZSq Δ) ∧
    (∀ Δ : ℝ, 13399 / 10000 ≤ Δ → Δ ≤ 1367 / 1000 → (1 / 200000 : ℝ) < B.mZSq Δ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := pointWitness6_lt B.pt0.2
    obtain ⟨hb, _, hm⟩ := B.hpt0
    linarith
  · intro Δ hL hR
    obtain ⟨h1, h2, hb, hm⟩ := B.hep1_range
    have h := easyPlane_segment_lt B.ep1.2 Δ (by linarith) (by linarith)
    rw [hb, hm] at h
    exact h
  · intro Δ hL hR
    obtain ⟨h1, h2, hb, hm⟩ := B.hep2_range
    have h := easyPlane_segment_lt B.ep2.2 Δ (by linarith) (by linarith)
    rw [hb, hm] at h
    exact h
  · intro Δ hL hR
    rcases le_total Δ (203 / 500 : ℝ) with h3 | h34
    · obtain ⟨h1, h2, hb, hm⟩ := B.hep3_range
      have h := easyPlane_segment_lt B.ep3.2 Δ (by linarith) (by linarith)
      rw [hb, hm] at h
      exact h
    · rcases le_total Δ (821 / 2000 : ℝ) with h4 | h5
      · obtain ⟨h1, h2, hb, hm⟩ := B.hep4_range
        have h := easyPlane_segment_lt B.ep4.2 Δ (by linarith) (by linarith)
        rw [hb, hm] at h
        exact h
      · obtain ⟨h1, h2, hb, hm⟩ := B.hep5_range
        have h := easyPlane_segment_lt B.ep5.2 Δ (by linarith) (by linarith)
        rw [hb, hm] at h
        exact h
  · have h := pointWitness6_lt B.pt2.2
    obtain ⟨hb, _, hm⟩ := B.hpt2
    linarith
  · intro Δ hL hR
    obtain ⟨h1, h2, hb, hm⟩ := B.hea5_range
    have h := easyAxis_segment_lt B.ea5.2 Δ (by linarith) (by linarith)
    rw [hb, hm] at h
    exact h
  · intro Δ hL hR
    rcases le_total Δ (11 / 8 : ℝ) with h3 | h4
    · obtain ⟨h1, h2, hb, hm⟩ := B.hea3_range
      have h := easyAxis_segment_lt B.ea3.2 Δ (by linarith) (by linarith)
      rw [hb, hm] at h
      exact h
    · obtain ⟨h1, h2, hb, hm⟩ := B.hea4_range
      have h := easyAxis_segment_lt B.ea4.2 Δ (by linarith) (by linarith)
      rw [hb, hm] at h
      exact h
  · intro Δ hL hR
    rcases le_total Δ (2731 / 2000 : ℝ) with h1 | h2
    · obtain ⟨hL1, hR1, hb, hm⟩ := B.hea1_range
      have h := easyAxis_segment_lt B.ea1.2 Δ (by linarith) (by linarith)
      rw [hb, hm] at h
      exact h
    · obtain ⟨hL2, hR2, hb, hm⟩ := B.hea2_range
      have h := easyAxis_segment_lt B.ea2.2 Δ (by linarith) (by linarith)
      rw [hb, hm] at h
      exact h

end HoneycombXY
