-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs

@[expose] public section

/-!
# Honeycomb Strip-MPS Thermodynamic Energy Certificate

Proves `thm_5_1_strip_mps_energy_proof`:
- General `Δ ≥ 0` variational energy ceiling;
- Isotropic `Δ = 1` specialization and optimality of `L_patch* = √(16 / (3 δ_ch))`;
- Exact affine ceilings on `[0, 1]` and `[1, ∞)` from any isotropic reserve `r_iso`;
- Global `π/2` spin-rotation energy inequality on `[0, 1)`.
-/

namespace HoneycombXY

theorem thm_5_1_strip_mps_energy_proof (S : StripMPSData) :
    let eRef (Δ : ℝ) := (S.eX + S.eY + Δ * S.eZ) + S.ρX + S.ρY + Δ * S.ρZ
    (∀ Δ : ℝ, 0 ≤ Δ →
      S.ε0 Δ ≤ eRef Δ
        + (3 * (2 + Δ) / 4) * ((S.Lpatch : ℝ) + 5) * S.δch
        + (12 * max (1 : ℝ) ((1 + Δ) / 2)) / (S.Lpatch : ℝ)) ∧
    (S.ε0 1 ≤ eRef 1
      + (9 / 4 : ℝ) * ((S.Lpatch : ℝ) + 5) * S.δch
      + 12 / (S.Lpatch : ℝ)) ∧
    (0 < S.δch →
      ∀ L : ℝ, 0 < L →
        (9 / 4 : ℝ) * Real.sqrt (16 / (3 * S.δch)) * S.δch
          + 12 / Real.sqrt (16 / (3 * S.δch))
        ≤ (9 / 4 : ℝ) * L * S.δch + 12 / L) ∧
    (∀ rIso : ℝ,
      S.ρX + S.ρY + S.ρZ
        + (9 / 4 : ℝ) * ((S.Lpatch : ℝ) + 5) * S.δch
        + 12 / (S.Lpatch : ℝ) ≤ rIso →
      (∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 →
        S.ε0 Δ ≤ (S.eX + S.eY + rIso) + Δ * S.eZ) ∧
      (∀ Δ : ℝ, 1 ≤ Δ →
        S.ε0 Δ ≤ (S.eX + S.eY) + Δ * (S.eZ + rIso))) ∧
    (∀ Δ : ℝ, 0 ≤ Δ → Δ < 1 →
      S.ε0 Δ ≤ ((1 + Δ) / 2) * S.ε0 (2 / (1 + Δ))) := by
  have hgen : ∀ Δ : ℝ, 0 ≤ Δ →
      S.ε0 Δ ≤ ((S.eX + S.eY + Δ * S.eZ) + S.ρX + S.ρY + Δ * S.ρZ)
        + (3 * (2 + Δ) / 4) * ((S.Lpatch : ℝ) + 5) * S.δch
        + (12 * max (1 : ℝ) ((1 + Δ) / 2)) / (S.Lpatch : ℝ) := by
    intro Δ hΔ
    have hx : S.eX_exact ≤ S.eX + S.ρX := by linarith [(abs_le.mp S.herrX).2]
    have hy : S.eY_exact ≤ S.eY + S.ρY := by linarith [(abs_le.mp S.herrY).2]
    have hz : S.eZ_exact ≤ S.eZ + S.ρZ := by linarith [(abs_le.mp S.herrZ).2]
    have hΔz : Δ * S.eZ_exact ≤ Δ * (S.eZ + S.ρZ) := mul_le_mul_of_nonneg_left hz hΔ
    have hv := S.hvar_patch Δ hΔ
    have hterm1 : (3 / 2 : ℝ) * ((2 + Δ) / 4) * (2 * ((S.Lpatch : ℝ) + 5) * S.δch)
        = (3 * (2 + Δ) / 4) * ((S.Lpatch : ℝ) + 5) * S.δch := by ring
    have hterm2 : (8 / (S.Lpatch : ℝ)) * (3 / 2 : ℝ) * max (1 : ℝ) ((1 + Δ) / 2)
        = (12 * max (1 : ℝ) ((1 + Δ) / 2)) / (S.Lpatch : ℝ) := by ring
    linarith
  have hiso : S.ε0 1 ≤ ((S.eX + S.eY + 1 * S.eZ) + S.ρX + S.ρY + 1 * S.ρZ)
      + (9 / 4 : ℝ) * ((S.Lpatch : ℝ) + 5) * S.δch
      + 12 / (S.Lpatch : ℝ) := by
    have h1 := hgen 1 (by norm_num)
    have hmax : max (1 : ℝ) ((1 + 1) / 2) = 1 := by norm_num
    rw [hmax] at h1
    linarith
  refine ⟨hgen, hiso, ?_, ?_, ?_⟩
  · intro hδ L hL
    set Ls := Real.sqrt (16 / (3 * S.δch))
    have hLs_pos : 0 < Ls := Real.sqrt_pos.mpr (div_pos (by norm_num) (by linarith))
    have hLs_sq : Ls ^ 2 = 16 / (3 * S.δch) := Real.sq_sqrt (le_of_lt (div_pos (by norm_num) (by linarith)))
    have h12 : (9 / 4 : ℝ) * S.δch * Ls ^ 2 = 12 := by
      rw [hLs_sq]
      field_simp [ne_of_gt hδ]
      ring
    have hdiff : ((9 / 4 : ℝ) * L * S.δch + 12 / L)
        - ((9 / 4 : ℝ) * Ls * S.δch + 12 / Ls)
        = (9 / 4 : ℝ) * S.δch * (L - Ls) ^ 2 / L := by
      have hLne : L ≠ 0 := ne_of_gt hL
      have hLsne : Ls ≠ 0 := ne_of_gt hLs_pos
      have h12_div : 12 / Ls = (9 / 4 : ℝ) * S.δch * Ls := by
        rw [div_eq_iff hLsne]
        linarith
      rw [h12_div]
      field_simp [hLne]
      linarith [h12]
    have hnonneg : 0 ≤ (9 / 4 : ℝ) * S.δch * (L - Ls) ^ 2 / L := by positivity
    linarith
  · intro rIso hrIso
    have hLpos : (0 : ℝ) < (S.Lpatch : ℝ) := by
      exact_mod_cast (by have := S.hL_ge; omega : 0 < S.Lpatch)
    have hch_nonneg : 0 ≤ ((S.Lpatch : ℝ) + 5) * S.δch :=
      mul_nonneg (by linarith) S.hδ_nonneg
    constructor
    · intro Δ hΔ0 hΔ1
      have h := hgen Δ hΔ0
      have hmax : max (1 : ℝ) ((1 + Δ) / 2) = 1 := max_eq_left (by linarith)
      rw [hmax, mul_one] at h
      have hρZ : Δ * S.ρZ ≤ S.ρZ := by nlinarith [S.hρZ_nonneg]
      have hδ : (3 * (2 + Δ) / 4) * ((S.Lpatch : ℝ) + 5) * S.δch
          ≤ (9 / 4 : ℝ) * ((S.Lpatch : ℝ) + 5) * S.δch := by
        nlinarith [hch_nonneg]
      linarith
    · intro Δ hΔ1
      have hΔ0 : 0 ≤ Δ := by linarith
      have h := hgen Δ hΔ0
      have hmax : max (1 : ℝ) ((1 + Δ) / 2) = (1 + Δ) / 2 := max_eq_right (by linarith)
      rw [hmax] at h
      have hρXY : S.ρX + S.ρY ≤ Δ * (S.ρX + S.ρY) := by nlinarith [S.hρX_nonneg, S.hρY_nonneg]
      have hδ : (3 * (2 + Δ) / 4) * ((S.Lpatch : ℝ) + 5) * S.δch
          ≤ Δ * ((9 / 4 : ℝ) * ((S.Lpatch : ℝ) + 5) * S.δch) := by
        nlinarith [hch_nonneg]
      have hend : (12 * ((1 + Δ) / 2)) / (S.Lpatch : ℝ) ≤ Δ * (12 / (S.Lpatch : ℝ)) := by
        have hnum : 12 * ((1 + Δ) / 2) ≤ 12 * Δ := by linarith
        have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hLpos)
        have hrew : 12 * Δ / (S.Lpatch : ℝ) = Δ * (12 / (S.Lpatch : ℝ)) := by ring
        linarith
      have hΔrIso : Δ * (S.ρX + S.ρY + S.ρZ
            + (9 / 4 : ℝ) * ((S.Lpatch : ℝ) + 5) * S.δch
            + 12 / (S.Lpatch : ℝ)) ≤ Δ * rIso :=
        mul_le_mul_of_nonneg_left hrIso hΔ0
      linarith
  · intro Δ hΔ0 hΔ1
    have hX := S.hrot_varX Δ hΔ0 hΔ1
    have hY := S.hrot_varY Δ hΔ0 hΔ1
    have havg := S.hrot_avg Δ hΔ0 hΔ1
    linarith

end HoneycombXY
