-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Proofs for Section 1.1 (GNS SSB) and Remark 2.1 (Finite-Torus Obstruction)
-/

namespace HoneycombXY

theorem sec_1_1_ssb_from_lro_proof
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : GNSSSBData H) :
    let c : ℝ := 1 / Real.sqrt (1 + D.mSq)
    let Ψp : H := c • (D.Ω + D.ψ)
    let Ψm : H := c • (D.Ω - D.ψ)
    ‖Ψp‖ ^ 2 = 1 ∧
    ‖Ψm‖ ^ 2 = 1 ∧
    inner ℝ Ψp (D.D0 Ψp) = (2 * D.mSq) / (1 + D.mSq) ∧
    inner ℝ Ψm (D.D0 Ψm) = -((2 * D.mSq) / (1 + D.mSq)) ∧
    inner ℝ Ψp (D.D0 Ψp) > 0 ∧
    inner ℝ Ψm (D.D0 Ψm) < 0 := by
  intro c Ψp Ψm
  have h1m_pos : 0 < 1 + D.mSq := by linarith [D.hmSq_pos]
  have hsqrt_pos : 0 < Real.sqrt (1 + D.mSq) := Real.sqrt_pos.mpr h1m_pos
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_sq : c ^ 2 = 1 / (1 + D.mSq) := by
    dsimp only [c]
    rw [div_pow, one_pow, Real.sq_sqrt h1m_pos.le]
  have hnorm_p : ‖Ψp‖ ^ 2 = 1 := by
    dsimp only [Ψp]
    rw [norm_smul, Real.norm_of_nonneg hc_nonneg, mul_pow, hc_sq, norm_add_sq_real,
      D.hΩ_norm, D.hψ_norm, D.horth]
    field_simp
    ring
  have hnorm_m : ‖Ψm‖ ^ 2 = 1 := by
    dsimp only [Ψm]
    rw [norm_smul, Real.norm_of_nonneg hc_nonneg, mul_pow, hc_sq, norm_sub_sq_real,
      D.hΩ_norm, D.hψ_norm, D.horth]
    field_simp
    ring
  have hexp_p : inner ℝ Ψp (D.D0 Ψp) = (2 * D.mSq) / (1 + D.mSq) := by
    dsimp only [Ψp]
    rw [map_smul, map_add, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, inner_add_right,
      D.hD0_ΩΩ, D.hD0_Ωψ, D.hD0_ψΩ, D.hD0_ψψ]
    simp only [conj_trivial]
    have hmul : c * (c * (0 + D.mSq + (D.mSq + 0))) = c ^ 2 * (2 * D.mSq) := by ring
    rw [hmul, hc_sq]
    ring
  have hexp_m : inner ℝ Ψm (D.D0 Ψm) = -((2 * D.mSq) / (1 + D.mSq)) := by
    dsimp only [Ψm]
    rw [map_smul, map_sub, inner_smul_left, inner_smul_right,
      inner_sub_left, inner_sub_right, inner_sub_right,
      D.hD0_ΩΩ, D.hD0_Ωψ, D.hD0_ψΩ, D.hD0_ψψ]
    simp only [conj_trivial]
    have hmul : c * (c * (0 - D.mSq - (D.mSq - 0))) = -(c ^ 2 * (2 * D.mSq)) := by ring
    rw [hmul, hc_sq]
    ring
  have hpos : (2 * D.mSq) / (1 + D.mSq) > 0 := div_pos (by linarith [D.hmSq_pos]) h1m_pos
  exact ⟨hnorm_p, hnorm_m, hexp_p, hexp_m, by rw [hexp_p]; exact hpos,
    by rw [hexp_m]; linarith⟩

theorem rem_2_1_torus_obstruction_proof
    (P : AddSubgroup (ℝ × ℝ))
    (hC3 : ∀ v ∈ P, rot120 v ∈ P)
    (L : ℝ) (hL_pos : 0 < L)
    (hL_mem : (L, (0 : ℝ)) ∈ P)
    (hL_min : ∀ x : ℝ, 0 < x → (x, (0 : ℝ)) ∈ P → L ≤ x) :
    (-L / 2, Real.sqrt 3 * L / 2) ∈ P ∧
    (0, Real.sqrt 3 * L / 2) ∉ P := by
  have hrot : (-L / 2, Real.sqrt 3 * L / 2) ∈ P := by
    have h := hC3 (L, 0) hL_mem
    have heq : rot120 (L, 0) = (-L / 2, Real.sqrt 3 * L / 2) := by
      unfold rot120
      ext <;> ring
    rwa [heq] at h
  refine ⟨hrot, ?_⟩
  intro htan
  have hsub : (0, Real.sqrt 3 * L / 2) - (-L / 2, Real.sqrt 3 * L / 2) ∈ P :=
    P.sub_mem htan hrot
  have heq : (0, Real.sqrt 3 * L / 2) - (-L / 2, Real.sqrt 3 * L / 2) = (L / 2, (0 : ℝ)) := by
    ext <;> simp; ring
  rw [heq] at hsub
  have hle := hL_min (L / 2) (by linarith) hsub
  linarith

end HoneycombXY
