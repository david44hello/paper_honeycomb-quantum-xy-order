-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripInteger
public import HoneycombXXZ.StatementsB
public import HoneycombXXZ.StripRoundingAuxEnergy

/-!
# From the integer output to the energy ceilings (Lemma 5.2 and its use)
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

/-- The error of one step of the rounded contraction: `e ↦ e + 3 β (1 + e) + 3 χ √χ / 2⁵⁸`. -/
def errorStep (χ : ℕ) (β e : ℝ) : ℝ := e + 3 * β * (1 + e) + 3 * χ * Real.sqrt χ / 2 ^ 58

/-- The bound of the error of every entry of a computed density matrix on at most `5 W` sites. -/
def entryError (W χ : ℕ) (β : ℝ) : ℝ :=
  let E := (errorStep χ β)^[5 * W] 0
  2 * E + E ^ 2 + (χ : ℝ) ^ 2 / (2 * 2 ^ 58)

/-- The bound `ρ` of the error of the reference energy for each axis. -/
def energyError (W χ : ℕ) (β γ : ℝ) : ℝ :=
  let ε := entryError W χ β
  let η := 32 * Real.sqrt 32 * ε
  (6 * W - 16) / (16 * W) * (8 * ε)
    + 1 / W * ((2 + γ) * γ + (1 + γ) ^ 2 * (2 * η + η ^ 2))

open Rounding in
/-- Lemma 5.2 with a slightly smaller bound of the energies: the error of a bond that meets no gate is
at most `4 ε` instead of `8 ε`. -/
theorem stripCheck_sharp {χ : ℕ} {β δ γ : ℚ} {e : Axis → ℚ} (hβ : β < 1 / 10 ^ 6)
    (h : StripCheck 10 (by norm_num) χ β δ γ e) :
    0 ≤ Rounding.entryBound χ β ∧ ∃ S : StripData 10, S.transferDefect ≤ δ ∧
      ∀ a, |S.referenceEnergy (by norm_num) a - e a| ≤ energyErr γ (entryBound χ β) := by
  obtain ⟨D, hdim, hb, hδ, hγ, he⟩ := h
  have hβ3 : (β : ℝ) ≤ 3 := by
    have h1 : (β : ℝ) < ((1 / 10 ^ 6 : ℚ) : ℝ) := by exact_mod_cast hβ
    norm_num at h1
    linarith
  refine ⟨entryBound_nonneg hdim hb, stripData D, ?_, fun a => ?_⟩
  · exact (transferDefect_le D hdim fun i => (hb i).trans hβ3).trans hδ
  · rw [← he a]
    exact abs_referenceEnergy_sub_le hdim hb hβ3 hγ a

/-- **Lemma 5.2.** Integer strip data of width `10` with the checked properties define an exact strip
state (normalized preparation channels and an orthogonal gate) whose transfer defect and reference
energies obey the stated bounds. -/
theorem stripCheck_data {χ : ℕ} {β δ γ : ℚ} {e : Axis → ℚ} (hβ : β < 1 / 10 ^ 6)
    (h : StripCheck 10 (by norm_num) χ β δ γ e) :
    ∃ S : StripData 10, S.transferDefect ≤ δ ∧
      ∀ a, |S.referenceEnergy (by norm_num) a - e a| ≤ energyError 10 χ β γ := by
  obtain ⟨hε, S, hδ, hS⟩ := stripCheck_sharp hβ h
  refine ⟨S, hδ, fun a => (hS a).trans ?_⟩
  have h1 : entryError 10 χ β = Rounding.entryBound χ β := rfl
  rw [energyError, h1, Rounding.energyErr, Rounding.gateErr, Rounding.sideBound]
  push_cast
  linarith

/-! ### The two energy ceilings -/

open Rounding in
/-- A rational bound of all error terms: `k` bounds one step, `ε` one entry. -/
theorem energyErr_le {χ : ℕ} {β γ k ε sq : ℝ} (h0 : 0 ≤ entryBound χ β) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hk : 0 ≤ k) (hsq0 : 0 ≤ sq) (hsq : (χ : ℝ) ≤ sq ^ 2)
    (h1 : 3 * β * (1 + 50 * k) + 3 * χ * sq / 2 ^ 58 ≤ k)
    (h2 : 2 * (50 * k) + (50 * k) ^ 2 + (χ : ℝ) ^ 2 / (2 * 2 ^ 58) ≤ ε) :
    energyErr γ (entryBound χ β) ≤ 44 / 40 * ε + 1 / 10 * ((2 + γ) * γ
      + (1 + γ) ^ 2 * (2 * (32 * 5.66 * ε) + (32 * 5.66 * ε) ^ 2)) := by
  have hs1 : Real.sqrt χ ≤ sq := Real.sqrt_le_iff.2 ⟨hsq0, hsq⟩
  have hs2 : Real.sqrt 32 ≤ 5.66 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hstep : 3 * β * (1 + ((50 : ℕ) : ℝ) * k) + 3 * χ * Real.sqrt χ / 2 ^ 58 ≤ k := by
    refine le_trans ?_ h1
    push_cast
    gcongr
  have hE := iterate_stepErr_le (n := 50) hβ hk hstep
  have hE0 := iterate_stepErr_nonneg (χ := χ) (β := β) (e := 0) (Nat.cast_nonneg χ) hβ le_rfl 50
  have hε : entryBound χ β ≤ ε := by
    refine le_trans ?_ h2
    unfold entryBound entryErr
    push_cast at hE
    gcongr
  have hη : sideBound (entryBound χ β) ≤ 32 * 5.66 * ε := by
    unfold sideBound
    gcongr
  have hη0 : 0 ≤ sideBound (entryBound χ β) := by unfold sideBound; positivity
  unfold energyErr gateErr
  gcongr

/-- The physical axes `X, Y, Z` of the easy plane are the axes `Z, X, Y` of the frame. -/
def planePerm : Equiv.Perm Axis where
  toFun | .X => .Z | .Y => .X | .Z => .Y
  invFun | .Z => .X | .X => .Y | .Y => .Z
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

/-- The affine energy ceiling of the easy plane, from the strip state and Theorem 5.1. -/
theorem planeStrip_ceiling (h51 : Statement51) (h : PlaneStripCheck) {Δ ε₀ : ℝ} (h0 : 0 ≤ Δ)
    (h1 : Δ ≤ 1) (hε : IsGroundEnergyDensity Δ ε₀) :
    ε₀ ≤ ((-748118593985646349613075122348167087639568640204596810925386969
        / 1784059615882449851322857461811868920478433280000000000000000000 : ℚ) : ℝ)
      + ((-10568995492633798614581243269999195205290642388019
        / 93536104789177786765035829293842113257979682750464 : ℚ) : ℝ) * Δ := by
  obtain ⟨h0', S, hδ, hS⟩ := stripCheck_sharp (by norm_num) h
  have herr := energyErr_le (χ := 512) (β := ((6858555 / 10 ^ 20 : ℚ) : ℝ))
    (γ := ((346255968145018 / 10 ^ 20 : ℚ) : ℝ)) (k := 1631767581 / 5000000000000000000000)
    (ε := 1654504949 / 50000000000000000000) (sq := 22.63) h0' (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have key := ((h51.1 10 (by norm_num) (by decide) (by norm_num) S _ (fun a => (planeStripEnergy a : ℝ))
    (fun _ => _) hδ (fun a => (hS a).trans herr) planePerm 848366 (by decide) (by norm_num)).2
    ((866942121400662217554319041446212940918697030837164109824121
      / 28544953854119197621165719388989902727654932480000000000000000000 : ℚ) : ℝ) (by norm_num)).1
    Δ ε₀ h0 h1 hε
  refine key.trans (le_of_eq ?_)
  have h2 : planeStripEnergy (planePerm .X) + planeStripEnergy (planePerm .Y)
      + 866942121400662217554319041446212940918697030837164109824121
        / 28544953854119197621165719388989902727654932480000000000000000000
      = -748118593985646349613075122348167087639568640204596810925386969
        / 1784059615882449851322857461811868920478433280000000000000000000 := by
    norm_num [planeStripEnergy, planePerm]
  rw [← h2]
  have h3 : planeStripEnergy (planePerm .Z) = -10568995492633798614581243269999195205290642388019
      / 93536104789177786765035829293842113257979682750464 := rfl
  rw [← h3]
  push_cast
  ring

/-- The affine energy ceiling of the easy axis, from the strip state and Theorem 5.1. -/
theorem axisStrip_ceiling (h51 : Statement51) (h : AxisStripCheck) {Δ ε₀ : ℝ} (h1 : 1 ≤ Δ)
    (hε : IsGroundEnergyDensity Δ ε₀) :
    ε₀ ≤ ((-914684250993230989414893719324353017336507643484149
        / 3741444191567111470601433171753684530319187310018560 : ℚ) : ℝ)
      + ((-20688078341588230005960108955365007148447681600197863356925298079
        / 71362384635297994052914298472474756819137331200000000000000000000 : ℚ) : ℝ) * Δ := by
  obtain ⟨h0', S, hδ, hS⟩ := stripCheck_sharp (by norm_num) h
  have herr := energyErr_le (χ := 1024) (β := ((9328738 / 10 ^ 20 : ℚ) : ℝ))
    (γ := ((215641621699883 / 10 ^ 20 : ℚ) : ℝ)) (k := 3104613269 / 5000000000000000000000)
    (ε := 6391125479 / 100000000000000000000) (sq := 32) h0' (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have key := ((h51.1 10 (by norm_num) (by decide) (by norm_num) S _ (fun a => (axisStripEnergy a : ℝ))
    (fun _ => _) hδ (fun a => (hS a).trans herr) 1 666518 (by decide) (by norm_num)).2
    ((2662486768922786531417880080703772428675011901860458992670671
      / 71362384635297994052914298472474756819137331200000000000000000000 : ℚ) : ℝ) (by norm_num)).2
    Δ ε₀ h1 hε
  refine key.trans (le_of_eq ?_)
  have h2 : axisStripEnergy .X + axisStripEnergy .Y
      = -914684250993230989414893719324353017336507643484149
        / 3741444191567111470601433171753684530319187310018560 := by
    norm_num [axisStripEnergy]
  have h3 : axisStripEnergy .Z + 2662486768922786531417880080703772428675011901860458992670671
        / 71362384635297994052914298472474756819137331200000000000000000000
      = -20688078341588230005960108955365007148447681600197863356925298079
        / 71362384635297994052914298472474756819137331200000000000000000000 := by
    norm_num [axisStripEnergy]
  rw [← h2, ← h3]
  simp only [Equiv.Perm.coe_one, id]
  push_cast
  ring

end HoneycombXXZ
