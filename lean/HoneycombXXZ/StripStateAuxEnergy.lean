-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripStateAuxSeam

/-!
# The patched strip state and the mean energy of one group of bonds

The patched state is periodic, the value of a bond in the interior of a patch is close to its
reference value, and for the bonds of the outer groups both values are possible values of a bond.
The sum over all groups gives the energy of Theorem 5.1.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra StripData StripCount

variable {W : ℕ}

/-- The bond `b` and its translates by `4 m` columns: their values in the state `ω`, compared with
the reference values `r`. -/
def GoodBond (br : Site ≃ BrickSite) (ω : State) (L : ℕ) (δ : ℝ) (r : Axis → ℝ)
    (b : BrickBond) : Prop :=
  BondValues r ∧ ∀ m : ℕ, BondValues (fun a => (ω (bondProduct br a (b.1 + 4 * m, b.2))).re) ∧
    (4 * m + 5 ≤ 2 * L → ∀ a,
      |(ω (bondProduct br a (b.1 + 4 * m, b.2))).re - r a| ≤ 2 * (L * δ) / 4)

/-- A bond with a cone is good in the patched state. -/
theorem goodBond_of_hasCone (br : Site ≃ BrickSite) (S : StripData W) (hW : 0 < W) {L : ℕ}
    (hL : 0 < L) {ω : State}
    (hω : IsBlockState (patchEquiv br hW L hL)
      (S.density (2 * W * L) (cellSite hW 0) (S.referenceState _)) ω)
    {T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra} {b : BrickBond} {r : Axis → ℂ}
    (hb : HasCone br S hW T b r) :
    GoodBond br (ω.comp T) L S.transferDefect (fun a => (r a).re) b := by
  obtain ⟨X, P, hP, hX, hr, hT⟩ := hb
  have hval : ∀ (m : ℕ) a, (ω.comp T) (bondProduct br a (b.1 + 4 * m, b.2)) =
      ω (place (coneEmb br X (4 * m, 0)) (P a)) := by
    intro m a
    have h := hT a 0 m
    have e : shiftBond W b 0 m = (b.1 + 4 * m, b.2) := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show b.2.1 + W * 0 = b.2.1
      ring
    rw [e, mul_zero] at h
    rw [State.comp_apply, h]
  refine ⟨?_, fun m => ⟨?_, fun hm a => ?_⟩⟩
  · simp only [hr]
    exact referenceExpect_bondValues S hW X (fun u hu => (hX u hu).2.2) hP
  · simp only [hval]
    exact hP.bondValues (ω.onPlace _) (ω.onPlace_nonneg _) (ω.onPlace_one _)
  · beta_reduce
    rw [hval, hr]
    exact abs_interior_sub_le br S hW hL hω X hX hm (hP.isHermitian a) (hP.sq a)

/-- **The patched strip state** before the rotation into the physical frame. -/
theorem exists_patchedState (br : Site ≃ BrickSite) (S : StripData W) (hW : 0 < W) (hWe : Even W)
    (hW4 : 4 ≤ W) {L : ℕ} (hL : 0 < L) (hLe : Even L) :
    ∃ ω : State,
      (∀ a b, ValidBond b → ∀ s m : ℤ,
        ω (bondProduct br a (b.1 + 2 * L * m, b.2.1 + W * s, b.2.2)) = ω (bondProduct br a b)) ∧
      (∀ b ∈ bareBonds W,
        GoodBond br ω L S.transferDefect (fun a => (S.bareValue hW a b).re) b) ∧
      ∀ b ∈ incidentBonds,
        GoodBond br ω L S.transferDefect (fun a => (S.gateValue hW a b).re) b := by
  obtain ⟨ω, hω⟩ := exists_blockState (patchEquiv br hW L hL)
    (S.density_posSemidef (2 * W * L) (cellSite hW 0) (S.referenceState_posSemidef _))
    (by rw [density_trace, referenceState_trace])
  obtain ⟨T, hT0, hT1⟩ := exists_seamLayer br S hW hWe hW4
  refine ⟨ω.comp T, fun a b hb s m => ?_, fun b hb => goodBond_of_hasCone br S hW hL hω (hT0 b hb),
    fun b hb => goodBond_of_hasCone br S hW hL hω (hT1 b hb)⟩
  -- periodicity: the bond is a translate of a bond with a cone
  obtain ⟨b₀, hb₀, s₀, m₀, rfl⟩ := exists_translate hWe hW hb
  obtain ⟨r, X, P, -, -, -, hT⟩ : ∃ r, HasCone br S hW T b₀ r := by
    rcases hb₀ with h | h
    · exact ⟨_, hT0 b₀ h⟩
    · exact ⟨_, hT1 b₀ h⟩
  obtain ⟨l, hl⟩ := hLe
  have e1 : ((b₀.1 + 4 * m₀ + 2 * L * m, b₀.2.1 + W * s₀ + W * s, b₀.2.2) : BrickBond) =
      shiftBond W b₀ (s₀ + s) (m₀ + l * m) := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show b₀.1 + 4 * m₀ + 2 * L * m = b₀.1 + 4 * (m₀ + l * m)
      rw [hl]
      push_cast
      ring
    · show b₀.2.1 + W * s₀ + W * s = b₀.2.1 + W * (s₀ + s)
      ring
  have e2 : ((b₀.1 + 4 * m₀, b₀.2.1 + W * s₀, b₀.2.2) : BrickBond) = shiftBond W b₀ s₀ m₀ := rfl
  show (ω.comp T) (bondProduct br a (b₀.1 + 4 * m₀ + 2 * L * m, b₀.2.1 + W * s₀ + W * s, b₀.2.2)) =
    (ω.comp T) (bondProduct br a (b₀.1 + 4 * m₀, b₀.2.1 + W * s₀, b₀.2.2))
  rw [e1, e2, State.comp_apply, State.comp_apply, hT, hT,
    ← patch_shift br hW hL hω X (P a) (4 * m₀, W * s₀) s m]
  congr 3
  refine congrArg (coneEmb br X) (Prod.ext ?_ ?_)
  · show 4 * (m₀ + l * m) = 4 * m₀ + 2 * L * m
    rw [hl]
    push_cast
    ring
  · show (W : ℤ) * (s₀ + s) = W * s₀ + W * s
    ring

/-- The energy of a bond from the three axis values. -/
def axisSum (Δ : ℝ) (π : Equiv.Perm Axis) (x : Axis → ℝ) : ℝ := x (π .X) + x (π .Y) + Δ * x (π .Z)

theorem sum_axisSum (Δ : ℝ) (π : Equiv.Perm Axis) (B : Finset BrickBond)
    (x : Axis → BrickBond → ℝ) :
    ∑ b ∈ B, axisSum Δ π (fun a => x a b) = axisSum Δ π fun a => ∑ b ∈ B, x a b := by
  simp only [axisSum, Finset.sum_add_distrib, Finset.mul_sum]

/-- The error of one bond in the group `m`. -/
theorem GoodBond.axisSum_le {br : Site ≃ BrickSite} {ω : State} {L : ℕ} {δ : ℝ} {r : Axis → ℝ}
    {b : BrickBond} (h : GoodBond br ω L δ r b) {Δ : ℝ} (hΔ : 0 ≤ Δ) (π : Equiv.Perm Axis)
    (m : ℕ) :
    axisSum Δ π (fun a => (ω (bondProduct br a (b.1 + 4 * m, b.2))).re) ≤ axisSum Δ π r +
      if 4 * m + 5 ≤ 2 * L then (2 + Δ) * (L * δ / 2) else max 1 ((1 + Δ) / 2) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h2 m
  split_ifs with hm
  · have hX := (abs_le.mp (h4 hm (π .X))).2
    have hY := (abs_le.mp (h4 hm (π .Y))).2
    have hZ := mul_le_mul_of_nonneg_left (abs_le.mp (h4 hm (π .Z))).2 hΔ
    unfold axisSum
    linarith
  · have h := (h3.perm π).width (h1.perm π) hΔ
    unfold axisSum
    linarith

/-- **The sum over all groups** of four columns in one period of the patched state. -/
theorem sum_groups_le (S : StripData W) (hW : 0 < W) (hWe : Even W) (hW4 : 4 ≤ W) {L : ℕ}
    (hLe : Even L) (hL : 0 < L) {br : Site ≃ BrickSite} {ω : State} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (π : Equiv.Perm Axis)
    (h0 : ∀ b ∈ bareBonds W, GoodBond br ω L S.transferDefect (fun a => (S.bareValue hW a b).re) b)
    (h1 : ∀ b ∈ incidentBonds,
      GoodBond br ω L S.transferDefect (fun a => (S.gateValue hW a b).re) b)
    {v : BrickBond → ℝ}
    (hv : ∀ b, ValidBond b → v b = axisSum Δ π fun a => (ω (bondProduct br a b)).re) :
    ∑ m ∈ Finset.range (L / 2), (∑ b ∈ bareBonds W, v (b.1 + 4 * m, b.2) +
        ∑ b ∈ incidentBonds, v (b.1 + 4 * m, b.2)) ≤
      L / 2 * (4 * W * axisSum Δ π fun a => S.referenceEnergy hW a) +
        6 * W * (L / 2 * ((2 + Δ) * (L * S.transferDefect / 2)) + max 1 ((1 + Δ) / 2)) := by
  obtain ⟨l, hl⟩ := hLe
  have hl2 : L / 2 = (l - 1) + 1 := by omega
  have hLl : (L : ℝ) / 2 = ((l - 1 : ℕ) : ℝ) + 1 := by
    have : L = 2 * ((l - 1) + 1) := by omega
    rw [this]
    push_cast
    ring
  set η : ℝ := (2 + Δ) * (L * S.transferDefect / 2) with hη
  set M : ℝ := max 1 ((1 + Δ) / 2) with hM
  have hη0 : 0 ≤ η := by
    have := S.transferDefect_nonneg
    positivity
  let err : ℕ → ℝ := fun m => if 4 * m + 5 ≤ 2 * L then η else M
  have hvalid : ∀ (b : BrickBond) (m : ℕ), ValidBond b → ValidBond (b.1 + 4 * m, b.2) := by
    intro b m hb hk
    have := hb hk
    simp only []
    omega
  have hvb : ∀ b ∈ bareBonds W, ValidBond b := fun b hb hk =>
    ((Finset.mem_filter.mp hb).2.1 hk).1
  have hvi : ∀ b ∈ incidentBonds, ValidBond b := fun b hb => (incident_range b hb).2.2.2.2
  have href : axisSum Δ π (fun a => ∑ b ∈ bareBonds W, (S.bareValue hW a b).re) +
      axisSum Δ π (fun a => ∑ b ∈ incidentBonds, (S.gateValue hW a b).re) =
      4 * W * axisSum Δ π fun a => S.referenceEnergy hW a := by
    have hWR : (4 * W : ℝ) ≠ 0 := by positivity
    have e : ∀ a, 4 * W * S.referenceEnergy hW a =
        ∑ b ∈ bareBonds W, (S.bareValue hW a b).re +
          ∑ b ∈ incidentBonds, (S.gateValue hW a b).re := by
      intro a
      rw [referenceEnergy, mul_div_cancel₀ _ hWR, Complex.add_re, Complex.re_sum, Complex.re_sum]
    have hX := e (π .X)
    have hY := e (π .Y)
    have hZ := e (π .Z)
    unfold axisSum
    linear_combination -hX - hY - Δ * hZ
  -- one group
  have hgroup : ∀ m : ℕ, ∑ b ∈ bareBonds W, v (b.1 + 4 * m, b.2) +
      ∑ b ∈ incidentBonds, v (b.1 + 4 * m, b.2) ≤
      (4 * W * axisSum Δ π fun a => S.referenceEnergy hW a) + 6 * W * err m := by
    intro m
    have b1 : ∑ b ∈ bareBonds W, v (b.1 + 4 * m, b.2) ≤
        ∑ b ∈ bareBonds W, (axisSum Δ π (fun a => (S.bareValue hW a b).re) + err m) :=
      Finset.sum_le_sum fun b hb => by
        rw [hv _ (hvalid b m (hvb b hb))]
        exact (h0 b hb).axisSum_le hΔ π m
    have b2 : ∑ b ∈ incidentBonds, v (b.1 + 4 * m, b.2) ≤
        ∑ b ∈ incidentBonds, (axisSum Δ π (fun a => (S.gateValue hW a b).re) + err m) :=
      Finset.sum_le_sum fun b hb => by
        rw [hv _ (hvalid b m (hvi b hb))]
        exact (h1 b hb).axisSum_le hΔ π m
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      sum_axisSum Δ π _ fun a b => (S.bareValue hW a b).re] at b1
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      sum_axisSum Δ π _ fun a b => (S.gateValue hW a b).re] at b2
    have hc := card_group hWe hW4
    have hc' : ((bareBonds W).card : ℝ) * err m + incidentBonds.card * err m = 6 * W * err m := by
      rw [← add_mul, hc]
    linarith
  refine (Finset.sum_le_sum fun m _ => hgroup m).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have herr : ∑ m ∈ Finset.range (L / 2), err m ≤ L / 2 * η + M := by
    rw [hl2, Finset.sum_range_succ]
    have e1 : ∑ m ∈ Finset.range (l - 1), err m = ((l - 1 : ℕ) : ℝ) * η := by
      rw [Finset.sum_congr rfl fun m hm => show err m = η from ite_eq_left (by
        have := Finset.mem_range.mp hm
        omega), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e2 : err (l - 1) = M := ite_eq_right (by omega)
    rw [e1, e2, hLl]
    linarith
  have hcast : ((L / 2 : ℕ) : ℝ) = L / 2 := by rw [hl2, hLl]; push_cast; ring
  rw [hcast]
  have h6 : (0 : ℝ) ≤ 6 * W := by positivity
  have := mul_le_mul_of_nonneg_left herr h6
  linarith

end HoneycombXXZ
