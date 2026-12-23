-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.FamilyState
public import HoneycombXXZ.Layers
public import HoneycombXXZ.VariationalState
public import HoneycombXXZ.RotationInequality
public import HoneycombXXZ.StripStateAuxEnergy

/-!
# Proof of Theorem 5.1: the patched strip state
-/

@[expose] public section

open scoped Matrix ComplexOrder

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- The brick-wall coordinates `(x, Y)` of a site: `A(i, j) ↦ (j - i, i + j)` and
`B(i, j) ↦ (j - i, i + j + 1)`. -/
def brickSite : Site ≃ BrickSite where
  toFun u := (u.1.2 - u.1.1, u.1.1 + u.1.2 + if u.2 then 1 else 0)
  invFun p := (((p.2 - p.1) / 2, (p.1 + p.2) / 2), decide ((p.1 + p.2) % 2 = 1))
  left_inv := by
    rintro ⟨⟨i, j⟩, s⟩
    cases s
    · refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp only [Bool.false_eq_true, if_false]; omega
      · simp only [Bool.false_eq_true, if_false]; omega
      · simp only [Bool.false_eq_true, if_false, decide_eq_false_iff_not]; omega
    · refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp only [if_true]; omega
      · simp only [if_true]; omega
      · simp only [if_true, decide_eq_true_eq]; omega
  right_inv := by
    rintro ⟨x, y⟩
    by_cases h : (x + y) % 2 = 1
    · refine Prod.ext ?_ ?_
      · simp only; omega
      · simp only [h, decide_true, if_true]; omega
    · refine Prod.ext ?_ ?_
      · simp only; omega
      · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega

/-- The brick bond of the lattice bond `(c, α)`. -/
def brickBond (b : Cell × Fin 3) : BrickBond :=
  ![(b.1.2 - b.1.1, b.1.1 + b.1.2, true), (b.1.2 - b.1.1, b.1.1 + b.1.2, false),
    (b.1.2 - b.1.1 - 1, b.1.1 + b.1.2, false)] b.2

theorem brickSite_symm_false (c : Cell) :
    brickSite.symm (c.2 - c.1, c.1 + c.2) = (c, false) := by
  rw [Equiv.symm_apply_eq]
  exact Prod.ext rfl (by simp [brickSite])

theorem brickSite_symm_true {c : Cell} {x Y : ℤ} (hx : x = c.2 - c.1) (hY : Y = c.1 + c.2 + 1) :
    brickSite.symm (x, Y) = (c, true) := by
  rw [Equiv.symm_apply_eq]
  exact Prod.ext hx (by simp [brickSite, hY])

/-- The signed product of the two spins of a lattice bond. -/
theorem bondProduct_brickBond (a : Axis) (c : Cell) (α : Fin 3) :
    bondProduct brickSite a (brickBond (c, α)) =
      frameSign a • (spinAt a (c, false) * spinAt a (c + step α, true)) := by
  obtain ⟨i, j⟩ := c
  unfold bondProduct
  congr 1
  fin_cases α
  · show spinAt a (brickSite.symm (j - i, i + j)) * spinAt a (brickSite.symm (j - i, i + j + 1)) = _
    rw [brickSite_symm_false (i, j), brickSite_symm_true (c := (i, j) + step 0)
      (by simp [step]) (by simp [step])]
    rfl
  · show spinAt a (brickSite.symm (j - i, i + j)) * spinAt a (brickSite.symm (j - i + 1, i + j)) = _
    rw [brickSite_symm_false (i, j), brickSite_symm_true (c := (i, j) + step 1)
      (by simp [step]; ring) (by simp [step]; ring)]
    rfl
  · show spinAt a (brickSite.symm (j - i - 1, i + j)) *
      spinAt a (brickSite.symm (j - i - 1 + 1, i + j)) = _
    rw [sub_add_cancel, brickSite_symm_false (i, j), brickSite_symm_true (c := (i, j) + step 2)
      (by simp [step]; ring) (by simp [step]; ring), spinAt_commute a a (by simp)]
    rfl

theorem validBond_brickBond (c : Cell) (α : Fin 3) : StripCount.ValidBond (brickBond (c, α)) := by
  obtain ⟨i, j⟩ := c
  fin_cases α
  · intro _
    show (j - i + (i + j)) % 2 = 0
    omega
  · exact fun h => absurd h (by simp [brickBond])
  · exact fun h => absurd h (by simp [brickBond])

/-- The energy of a lattice bond in the physical frame. -/
theorem value_bondAt (ω : State) {T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra} {π : Equiv.Perm Axis}
    (hT : ∀ (a : Axis) (u v : Site), u.2 = false → v.2 = true →
      T (spinAt a u * spinAt a v) = frameSign (π a) • (spinAt (π a) u * spinAt (π a) v))
    (Δ : ℝ) (c : Cell) (α : Fin 3) :
    (ω.comp T) (bondAt Δ (c, α)) = ω (bondProduct brickSite (π .X) (brickBond (c, α))) +
      ω (bondProduct brickSite (π .Y) (brickBond (c, α))) +
      Δ * ω (bondProduct brickSite (π .Z) (brickBond (c, α))) := by
  rw [State.comp_apply, bondAt]
  simp only [map_add, map_smul T]
  rw [hT _ _ _ rfl rfl, hT _ _ _ rfl rfl, hT _ _ _ rfl rfl, bondProduct_brickBond,
    bondProduct_brickBond, bondProduct_brickBond, map_smul ω.toLinearMap (Δ : ℂ)]
  rfl

/-- Translations of a lattice bond in brick coordinates. -/
theorem brickBond_add (c d : Cell) (α : Fin 3) (L W : ℕ) :
    brickBond (c + ((2 * L * W : ℕ) : ℤ) • d, α) =
      ((brickBond (c, α)).1 + 2 * L * (W * (d.2 - d.1)),
        (brickBond (c, α)).2.1 + W * (2 * L * (d.1 + d.2)), (brickBond (c, α)).2.2) := by
  obtain ⟨i, j⟩ := c
  obtain ⟨d₁, d₂⟩ := d
  fin_cases α <;>
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [brickBond]
      ring
    · simp [brickBond]
      ring

/-- The bound of the energy per site for one patch length. -/
theorem strip_energy_le {W : ℕ} (hW : 0 < W) (hWe : Even W) (hW6 : 6 ≤ W) (S : StripData W)
    (π : Equiv.Perm Axis) {L : ℕ} (hLe : Even L) (hL : 10 ≤ L) {Δ ε₀ : ℝ} (hΔ : 0 ≤ Δ)
    (hε : IsGroundEnergyDensity Δ ε₀) :
    ε₀ ≤ (S.referenceEnergy hW (π .X) + S.referenceEnergy hW (π .Y)
        + Δ * S.referenceEnergy hW (π .Z))
      + 3 * (2 + Δ) / 4 * (L + 5) * S.transferDefect + 12 * max 1 ((1 + Δ) / 2) / L := by
  have hL0 : 0 < L := by omega
  have hW4 : 4 ≤ W := by omega
  obtain ⟨ω, hper, hbare, hinc⟩ := exists_patchedState brickSite S hW hWe hW4 hL0 hLe
  obtain ⟨T, hT⟩ := exists_frame π
  have hval := value_bondAt ω hT Δ
  -- the variational principle
  have hP : 0 < 2 * L * W := by positivity
  have hvar := (ω.comp T).energyDensity_le hP (fun c d α => by
    have hb := validBond_brickBond c α
    rw [hval, hval, brickBond_add, hper _ _ hb, hper _ _ hb, hper _ _ hb]) hε
  -- the bond values as a function on the brick wall
  let v : BrickBond → ℝ := fun b => if StripCount.ValidBond b then
    axisSum Δ π fun a => (ω (bondProduct brickSite a b)).re else 0
  have hv : ∀ b, StripCount.ValidBond b →
      v b = axisSum Δ π fun a => (ω (bondProduct brickSite a b)).re := fun b hb => ite_eq_left hb
  have hre : ∀ c α, ((ω.comp T) (bondAt Δ (c, α))).re = v (brickBond (c, α)) := by
    intro c α
    rw [hv _ (validBond_brickBond c α), hval, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul]
    rfl
  have hshift : ∀ b (s m : ℤ), v (b.1 + 2 * L * m, b.2.1 + W * s, b.2.2) = v b := by
    intro b s m
    obtain ⟨w, hw⟩ := id hWe
    have hiff : StripCount.ValidBond (b.1 + 2 * L * m, b.2.1 + W * s, b.2.2) ↔
        StripCount.ValidBond b := by
      have e1 : 2 * (L : ℤ) * m = 2 * (L * m) := by ring
      have e2 : (W : ℤ) * s = 2 * (w * s) := by rw [hw]; push_cast; ring
      simp only [StripCount.ValidBond, e1, e2]
      constructor <;> intro h hk <;> have := h hk <;> omega
    by_cases hb : StripCount.ValidBond b
    · rw [hv _ hb, hv _ (hiff.mpr hb)]
      simp only [hper _ _ hb]
    · exact (ite_eq_right fun h => hb (hiff.mp h)).trans (ite_eq_right hb).symm
  -- the mean over the box is the mean over the groups of one period
  have hbox := StripCount.sum_box_bonds hWe hW4 hLe (v := v)
    (fun x Y k => by
      have h := hshift (x, Y, k) 0 1
      simp only [mul_zero, add_zero, mul_one] at h
      push_cast
      exact h)
    (fun x Y k => by
      have h := hshift (x, Y, k) 1 0
      simp only [mul_zero, add_zero, mul_one] at h
      exact h)
    (fun x Y hxY => ite_eq_right fun h => by
      have := h rfl
      simp only [] at this
      omega)
  have hsum : ∑ c ∈ box (2 * L * W), ∑ α : Fin 3, ((ω.comp T) (bondAt Δ (c, α))).re =
      2 * ((2 * L : ℕ) * W) * ∑ m ∈ Finset.range (L / 2),
        (∑ b ∈ bareBonds W, v (b.1 + 4 * m, b.2) +
          ∑ b ∈ incidentBonds, v (b.1 + 4 * m, b.2)) := by
    rw [← hbox]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fin.sum_univ_three, hre, hre, hre]
    rfl
  have hgroups := sum_groups_le S hW hWe hW4 hLe hL0 hΔ π hbare hinc hv
  rw [hsum] at hvar
  refine hvar.trans ?_
  set G := ∑ m ∈ Finset.range (L / 2), (∑ b ∈ bareBonds W, v (b.1 + 4 * m, b.2) +
    ∑ b ∈ incidentBonds, v (b.1 + 4 * m, b.2)) with hG
  set M : ℝ := max 1 ((1 + Δ) / 2) with hM
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL0
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hδ := S.transferDefect_nonneg
  have e1 : 2 * (((2 * L : ℕ) : ℝ) * W) * G / (2 * ((2 * L * W : ℕ) : ℝ) ^ 2) =
      G / (2 * L * W) := by
    push_cast
    field_simp
  rw [e1, div_le_iff₀ (by positivity)]
  refine hgroups.trans ?_
  have e2 : (3 * (2 + Δ) / 4 * (L + 5) * S.transferDefect + 12 * M / L) * (2 * L * W) =
      6 * W * (L / 2 * ((2 + Δ) * (L * S.transferDefect / 2)) + M) +
        (15 / 2 * (2 + Δ) * S.transferDefect * L * W + 18 * W * M) := by
    field_simp
    ring
  have h3 : 0 ≤ 15 / 2 * (2 + Δ) * S.transferDefect * L * W + 18 * W * M := by positivity
  unfold axisSum
  linear_combination h3 - e2

/-- **Theorem 5.1.** -/
theorem statement51 : Statement51 := by
  refine ⟨?_, fun Δ ε₀ ε₁ h0 h1 hε₀ hε₁ => rotation_inequality h0 h1 hε₀ hε₁, ?_⟩
  · intro W hW hWe hW6 S δ e ρ hδ hρ π L hLe hL
    have hLR : (0 : ℝ) < L := by
      have : 0 < L := by omega
      exact_mod_cast this
    have hδ0 : 0 ≤ δ := S.transferDefect_nonneg.trans hδ
    have hρ0 : ∀ a, 0 ≤ ρ a := fun a => (abs_nonneg _).trans (hρ a)
    have href : ∀ a, S.referenceEnergy hW a ≤ e a + ρ a := fun a => by
      have := (abs_le.mp (hρ a)).2
      linarith
    -- the bound with the given errors
    have hmain : ∀ Δ ε₀ : ℝ, 0 ≤ Δ → IsGroundEnergyDensity Δ ε₀ →
        ε₀ ≤ (e (π .X) + e (π .Y) + Δ * e (π .Z)) + (ρ (π .X) + ρ (π .Y) + Δ * ρ (π .Z))
          + 3 * (2 + Δ) / 4 * (L + 5) * δ + 12 * max 1 ((1 + Δ) / 2) / L := by
      intro Δ ε₀ hΔ hε
      have h := strip_energy_le hW hWe hW6 S π hLe hL hΔ hε
      have hd : 3 * (2 + Δ) / 4 * (L + 5) * S.transferDefect ≤ 3 * (2 + Δ) / 4 * (L + 5) * δ :=
        mul_le_mul_of_nonneg_left hδ (by positivity)
      have hZ := mul_le_mul_of_nonneg_left (href (π .Z)) hΔ
      linarith [href (π .X), href (π .Y)]
    refine ⟨hmain, fun r hr => ?_⟩
    -- the total error does not depend on the assignment of the axes
    have hsum : ρ (π .X) + ρ (π .Y) + ρ (π .Z) = ρ .X + ρ .Y + ρ .Z := by
      have hXY : π .X ≠ π .Y := fun h => by cases π.injective h
      have hYZ : π .Y ≠ π .Z := fun h => by cases π.injective h
      have hXZ : π .X ≠ π .Z := fun h => by cases π.injective h
      rcases hX : π .X <;> rcases hY : π .Y <;> rcases hZ : π .Z <;>
        simp only [hX, hY, hZ, ne_eq, not_true_eq_false] at hXY hYZ hXZ ⊢ <;> ring
    have hc0 : 0 ≤ (L + 5) * δ := by positivity
    have hc1 : 0 ≤ 12 / (L : ℝ) := by positivity
    have e12 : ∀ x : ℝ, 12 * x / (L : ℝ) = x * (12 / L) := fun x => by ring
    constructor
    · intro Δ ε₀ h0 h1 hε
      have h := hmain Δ ε₀ h0 hε
      have hmax : max 1 ((1 + Δ) / 2) = 1 := max_eq_left (by linarith)
      rw [hmax, e12] at h
      have hZ := mul_nonneg (sub_nonneg.mpr h1) (hρ0 (π .Z))
      have hc := mul_nonneg (sub_nonneg.mpr h1) hc0
      linarith
    · intro Δ ε₀ h1 hε
      have hΔ0 : 0 ≤ Δ := by linarith
      have h := hmain Δ ε₀ hΔ0 hε
      have hmax : max 1 ((1 + Δ) / 2) ≤ Δ := max_le h1 (by linarith)
      rw [e12] at h
      have hm := mul_le_mul_of_nonneg_right hmax hc1
      have hX := mul_nonneg (sub_nonneg.mpr h1) (hρ0 (π .X))
      have hY := mul_nonneg (sub_nonneg.mpr h1) (hρ0 (π .Y))
      have hc := mul_nonneg (sub_nonneg.mpr h1) hc0
      rw [← hsum] at hr
      have hr' := mul_le_mul_of_nonneg_left hr hΔ0
      linarith
  · -- the optimal length
    intro δ L hδ hL
    set ℓ := Real.sqrt (16 / (3 * δ)) with hℓ
    have hℓ0 : 0 < ℓ := Real.sqrt_pos.mpr (by positivity)
    have hℓ2 : ℓ * ℓ = 16 / (3 * δ) := Real.mul_self_sqrt (by positivity)
    have hδℓ : 9 / 4 * ℓ * δ = 12 / ℓ := by
      rw [eq_div_iff hℓ0.ne']
      calc 9 / 4 * ℓ * δ * ℓ = 9 / 4 * δ * (ℓ * ℓ) := by ring
        _ = 12 := by rw [hℓ2]; field_simp; norm_num
    have hδ' : δ = 16 / (3 * (ℓ * ℓ)) := by
      rw [hℓ2]
      field_simp
    have key : 2 * (12 / ℓ) ≤ 9 / 4 * L * δ + 12 / L := by
      have e : 9 / 4 * L * δ + 12 / L - 2 * (12 / ℓ) = 12 * (L - ℓ) ^ 2 / (ℓ * ℓ * L) := by
        rw [hδ']
        field_simp
        ring
      have : 0 ≤ 12 * (L - ℓ) ^ 2 / (ℓ * ℓ * L) := by positivity
      linarith
    linarith

end HoneycombXXZ
