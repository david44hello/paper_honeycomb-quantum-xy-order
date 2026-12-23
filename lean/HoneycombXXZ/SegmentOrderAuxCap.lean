-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SegmentOrderAuxShell
public import HoneycombXXZ.StatementsD

/-!
# Positivity and the linear bound of the cap

* `clusterValue_pos`: a positive definite matrix has a positive expectation value.
* `SegmentRecord.planeCap_le`, `SegmentRecord.axisCap_le`: the linearized caps are below the cap
  operator of the record.
* `SegmentRecord.exists_order_ge`: the order parameter is above the static value minus the cap
  operator.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-! ## Positivity -/

/-- A positive definite matrix is above a positive multiple of the identity. -/
theorem exists_posSemidef_sub {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    ∃ η : ℝ, 0 < η ∧ (A - (η : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  obtain ⟨η, hη, hle⟩ := (CFC.exists_pos_algebraMap_le_iff A hA.isHermitian.isSelfAdjoint).mpr
    fun x hx => hA.isStrictlyPositive.spectrum_pos hx
  refine ⟨η, hη, ?_⟩
  have h : algebraMap ℝ (Matrix n n ℂ) η = (η : ℂ) • (1 : Matrix n n ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    simp
  rw [h, Matrix.le_iff] at hle
  exact hle

/-- A positive semidefinite matrix is a square. -/
theorem exists_star_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : ∃ B : Matrix n n ℂ, A = star B * B := by
  have h0 : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  refine ⟨CFC.sqrt A, ?_⟩
  rw [(CFC.sqrt_nonneg A).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self A h0]

/-- **Positivity.** A positive definite matrix of the cluster has a positive expectation value. -/
theorem clusterValue_pos (ω : State) {M : Matrix ClusterConf ClusterConf ℝ} (hM : M.PosDef) :
    0 < clusterValue ω M := by
  obtain ⟨η, hη, hpsd⟩ := exists_posSemidef_sub (posDef_complex hM)
  obtain ⟨B, hB⟩ := exists_star_mul_self hpsd
  have h1 : M.map (Complex.ofReal : ℝ → ℂ) = star B * B + (η : ℂ) • 1 := by
    rw [← hB, sub_add_cancel]
  have h2 : 0 ≤ (ω (star (siteHom clusterPlace B) * siteHom clusterPlace B)).re :=
    (Complex.nonneg_iff.mp (ω.nonneg _)).1
  rw [clusterValue_apply, h1, map_add, map_mul, map_star, map_smul, map_one, map_add, map_smul,
    ω.map_one, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
  linarith

/-! ## The linear bound of the cap -/

namespace SegmentRecord

variable (r : SegmentRecord)

/-- A number in the interval of an integral is near the rounded slope. -/
theorem abs_sub_slope_le {i : Fin 3} {x : ℝ} (h1 : (r.integralLo i : ℝ) ≤ x)
    (h2 : x ≤ r.integralHi i) : |x - r.slope i| ≤ r.slopeError i := by
  rw [slopeError]
  push_cast
  rw [abs_le]
  constructor
  · have h3 := neg_abs_le ((r.integralLo i : ℝ) - r.slope i)
    have h4 := le_max_left |(r.integralLo i : ℝ) - r.slope i| |(r.integralHi i : ℝ) - r.slope i|
    linarith
  · have h3 := le_abs_self ((r.integralHi i : ℝ) - r.slope i)
    have h4 := le_max_right |(r.integralLo i : ℝ) - r.slope i| |(r.integralHi i : ℝ) - r.slope i|
    linarith

theorem slopeError_nonneg (i : Fin 3) : (0 : ℝ) ≤ r.slopeError i := by
  rw [slopeError]
  push_cast
  exact le_max_of_le_left (abs_nonneg _)

/-- A slope times a correlation, with the error of the slope. -/
theorem mul_le_slope {i : Fin 3} {x y b : ℝ} (h1 : (r.integralLo i : ℝ) ≤ x)
    (h2 : x ≤ r.integralHi i) (hy : |y| ≤ b) :
    x * y ≤ r.slope i * y + r.slopeError i * b := by
  have h3 : (x - r.slope i) * y ≤ r.slopeError i * b := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (r.abs_sub_slope_le h1 h2) hy (abs_nonneg _) (r.slopeError_nonneg i)
  linarith

/-- **Easy plane.** The linearized cap is below the cap operator of the record. -/
theorem planeCap_le (hX : r.comp = .X) {I₀ I₁ I₂ : ℝ} (h0 : I₀ ≤ r.integralHi 0)
    (h1 : (r.integralLo 1 : ℝ) ≤ I₁ ∧ I₁ ≤ r.integralHi 1)
    (h2 : (r.integralLo 2 : ℝ) ≤ I₂ ∧ I₂ ≤ r.integralHi 2) {Δ u v : ℝ} (hΔ : 0 ≤ Δ)
    (hu : |u| ≤ 1 / 4) (hv : |v| ≤ 1 / 4) (σ : ℝ) :
    I₀ + I₁ * (u + Δ * v) + I₂ * (v + Δ * u)
      ≤ r.capConst.eval Δ σ + r.capX.eval Δ σ * u + r.capZ.eval Δ σ * v := by
  have key : ∀ x y : ℝ, |x| ≤ 1 / 4 → |y| ≤ 1 / 4 → |x + Δ * y| ≤ (1 + Δ) / 4 := by
    intro x y hx hy
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hΔ]
    have := mul_le_mul_of_nonneg_left hy hΔ
    linarith
  have h3 := r.mul_le_slope h1.1 h1.2 (key u v hu hv)
  have h4 := r.mul_le_slope h2.1 h2.2 (key v u hv hu)
  have h5 : r.capConst.eval Δ σ + r.capX.eval Δ σ * u + r.capZ.eval Δ σ * v
      = r.integralHi 0 + (r.slope 1 * (u + Δ * v) + r.slopeError 1 * ((1 + Δ) / 4))
        + (r.slope 2 * (v + Δ * u) + r.slopeError 2 * ((1 + Δ) / 4)) := by
    simp only [capConst, capX, capZ, hX, Coef.eval, margin]
    push_cast
    ring
  rw [h5]
  linarith

/-- **Easy axis.** The linearized cap is below the cap operator of the record at the scale `σ`. -/
theorem axisCap_le (hZ : r.comp = .Z) {J₀ J₁ : ℝ} (h0 : J₀ ≤ r.integralHi 0)
    (h1 : (r.integralLo 1 : ℝ) ≤ J₁ ∧ J₁ ≤ r.integralHi 1) (hpos : (0 : ℝ) ≤ r.integralHi 0)
    (hslope : (0 : ℝ) ≤ r.slope 1) {Δ u v q σ : ℝ} (hu0 : 0 ≤ u) (hu : |u| ≤ 1 / 4) (hq : 0 ≤ q)
    (hqσ : q ≤ σ) :
    q * (J₀ + J₁ * u) ≤ r.capConst.eval Δ σ + r.capX.eval Δ σ * u + r.capZ.eval Δ σ * v := by
  have h3 := r.mul_le_slope h1.1 h1.2 hu
  have he1 := r.slopeError_nonneg 1
  have he2 := r.slopeError_nonneg 2
  set T : ℝ := r.integralHi 0 + (r.slopeError 1 + r.slopeError 2) / 4 + r.slope 1 * u with hT
  have hT0 : 0 ≤ T := by
    have := mul_nonneg hslope hu0
    rw [hT]
    linarith
  have h5 : r.capConst.eval Δ σ + r.capX.eval Δ σ * u + r.capZ.eval Δ σ * v = σ * T := by
    simp only [capConst, capX, capZ, hZ, Coef.eval, margin, hT, Prod.fst_zero, Prod.snd_zero]
    push_cast
    ring
  rw [h5]
  calc q * (J₀ + J₁ * u) ≤ q * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) hq
    _ ≤ σ * T := mul_le_mul_of_nonneg_right hqσ hT0

/-! ## The order parameter -/

/-- The tangent weight is positive. -/
theorem tangent_pos (hr : r.Admissible) (y : ℝ) (hy : |y| ≤ 1) : 0 < r.capData.tangent y := by
  obtain ⟨-, hamp, hratio, -⟩ := hr
  have h1 : (0 : ℝ) < r.amp := by exact_mod_cast hamp
  have h2 : |(r.ratio : ℝ)| < 10 ^ 7 := by exact_mod_cast hratio
  have h3 : |(r.ratio : ℝ) * y| < 10 ^ 7 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans_lt h2
  have h4 := (abs_lt.mp h3).1
  have h5 : r.capData.tangent y = (r.amp : ℝ) / 10 ^ 7 * ((10 ^ 7 + (r.ratio : ℝ) * y) / 10 ^ 7) := by
    simp only [CapData.tangent, capData]
    push_cast
    ring
  rw [h5]
  exact mul_pos (by positivity) (div_pos (by linarith) (by positivity))

theorem sum_weights (hr : r.Admissible) : ∑ j, r.capData.weights j = 1 := by
  have h : ((r.weights 0 + r.weights 1 + r.weights 2 + r.weights 3 + r.weights 4 : ℤ) : ℚ)
      = 10 ^ 7 := by
    rw [hr.1]; norm_num
  push_cast at h
  simp only [Fin.sum_univ_five, capData]
  linear_combination h / 10 ^ 7

/-- **The cap.** The order parameter is above the static value minus the cap operator. -/
theorem exists_order_ge (hr : r.Admissible) (hI : r.IntegralCheck) {Δ : ℝ}
    (hlo : (r.lo : ℝ) ≤ Δ) (hhi : Δ ≤ r.hi) {ω : State} (hω : IsSymmetricState Δ r.comp ω)
    {cX cZ : ℝ} (hcX : |cX| ≤ 1 / 4) (hcZ : |cZ| ≤ 1 / 4)
    (hc : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = cX ∧
      ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = cX ∧
      ω (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) = cZ) :
    ∃ m : ℝ, IsOrderParameter ω r.comp m ∧
      r.capData.staticValue ω r.comp
        - (r.capConst.eval Δ (r.secant Δ) + r.capX.eval Δ (r.secant Δ) * (-cX)
          + r.capZ.eval Δ (r.secant Δ) * (-cZ)) ≤ m := by
  have hP := r.tangent_pos hr
  have hsum := r.sum_weights hr
  have hu : |(-cX)| ≤ 1 / 4 := by rwa [abs_neg]
  have hv : |(-cZ)| ≤ 1 / 4 := by rwa [abs_neg]
  obtain ⟨-, -, -, -, -, -, hlt, hplane, haxis⟩ := hr
  rcases hcomp : r.comp with _ | _
  · -- the easy plane
    have hΔ : 0 ≤ Δ := le_trans (by exact_mod_cast (hplane hcomp).1) hlo
    have hI' : r.capData.PlaneCheck r.integralLo r.integralHi := by
      simpa only [IntegralCheck, hcomp] using hI
    rw [hcomp] at hω
    obtain ⟨m, hm, hcap⟩ := hω.order_ge_planeCap hΔ r.capData hP hsum
      (fun s k => bandValue_momentMatrix_one_X hc s k)
    refine ⟨m, hm, le_trans (sub_le_sub_left ?_ _) hcap⟩
    have h := r.planeCap_le hcomp (hI' 0).2 (hI' 1) (hI' 2) hΔ hu hv (r.secant Δ)
    refine le_trans (le_of_eq ?_) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · -- the easy axis
    obtain ⟨h1lo, -, -, hint, hslope⟩ := haxis hcomp
    have hlo0 : (0 : ℚ) < r.lo := lt_trans one_pos h1lo
    have hΔ : 0 < Δ := lt_of_lt_of_le (by exact_mod_cast hlo0) hlo
    have hI' : r.capData.AxisCheck (fun i => r.integralLo i.castSucc)
        fun i => r.integralHi i.castSucc := by
      simpa only [IntegralCheck, hcomp] using hI
    have hpos : (0 : ℝ) ≤ r.integralHi 0 := by
      have : (0 : ℚ) ≤ r.integralHi 0 := div_nonneg (by exact_mod_cast hint) (by positivity)
      exact_mod_cast this
    rw [hcomp] at hω
    have hX : cX ≤ 0 := hω.correlation_nonpos fun c α => ⟨(hc c α).1, (hc c α).2.1⟩
    obtain ⟨m, hm, hcap⟩ := hω.order_ge_axisCap hΔ r.capData hP hsum
      (fun s k => bandValue_momentMatrix_one_Z hc s k)
    refine ⟨m, hm, le_trans (sub_le_sub_left ?_ _) hcap⟩
    exact r.axisCap_le hcomp (hI' 0).2 (hI' 1) hpos (by exact_mod_cast hslope) (by linarith) hu
      (Real.sqrt_nonneg _) (r.sqrt_le_secant hlo0 hlt hlo hhi)

end SegmentRecord

end HoneycombXXZ
