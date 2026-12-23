-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.PlaneSix
public import HoneycombXXZ.PointInterval
public import HoneycombXXZ.StatementsD

/-!
# Theorem 6.1 at the two points `Δ = 0` and `Δ = 2`
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- The bound at `Δ = 2`. -/
theorem order_at_two (hE : CircuitCheck .Z pointCircuit (-2 * pointX) (-pointZ))
    (hI : AxisPointCheck) : HasOrderAbove .Z 2 (1 / 25) := by
  intro ω hω
  have hinf : IsInfraredState 2 .Z ω :=
    IsPeriodicLimit.isInfraredState (a := .Z) (by norm_num) (by norm_num [Comp.coupling]) hω
  obtain ⟨ω', hsym, horder⟩ := exists_symmetricState hω hinf
  obtain ⟨cX, cZ, hX', hZ', hcorr, henergy⟩ := hsym.exists_correlations
  have hX : cX ≤ 0 :=
    hsym.correlation_nonpos (fun c α => ⟨(hcorr c α).1, (hcorr c α).2.1⟩)
  obtain ⟨ε₀, hε₀⟩ := exists_isEnergyDensity 2 .X isPeriodicField_zero
  have hε : IsGroundEnergyDensity 2 ε₀ := hε₀
  have hceil : ε₀ ≤ ((-2 * pointX : ℚ) : ℝ) + ((-pointZ : ℚ) : ℝ) * 2 := circuit_ceiling hE hε
  have hP : ∀ y : ℝ, |y| ≤ 1 → 0 < axisPointCap.tangent y := by
    intro y hy
    norm_num [CapData.tangent, axisPointCap]
  have hsum : ∑ j, axisPointCap.weights j = 1 := by
    norm_num [axisPointCap, Fin.sum_univ_succ]
  have hJ₀ := hI (0 : Fin 2)
  have hJ₁ := hI (1 : Fin 2)
  obtain ⟨m, hm, hcap⟩ :=
    IsSymmetricState.order_ge_axisCap (by norm_num) hsym axisPointCap hP hsum
      (fun s k => bandValue_momentMatrix_one_Z hcorr s k)
  refine ⟨m, horder m hm, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hJ₀ hJ₁
  have hroot : Real.sqrt (2 / 2) = 1 := by norm_num
  rw [hroot, one_mul] at hcap
  have hop := hsym.expect_sixSite hcorr
  have he := henergy ε₀ hε
  have hu1 : -cX ≤ 1 / 4 := by linarith only [(abs_le.mp hX').1]
  have hmul := mul_le_mul_of_nonneg_right hJ₁.2 (neg_nonneg.mpr hX)
  have hpoint : (839 / 1500 : ℝ) < (4 / 3 : ℝ) * ((pointX : ℝ) + (pointZ : ℝ)) := by
    norm_num [pointX, pointZ]
  have h0 := hJ₀.2
  push_cast at hceil h0 hmul
  linarith only [hop, he, hu1, hmul, hpoint, h0, hceil, hcap]

/-- The expectation of a pair operator of the component `X` in a state with equal `XX` and `YY`
correlations. -/
private lemma plane_pair {Δ : ℝ} {a : Comp} {ω : State} (hω : IsSymmetricState Δ a ω)
    (p : Fin 6 × Fin 6) :
    pointSixExpect ω (pairOperator .X p) =
      (sixSign p : ℂ) • ω (spinAt .X (sixSites p.1) * spinAt .X (sixSites p.2)) := by
  have hq (u v : Site) : ω (spinAt .Y u * spinAt .Y v) = ω (spinAt .X u * spinAt .X v) := by
    have hu : quarterTurn (spinAt .X u) = spinAt .Y u := (exists_quarterTurn.choose_spec u).1
    have hv : quarterTurn (spinAt .X v) = spinAt .Y v := (exists_quarterTurn.choose_spec v).1
    have h := hω.quarter (spinAt .X u * spinAt .X v)
    rw [map_mul, hu, hv] at h
    exact h
  simp only [pairOperator, map_smul, map_add, point_expect_spin_mul, hq, smul_eq_mul]
  ring

private lemma plane_walk_zero (ω : State) :
    walkMean ω .X 0 = 1 / 4 := by
  have hspin :
      ω (staggeredAt .X ((0, 0), false) *
        staggeredAt .X ((0, 0), false)) = (1 / 4 : ℂ) := by
    simp [staggeredAt, sublatticeSign, Comp.axis, spinAt_mul_self,
      point_state_smul, ω.map_one]
  simp [walkMean, List.ofFn_zero, hspin]

private lemma plane_walk_one (ω : State) {cX cZ : ℝ}
    (hc : pointCorrelations ω cX cZ) :
    walkMean ω .X 1 = -cX := by
  have hw : ∀ w : Fin 1 → Fin 3,
      (ω (staggeredAt .X ((0, 0), false) *
        staggeredAt .X ((List.ofFn w).foldl walkStep ((0, 0), false)))).re = -cX := by
    intro w
    have hz := (hc (0, 0) (w 0)).1
    simpa [List.ofFn_succ, walkStep, staggeredAt, Comp.axis, sublatticeSign,
      mul_smul_comm, point_state_smul] using
      congrArg Complex.re (congrArg Neg.neg hz)
  unfold walkMean
  simp_rw [hw]
  norm_num <;> ring

private lemma plane_remaining_walks {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) :
    walkMean ω .X 2 =
        (1 / 3 : ℝ) * (1 / 4) +
          (2 / 3 : ℝ) * pointEval ω (meanOperator .X shellTwo) ∧
    walkMean ω .X 3 =
        (5 / 9 : ℝ) * walkMean ω .X 1 +
          (2 / 9 : ℝ) * pointEval ω (meanOperator .X shellThree) +
          (2 / 9 : ℝ) * pointEval ω (meanOperator .X shellFour) := by
  obtain ⟨cX, cZ, _, _, hc, _⟩ := hω.exists_correlations
  let F : Cell → Bool → ℂ := fun d s =>
    ω (spinAt .X ((0, 0), false) * spinAt .X (d, s))
  let G : Site → ℝ := fun u =>
    (ω (staggeredAt .X ((0, 0), false) * staggeredAt .X u)).re

  have hf_false (d : Cell) : G (d, false) = (F d false).re := by
    simp [G, F, staggeredAt, Comp.axis, sublatticeSign]
  have hf_true (d : Cell) : G (d, true) = -(F d true).re := by
    simp [G, F, staggeredAt, Comp.axis, sublatticeSign,
      mul_smul_comm, point_state_smul, point_state_neg]
  have hAA0 : (F (0, 0) false).re = (1 / 4 : ℝ) := by
    norm_num [F, spinAt_mul_self, point_state_smul, ω.map_one]

  have hneg (d : Cell) : F (-d) false = F d false := by
    calc
      F (-d) false =
          ω (spinAt .X (d, false) * spinAt .X ((0, 0), false)) := by
        have hz : ((0, 0) : Cell) = 0 := rfl
        simpa only [F, hz, zero_add, neg_add_cancel] using
          (point_spin_translate hω .X d ((0, 0), false) (-d, false)).symm
      _ = F d false :=
        point_spin_swap ω .X (d, false) ((0, 0), false)

  have h₂r : F (-1, 1) false = F (1, 0) false := by
    convert point_spin_rotate hω .X ((0, 0), false) ((1, 0), false) using 1 <;>
      norm_num [F, rotateSite]
  have h₂s : F (0, 1) false = F (1, 0) false := by
    convert point_spin_reflect hω .X ((0, 0), false) ((1, 0), false) using 1 <;>
      norm_num [F, reflectSite]
  have h₂n₁ : F (-1, 0) false = F (1, 0) false := by
    simpa using hneg (1, 0)
  have h₂n₂ : F (0, -1) false = F (1, 0) false := by
    simpa using (hneg (0, 1)).trans h₂s
  have h₂n₃ : F (1, -1) false = F (1, 0) false := by
    simpa using (hneg (-1, 1)).trans h₂r

  have hN (α : Fin 3) : F (step α) true = (cX : ℂ) := by
    have hz : ((0, 0) : Cell) = 0 := rfl
    simpa only [F, hz, zero_add] using (hc (0, 0) α).1
  have hn₀ : F (0, 0) true = (cX : ℂ) := by
    simpa [step] using hN 0
  have hn₁ : F (-1, 0) true = (cX : ℂ) := by
    simpa [step] using hN 1
  have hn₂ : F (0, -1) true = (cX : ℂ) := by
    simpa [step] using hN 2

  have h₃r₁ : F (1, -1) true = F (-1, -1) true := by
    convert point_spin_rotate hω .X ((0, 0), false) ((-1, -1), true) using 1 <;>
      norm_num [F, rotateSite]
  have h₃r₂ : F (-1, 1) true = F (-1, -1) true := by
    calc
      F (-1, 1) true = F (1, -1) true := by
        convert point_spin_rotate hω .X ((0, 0), false) ((1, -1), true) using 1 <;>
          norm_num [F, rotateSite]
      _ = F (-1, -1) true := h₃r₁

  have h₄s : F (0, -2) true = F (-2, 0) true := by
    convert point_spin_reflect hω .X ((0, 0), false) ((-2, 0), true) using 1 <;>
      norm_num [F, reflectSite]
  have h₄r₁ : F (1, -2) true = F (-2, 0) true := by
    convert point_spin_rotate hω .X ((0, 0), false) ((-2, 0), true) using 1 <;>
      norm_num [F, rotateSite]
  have h₄r₂ : F (0, 1) true = F (-2, 0) true := by
    calc
      F (0, 1) true = F (1, -2) true := by
        convert point_spin_rotate hω .X ((0, 0), false) ((1, -2), true) using 1 <;>
          norm_num [F, rotateSite]
      _ = F (-2, 0) true := h₄r₁
  have h₄r₃ : F (1, 0) true = F (-2, 0) true := by
    calc
      F (1, 0) true = F (0, -2) true := by
        convert point_spin_rotate hω .X ((0, 0), false) ((0, -2), true) using 1 <;>
          norm_num [F, rotateSite]
      _ = F (-2, 0) true := h₄s
  have h₄r₄ : F (-2, 1) true = F (-2, 0) true := by
    calc
      F (-2, 1) true = F (1, 0) true := by
        convert point_spin_rotate hω .X ((0, 0), false) ((1, 0), true) using 1 <;>
          norm_num [F, rotateSite]
      _ = F (-2, 0) true := h₄r₃

  have hm₂ :
      pointSixExpect ω (meanOperator .X shellTwo) = F (1, 0) false := by
    apply point_mean_of_const (pointSixExpect ω) .X shellTwo _ (by decide)
    intro p hp
    rw [plane_pair hω p]
    rw [point_second_sign p hp, point_second_spin hω .X p hp]
    norm_num [F, smul_eq_mul]

  have hp₃ (p : Fin 6 × Fin 6) (hp : p ∈ shellThree) :
      ω (spinAt .X (sixSites p.1) * spinAt .X (sixSites p.2)) =
        F (-1, -1) true := by
    simp [shellThree] at hp
    rcases hp with rfl | rfl
    · change
        ω (spinAt .X ((-1, 0), true) * spinAt .X ((0, 1), false)) = _
      calc
        _ = ω (spinAt .X ((0, 1), false) * spinAt .X ((-1, 0), true)) :=
          point_spin_swap ω .X ((-1, 0), true) ((0, 1), false)
        _ = F (-1, -1) true := by
          convert point_spin_translate hω .X (0, 1)
            ((0, 0), false) ((-1, -1), true) using 1 <;>
            norm_num [F]
    · change
        ω (spinAt .X ((0, -1), true) * spinAt .X ((1, 0), false)) = _
      calc
        _ = ω (spinAt .X ((1, 0), false) * spinAt .X ((0, -1), true)) :=
          point_spin_swap ω .X ((0, -1), true) ((1, 0), false)
        _ = F (-1, -1) true := by
          convert point_spin_translate hω .X (1, 0)
            ((0, 0), false) ((-1, -1), true) using 1 <;>
            norm_num [F]

  have hp₄ (p : Fin 6 × Fin 6) (hp : p ∈ shellFour) :
      ω (spinAt .X (sixSites p.1) * spinAt .X (sixSites p.2)) =
        F (-2, 0) true := by
    simp [shellFour] at hp
    rcases hp with rfl | rfl
    · change
        ω (spinAt .X ((-1, 0), true) * spinAt .X ((1, 0), false)) = _
      calc
        _ = ω (spinAt .X ((1, 0), false) * spinAt .X ((-1, 0), true)) :=
          point_spin_swap ω .X ((-1, 0), true) ((1, 0), false)
        _ = F (-2, 0) true := by
          convert point_spin_translate hω .X (1, 0)
            ((0, 0), false) ((-2, 0), true) using 1 <;>
            norm_num [F]
    · change
        ω (spinAt .X ((0, -1), true) * spinAt .X ((0, 1), false)) = _
      calc
        _ = ω (spinAt .X ((0, 1), false) * spinAt .X ((0, -1), true)) :=
          point_spin_swap ω .X ((0, -1), true) ((0, 1), false)
        _ = F (0, -2) true := by
          convert point_spin_translate hω .X (0, 1)
            ((0, 0), false) ((0, -2), true) using 1 <;>
            norm_num [F]
        _ = F (-2, 0) true := h₄s

  have hs₃ : ∀ p ∈ shellThree, sixSign p = -1 := by decide
  have hs₄ : ∀ p ∈ shellFour, sixSign p = -1 := by decide
  have hm₃ :
      pointSixExpect ω (meanOperator .X shellThree) = -F (-1, -1) true := by
    apply point_mean_of_const (pointSixExpect ω) .X shellThree _ (by decide)
    intro p hp
    rw [plane_pair hω p]
    rw [hs₃ p hp, hp₃ p hp]
    norm_num [smul_eq_mul]
  have hm₄ :
      pointSixExpect ω (meanOperator .X shellFour) = -F (-2, 0) true := by
    apply point_mean_of_const (pointSixExpect ω) .X shellFour _ (by decide)
    intro p hp
    rw [plane_pair hω p]
    rw [hs₄ p hp, hp₄ p hp]
    norm_num [smul_eq_mul]

  have hm₂' :
      pointEval ω (meanOperator .X shellTwo) = (F (1, 0) false).re :=
    congrArg Complex.re hm₂
  have hm₃' :
      pointEval ω (meanOperator .X shellThree) = -(F (-1, -1) true).re := by
    simpa [pointEval] using congrArg Complex.re hm₃
  have hm₄' :
      pointEval ω (meanOperator .X shellFour) = -(F (-2, 0) true).re := by
    simpa [pointEval] using congrArg Complex.re hm₄

  constructor
  · change (∑ w : Fin 2 → Fin 3,
      G ((List.ofFn w).foldl walkStep ((0, 0), false))) / (3 : ℝ) ^ 2 = _
    rw [point_walk_sum_two, hm₂']
    simp only [hf_false, hAA0, h₂r, h₂s, h₂n₁, h₂n₂, h₂n₃]
    norm_num <;> ring
  · change (∑ w : Fin 3 → Fin 3,
      G ((List.ofFn w).foldl walkStep ((0, 0), false))) / (3 : ℝ) ^ 3 = _
    rw [point_walk_sum_three, hm₃', hm₄', plane_walk_one ω hc]
    simp only [hf_true, hn₀, hn₁, hn₂, h₃r₁, h₃r₂,
      h₄s, h₄r₁, h₄r₂, h₄r₃, h₄r₄, Complex.ofReal_re]
    norm_num <;> ring

/-- A product with a factor in a short interval around `177/1000` and a factor of size at most `1/4`. -/
private lemma abs_mul_le_of_mem {I c : ℝ}
    (h1 : (((188809620 / 1073741824 : ℚ)) : ℝ) ≤ I) (h2 : I ≤ (((190430319 / 1073741824 : ℚ)) : ℝ))
    (h3 : -(1 / 4) ≤ c) (h4 : c ≤ 1 / 4) : I * (-c) ≤ 177 / 1000 * (-c) + 3 / 10000 := by
  push_cast at h1 h2
  have h5 : |I - 177 / 1000| ≤ 12 / 10000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h6 : |(-c)| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h7 : (I - 177 / 1000) * (-c) ≤ 12 / 10000 * (1 / 4) :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul h5 h6 (abs_nonneg _) (by norm_num)))
  linarith

/-- The expectation of the six-site operator of the component `X` in a symmetric state. -/
theorem IsSymmetricState.expect_planeSix {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) {cX cZ : ℝ}
    (hc : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = cX ∧
      ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = cX ∧
      ω (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) = cZ) :
    0 ≤ planePointCap.staticValue ω .X
      - (48 / 1000 + 215 / 1000 * (-cX) + 177 / 1000 * (-cZ))
      - 1522 / 1000 * (2 * (-cX) - 2 / 3 * (419 / 1000)) - 1 / 100 := by
  obtain ⟨hZ, hX, hZO, hXO⟩ := point_nearest_means ω hc
  obtain ⟨hw2, hw3⟩ := plane_remaining_walks hω
  obtain ⟨hXT, hZT⟩ := point_second_means hω
  have hstatic :
      planePointCap.staticValue ω .X =
        (13 / 1000 : ℝ) * (1 / 4) + (-218 / 1000 : ℝ) * (-cX) +
        (210 / 1000 : ℝ) * ((1 / 3 : ℝ) * (1 / 4) +
          (2 / 3 : ℝ) * pointEval ω (meanOperator .X shellTwo)) +
        (995 / 1000 : ℝ) * ((5 / 9 : ℝ) * (-cX) +
          (2 / 9 : ℝ) * pointEval ω (meanOperator .X shellThree) +
          (2 / 9 : ℝ) * pointEval ω (meanOperator .X shellFour)) := by
    norm_num [CapData.staticValue, planePointCap, Fin.sum_univ_succ,
      plane_walk_zero, plane_walk_one ω hc, hw2, hw3] <;> ring
  have hvalue :
      pointEval ω planeSixOperator =
        planePointCap.staticValue ω .X - (48 / 1000 + 215 / 1000 * (-cX) + 177 / 1000 * (-cZ))
          - 1522 / 1000 * (2 * (-cX) - 2 / 3 * (419 / 1000)) - 1 / 100 := by
    rw [hstatic]
    norm_num [planeSixOperator, point_eval_add, point_eval_sub, point_eval_neg, point_eval_smul,
      point_eval_one, hZ, hX, hZO, hXO, hXT, hZT] <;> ring
  rw [← hvalue]
  obtain ⟨B, hB⟩ := point_psd_square posSemidef_planeSixOperator
  have hB' : planeSixOperator = star B * B := by
    simpa only [Matrix.star_eq_conjTranspose] using hB
  rw [hB']
  change 0 ≤ (ω (pointSixMap (star B * B))).re
  rw [map_mul, map_star]
  exact (ω.nonneg (pointSixMap B)).1

/-- The bound at `Δ = 0`. -/
theorem order_at_zero (hE : CircuitCheck .X pointCircuit (-pointX - pointZ) (-pointX))
    (hI : PlanePointCheck) : HasOrderAbove .X 0 (1 / 100) := by
  intro ω hω
  have hinf : IsInfraredState 0 .X ω :=
    IsPeriodicLimit.isInfraredState (a := .X) le_rfl (by norm_num [Comp.coupling]) hω
  obtain ⟨ω', hsym, horder⟩ := exists_symmetricState hω hinf
  obtain ⟨cX, cZ, hX', hZ', hcorr, henergy⟩ := hsym.exists_correlations
  have hX : cX ≤ 0 :=
    hsym.correlation_nonpos (fun c α => ⟨(hcorr c α).1, (hcorr c α).2.1⟩)
  obtain ⟨ε₀, hε₀⟩ := exists_isEnergyDensity 0 .X isPeriodicField_zero
  have hε : IsGroundEnergyDensity 0 ε₀ := hε₀
  have hceil : ε₀ ≤ ((-pointX - pointZ : ℚ) : ℝ) + ((-pointX : ℚ) : ℝ) * 0 := circuit_ceiling hE hε
  have hP : ∀ y : ℝ, |y| ≤ 1 → 0 < planePointCap.tangent y := by
    intro y hy
    have h1 := (abs_le.mp hy).1
    norm_num [CapData.tangent, planePointCap]
    linarith only [h1]
  have hsum : ∑ j, planePointCap.weights j = 1 := by
    norm_num [planePointCap, Fin.sum_univ_succ]
  have hI₀ := hI (0 : Fin 3)
  have hI₁ := hI (1 : Fin 3)
  have hI₂ := hI (2 : Fin 3)
  obtain ⟨m, hm, hcap⟩ :=
    IsSymmetricState.order_ge_planeCap le_rfl hsym planePointCap hP hsum
      (fun s k => bandValue_momentMatrix_one_X hcorr s k)
  refine ⟨m, horder m hm, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hI₀ hI₁ hI₂
  simp only [zero_mul, sub_zero] at hcap
  have hop := hsym.expect_planeSix hcorr
  have he := henergy ε₀ hε
  have hu1 : -cX ≤ 1 / 4 := by linarith only [(abs_le.mp hX').1]
  have hv := abs_le.mp hZ'
  have h1 := mul_le_mul_of_nonneg_right hI₁.2 (neg_nonneg.mpr hX)
  have h2 := abs_mul_le_of_mem hI₂.1 hI₂.2 hv.1 hv.2
  have hpoint : (419 / 1500 : ℝ) < (1 / 3 : ℝ) * (2 * ((pointX : ℝ) + (pointZ : ℝ)) / 2) * 2 := by
    norm_num [pointX, pointZ]
  have h0 := hI₀.2
  push_cast at hceil h0 h1 h2
  linarith only [hop, he, hu1, hv.1, hv.2, h1, h2, hpoint, h0, hceil, hcap]

end HoneycombXXZ
