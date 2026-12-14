-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Proofs for Theorem 3.1 (Kraus IR Bound), Lemma 3.2 (`C_{6v}` Averaging), and Eq. (4.2)
-/

namespace HoneycombXY

open scoped Matrix BigOperators ComplexOrder

section KrausIR

private lemma quad_nonneg_of_small_t (K : KrausIRData) (ζ : ℂ) :
    0 ≤ Complex.normSq ζ * K.commExp - 2 * K.g * (ζ * K.crossExp).re + (K.g / 2) * K.κ := by
  set Q : ℝ := Complex.normSq ζ * K.commExp - 2 * K.g * (ζ * K.crossExp).re + (K.g / 2) * K.κ
  by_contra hlt
  push Not at hlt
  have hnegQ : 0 < -Q := by linarith
  obtain ⟨C0, hC0⟩ := K.hrem_bound ζ
  let Cpos : ℝ := max (|C0|) 1
  have hCpos : 0 < Cpos := by positivity
  let t : ℝ := min 1 (Real.sqrt (-Q / (2 * Cpos)))
  have ht_pos : 0 < t := by
    apply lt_min
    · norm_num
    · exact Real.sqrt_pos.mpr (div_pos hnegQ (by positivity))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_sq : t ^ 2 ≤ -Q / (2 * Cpos) := by
    have h1 : t ≤ Real.sqrt (-Q / (2 * Cpos)) := min_le_right _ _
    calc t ^ 2 ≤ Real.sqrt (-Q / (2 * Cpos)) ^ 2 :=
          pow_le_pow_left₀ ht_pos.le h1 2
      _ = -Q / (2 * Cpos) := Real.sq_sqrt (div_nonneg hnegQ.le (by positivity))
  have hrem := hC0 t ht_pos ht_le1
  have hch := K.hchannel ζ t ht_pos
  have hC0_le : C0 ≤ Cpos := le_trans (le_abs_self C0) (le_max_left _ _)
  have hrem_le : K.rem ζ t ≤ Cpos * t ^ 4 := by
    have h1 : K.rem ζ t ≤ |K.rem ζ t| := le_abs_self _
    have h2 : C0 * t ^ 4 ≤ Cpos * t ^ 4 :=
      mul_le_mul_of_nonneg_right hC0_le (by positivity)
    linarith
  have hdiv : Q + Cpos * t ^ 2 ≥ 0 := by
    have hch' : t ^ 2 * Q + K.rem ζ t ≥ 0 := hch
    have h3 : t ^ 2 * (Q + Cpos * t ^ 2) ≥ 0 := by
      have heq : t ^ 2 * (Q + Cpos * t ^ 2) = t ^ 2 * Q + Cpos * t ^ 4 := by ring
      linarith
    exact nonneg_of_mul_nonneg_right h3 (sq_pos_of_pos ht_pos)
  have hmul : Cpos * t ^ 2 ≤ -Q / 2 := by
    calc Cpos * t ^ 2 ≤ Cpos * (-Q / (2 * Cpos)) :=
          mul_le_mul_of_nonneg_left ht_sq hCpos.le
      _ = -Q / 2 := by field_simp
  linarith

private lemma ae_eq_one_of_eq_withDensity
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (f : ℝ → ℝ) (hf_meas : Measurable f)
    (hden : μ = μ.withDensity (fun E => ENNReal.ofReal (f E))) :
    ∀ᵐ E ∂μ, f E = 1 := by
  have hgt : μ {E | 1 < f E} = 0 := by
    have hset : {E : ℝ | 1 < f E} = ⋃ n : ℕ, {E : ℝ | 1 + (1 : ℝ) / ((n : ℝ) + 1) ≤ f E} := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hset]
    refine MeasureTheory.measure_iUnion_null fun n => ?_
    let S : Set ℝ := {E : ℝ | 1 + (1 : ℝ) / ((n : ℝ) + 1) ≤ f E}
    have hSm : MeasurableSet S := measurableSet_le measurable_const hf_meas
    have hEq : μ S = ∫⁻ E in S, ENNReal.ofReal (f E) ∂μ := by
      conv_lhs => rw [hden]
      exact MeasureTheory.withDensity_apply _ hSm
    let c : ENNReal := ENNReal.ofReal (1 + (1 : ℝ) / ((n : ℝ) + 1))
    have hge : c * μ S ≤ μ S := by
      calc c * μ S = ∫⁻ _ in S, c ∂μ := by rw [MeasureTheory.setLIntegral_const]
        _ ≤ ∫⁻ E in S, ENNReal.ofReal (f E) ∂μ :=
            MeasureTheory.setLIntegral_mono' hSm fun E hE => ENNReal.ofReal_le_ofReal hE
        _ = μ S := hEq.symm
    by_contra hne
    have hfin : μ S ≠ ⊤ := MeasureTheory.measure_ne_top μ S
    have hlt_c : (1 : ENNReal) < c := by
      dsimp only [c]
      rw [← ENNReal.ofReal_one]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hlt : μ S < c * μ S := by
      have := ENNReal.mul_lt_mul_left hne hfin hlt_c
      rwa [one_mul] at this
    exact not_lt_of_ge hge hlt
  have hlt_zero : μ {E | f E < 1} = 0 := by
    have hset : {E : ℝ | f E < 1} = ⋃ n : ℕ, {E : ℝ | f E ≤ 1 - (1 : ℝ) / ((n : ℝ) + 2)} := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
        refine ⟨n, ?_⟩
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
    rw [hset]
    refine MeasureTheory.measure_iUnion_null fun n => ?_
    let S : Set ℝ := {E : ℝ | f E ≤ 1 - (1 : ℝ) / ((n : ℝ) + 2)}
    have hSm : MeasurableSet S := measurableSet_le hf_meas measurable_const
    have hEq : μ S = ∫⁻ E in S, ENNReal.ofReal (f E) ∂μ := by
      conv_lhs => rw [hden]
      exact MeasureTheory.withDensity_apply _ hSm
    let c : ENNReal := ENNReal.ofReal (1 - (1 : ℝ) / ((n : ℝ) + 2))
    have hle : μ S ≤ c * μ S := by
      calc μ S = ∫⁻ E in S, ENNReal.ofReal (f E) ∂μ := hEq
        _ ≤ ∫⁻ _ in S, c ∂μ :=
            MeasureTheory.setLIntegral_mono' hSm fun E hE => ENNReal.ofReal_le_ofReal hE
        _ = c * μ S := by rw [MeasureTheory.setLIntegral_const]
    by_contra hne
    have hfin : μ S ≠ ⊤ := MeasureTheory.measure_ne_top μ S
    have hc_lt : c < (1 : ENNReal) := by
      dsimp only [c]
      rw [← ENNReal.ofReal_one]
      apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hlt : c * μ S < μ S := by
      have := ENNReal.mul_lt_mul_left hne hfin hc_lt
      rwa [one_mul] at this
    exact not_lt_of_ge hle hlt
  have hunion : μ {E | f E ≠ 1} = 0 := by
    have hsub : {E : ℝ | f E ≠ 1} ⊆ {E : ℝ | f E < 1} ∪ {E : ℝ | 1 < f E} := by
      intro E hE
      exact lt_or_gt_of_ne hE
    exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_union_null hlt_zero hgt)
  rw [MeasureTheory.ae_iff]
  exact hunion

theorem thm_3_1_kraus_ir_bound_proof (K : KrausIRData) :
    (∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (t : ℝ),
      let I_d : Matrix (Fin d) (Fin d) ℂ := 1
      let P : Matrix (Fin d) (Fin d) ℂ := I_d + (t : ℂ) • B
      let Q : Matrix (Fin d) (Fin d) ℂ := I_d - (t : ℂ) • B
      (1 / 2 : ℂ) • (P.conjTranspose * P + Q.conjTranspose * Q)
        = I_d + ((t ^ 2 : ℝ) : ℂ) • (B.conjTranspose * B)) ∧
    (0 ≤ K.commExp - 2 * K.g * K.crossExp.re + (K.g / 2) * K.κ) ∧
    (Complex.normSq K.crossExp ≤ (K.κ / (2 * K.g)) * K.commExp) ∧
    (K.μF {0} = 0) ∧
    (MeasureTheory.Integrable (fun E : ℝ => E⁻¹) K.μF ∧
      (∫ E : ℝ, E⁻¹ ∂K.μF) ≤ K.κ / (2 * K.g)) ∧
    (∀ k1 k2 : ℝ,
      Complex.normSq (blochF k1 k2)
        = 3 + 2 * Real.cos k1 + 2 * Real.cos k2 + 2 * Real.cos (k1 - k2) ∧
      0 ≤ Complex.normSq (blochF k1 k2) ∧
      Complex.normSq (blochF k1 k2) ≤ 9) ∧
    (∀ (s : Bool) (k1 k2 : ℝ),
      (blochK k1 k2).mulVec (blochVec s k1 k2)
        = ((3 * (1 - blochY s k1 k2) : ℝ) : ℂ) • blochVec s k1 k2) ∧
    (∀ (s : Bool) (k1 k2 : ℝ), blochY s k1 k2 < 1 →
      (star (blochVec s k1 k2) ⬝ᵥ (K.M_ir k1 k2).mulVec (blochVec s k1 k2)).re
        ≤ chiBar K.g s k1 k2 / 2) := by
  -- Part 0: Exact Kraus trace-preservation identity (pure matrix algebra)
  have hpart0 : ∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (t : ℝ),
      let I_d : Matrix (Fin d) (Fin d) ℂ := 1
      let P : Matrix (Fin d) (Fin d) ℂ := I_d + (t : ℂ) • B
      let Q : Matrix (Fin d) (Fin d) ℂ := I_d - (t : ℂ) • B
      (1 / 2 : ℂ) • (P.conjTranspose * P + Q.conjTranspose * Q)
        = I_d + ((t ^ 2 : ℝ) : ℂ) • (B.conjTranspose * B) := by
    intro d B t I_d P Q
    dsimp only [P, Q, I_d]
    have hstar_t : star (t : ℂ) = (t : ℂ) := by simp
    have hP : (1 + (t : ℂ) • B)ᴴ * (1 + (t : ℂ) • B)
        = 1 + (t : ℂ) • B + (t : ℂ) • Bᴴ + ((t : ℂ) * (t : ℂ)) • (Bᴴ * B) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hstar_t,
        add_mul, mul_add, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul, one_mul, smul_smul]
      abel
    have hQ : (1 - (t : ℂ) • B)ᴴ * (1 - (t : ℂ) • B)
        = 1 - (t : ℂ) • B - (t : ℂ) • Bᴴ + ((t : ℂ) * (t : ℂ)) • (Bᴴ * B) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hstar_t,
        sub_mul, mul_sub, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul, one_mul, smul_smul]
      abel
    rw [hP, hQ]
    have hsum : (1 + (t : ℂ) • B + (t : ℂ) • Bᴴ + ((t : ℂ) * (t : ℂ)) • (Bᴴ * B))
        + (1 - (t : ℂ) • B - (t : ℂ) • Bᴴ + ((t : ℂ) * (t : ℂ)) • (Bᴴ * B))
        = (2 : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (Bᴴ * B)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hsum, smul_smul]
    norm_num
  -- Part 1a: Variational inequality (ζ = 1)
  have hpart1a : 0 ≤ K.commExp - 2 * K.g * K.crossExp.re + (K.g / 2) * K.κ := by
    simpa using quad_nonneg_of_small_t K 1
  -- Part 1b: Optimized quadratic bound
  have hpart1b : Complex.normSq K.crossExp ≤ (K.κ / (2 * K.g)) * K.commExp := by
    have hg_pos := K.hg_pos
    have hκ_nn := K.hκ_nonneg
    by_cases hA : K.commExp = 0
    · rw [hA, mul_zero]
      by_contra hgt
      push Not at hgt
      let R : ℝ := (K.κ / (2 * Complex.normSq K.crossExp)) + 1
      have hR : 0 < R := by positivity
      have hq := quad_nonneg_of_small_t K ((R : ℂ) * star K.crossExp)
      rw [hA, mul_zero] at hq
      have hre : ((R : ℂ) * star K.crossExp * K.crossExp).re = R * Complex.normSq K.crossExp := by
        rw [mul_assoc, Complex.star_def, Complex.conj_mul', Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [hre] at hq
      have hmul : R * Complex.normSq K.crossExp = K.κ / 2 + Complex.normSq K.crossExp := by
        dsimp only [R]; field_simp
      rw [hmul] at hq
      nlinarith
    · have hA_pos : 0 < K.commExp := lt_of_le_of_ne K.hcomm_nonneg (Ne.symm hA)
      let c : ℝ := K.g / K.commExp
      have hq := quad_nonneg_of_small_t K ((c : ℂ) * star K.crossExp)
      have hns : Complex.normSq ((c : ℂ) * star K.crossExp)
          = c ^ 2 * Complex.normSq K.crossExp := by
        rw [map_mul, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj]
        ring
      have hre : ((c : ℂ) * star K.crossExp * K.crossExp).re = c * Complex.normSq K.crossExp := by
        rw [mul_assoc, Complex.star_def, Complex.conj_mul', Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [hns, hre] at hq
      have hsimp : c ^ 2 * Complex.normSq K.crossExp * K.commExp
          - 2 * K.g * (c * Complex.normSq K.crossExp)
          = -(K.g ^ 2 / K.commExp) * Complex.normSq K.crossExp := by
        dsimp only [c]; field_simp; ring
      rw [hsimp] at hq
      have h1 : K.g ^ 2 * Complex.normSq K.crossExp ≤ (K.g / 2) * K.κ * K.commExp := by
        have hmul_nn := mul_nonneg hq hA_pos.le
        have hmul_eq : (-(K.g ^ 2 / K.commExp) * Complex.normSq K.crossExp + K.g / 2 * K.κ) * K.commExp
            = -K.g ^ 2 * Complex.normSq K.crossExp + K.g / 2 * K.κ * K.commExp := by
          field_simp
        linarith
      have hdiv : K.g ^ 2 * Complex.normSq K.crossExp ≤ K.g ^ 2 * ((K.κ / (2 * K.g)) * K.commExp) := by
        have heq : K.g ^ 2 * ((K.κ / (2 * K.g)) * K.commExp) = (K.g / 2) * K.κ * K.commExp := by
          field_simp
        linarith
      exact le_of_mul_le_mul_left hdiv (sq_pos_of_pos hg_pos)
  -- Part 2: Zero-mode elimination and inverse-moment bound
  have hfin : MeasureTheory.IsFiniteMeasure K.μF := ⟨K.hμF_finite⟩
  have hpart2a : K.μF {0} = 0 := by
    conv_lhs => rw [K.hμF_radon]
    rw [MeasureTheory.withDensity_apply _ (measurableSet_singleton 0)]
    have hzero : ∫⁻ E in ({0} : Set ℝ), ENNReal.ofReal (K.ρ E * E) ∂K.μF
        = ∫⁻ _ in ({0} : Set ℝ), (0 : ENNReal) ∂K.μF :=
      MeasureTheory.setLIntegral_congr_fun (measurableSet_singleton 0) fun E hE => by
        simp [Set.mem_singleton_iff.mp hE]
    rw [hzero, MeasureTheory.lintegral_zero]
  have hae_one : ∀ᵐ E ∂K.μF, K.ρ E * E = 1 :=
    ae_eq_one_of_eq_withDensity K.μF (fun E => K.ρ E * E)
      (K.hρ_meas.mul measurable_id) K.hμF_radon
  have hae_inv : ∀ᵐ E ∂K.μF, K.ρ E ^ 2 * E = E⁻¹ := by
    filter_upwards [hae_one] with E hE
    have hE_ne : E ≠ 0 := by intro h0; rw [h0, mul_zero] at hE; norm_num at hE
    have hρ_eq : K.ρ E = E⁻¹ := by
      calc K.ρ E = (K.ρ E * E) * E⁻¹ := by field_simp
        _ = 1 * E⁻¹ := by rw [hE]
        _ = E⁻¹ := one_mul _
    rw [hρ_eq]
    field_simp
  have hpart2b : MeasureTheory.Integrable (fun E : ℝ => E⁻¹) K.μF ∧
      (∫ E : ℝ, E⁻¹ ∂K.μF) ≤ K.κ / (2 * K.g) := by
    refine ⟨K.hρ_int.congr hae_inv, ?_⟩
    rw [← MeasureTheory.integral_congr_ae hae_inv]
    exact K.hρ_norm
  -- Part 3a: Bloch structure factor norm
  have hpart3a : ∀ k1 k2 : ℝ,
      Complex.normSq (blochF k1 k2)
        = 3 + 2 * Real.cos k1 + 2 * Real.cos k2 + 2 * Real.cos (k1 - k2) ∧
      0 ≤ Complex.normSq (blochF k1 k2) ∧
      Complex.normSq (blochF k1 k2) ≤ 9 := by
    intro k1 k2
    have hre : (blochF k1 k2).re = 1 + Real.cos k1 + Real.cos k2 := by
      unfold blochF
      have h1 : (-(Complex.I * (k1 : ℂ))) = ((-k1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : (-(Complex.I * (k2 : ℂ))) = ((-k2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.add_re, Complex.add_re, Complex.one_re,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg, Real.cos_neg]
    have him : (blochF k1 k2).im = -Real.sin k1 - Real.sin k2 := by
      unfold blochF
      have h1 : (-(Complex.I * (k1 : ℂ))) = ((-k1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : (-(Complex.I * (k2 : ℂ))) = ((-k2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.add_im, Complex.add_im, Complex.one_im,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg, Real.sin_neg]
      ring
    have hns : Complex.normSq (blochF k1 k2)
        = 3 + 2 * Real.cos k1 + 2 * Real.cos k2 + 2 * Real.cos (k1 - k2) := by
      rw [Complex.normSq_apply, hre, him, Real.cos_sub]
      have hs1 := Real.sin_sq_add_cos_sq k1
      have hs2 := Real.sin_sq_add_cos_sq k2
      nlinarith
    refine ⟨hns, Complex.normSq_nonneg _, ?_⟩
    rw [hns]
    linarith [Real.cos_le_one k1, Real.cos_le_one k2, Real.cos_le_one (k1 - k2)]
  -- Part 3b: Eigenvalue equation for blochK
  have hpart3b : ∀ (s : Bool) (k1 k2 : ℝ),
      (blochK k1 k2).mulVec (blochVec s k1 k2)
        = ((3 * (1 - blochY s k1 k2) : ℝ) : ℂ) • blochVec s k1 k2 := by
    intro s k1 k2
    ext i
    fin_cases i
    · simp only [blochK, blochA, blochVec, blochY, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hf : blochF k1 k2 = 0
      · simp [hf]
      · have hnorm_ne : (‖blochF k1 k2‖ : ℂ) ≠ 0 := by
          exact_mod_cast (norm_ne_zero_iff.mpr hf)
        have hmul : blochF k1 k2 * star (blochF k1 k2) = (‖blochF k1 k2‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          norm_cast
        cases s <;> simp only [hf, ↓reduceIte, Bool.false_eq_true]
        · push_cast; field_simp [hnorm_ne]; simp only [mul_zero, sub_zero, zero_sub, neg_mul]; rw [hmul]; ring
        · push_cast; field_simp [hnorm_ne]; simp only [mul_zero, sub_zero, zero_sub, neg_mul]; rw [hmul]; ring
    · simp only [blochK, blochA, blochVec, blochY, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hf : blochF k1 k2 = 0
      · simp [hf]
      · have hnorm_ne : (‖blochF k1 k2‖ : ℂ) ≠ 0 := by
          exact_mod_cast (norm_ne_zero_iff.mpr hf)
        cases s <;> simp only [hf, ↓reduceIte, Bool.false_eq_true]
        · push_cast; field_simp [hnorm_ne]; ring
        · push_cast; field_simp [hnorm_ne]; ring
  -- Part 3c: Band-projected scalar IR bound
  have hpart3c : ∀ (s : Bool) (k1 k2 : ℝ), blochY s k1 k2 < 1 →
      (star (blochVec s k1 k2) ⬝ᵥ (K.M_ir k1 k2).mulVec (blochVec s k1 k2)).re
        ≤ chiBar K.g s k1 k2 / 2 := by
    intro s k1 k2 hylt
    have hbound := K.hM_ir_bound k1 k2 (blochVec s k1 k2)
    have heig := hpart3b s k1 k2
    set lam : ℝ := 3 * (1 - blochY s k1 k2)
    have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
    have hnorm_v : (star (blochVec s k1 k2) ⬝ᵥ blochVec s k1 k2).re = 1 := by
      have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
        rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have h0 : blochVec s k1 k2 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
      have hphase_norm :
          let phase : ℂ := if blochF k1 k2 = 0 then 1 else star (blochF k1 k2) / (‖blochF k1 k2‖ : ℂ)
          star phase * phase = 1 := by
        intro phase
        dsimp only [phase]
        by_cases hf : blochF k1 k2 = 0
        · simp [hf]
        · simp only [hf, ↓reduceIte]
          have hc_ne : (‖blochF k1 k2‖ : ℂ) ≠ 0 := by
            exact_mod_cast (norm_ne_zero_iff.mpr hf)
          rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
          have hmul : blochF k1 k2 * (starRingEnd ℂ) (blochF k1 k2) = (‖blochF k1 k2‖ : ℂ) ^ 2 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
          field_simp [hc_ne]
          exact hmul
      have h1_val :
          star (blochVec s k1 k2 1) * blochVec s k1 k2 1 = ((1 / 2 : ℝ) : ℂ) := by
        have hv1 : blochVec s k1 k2 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((if s then (1 : ℂ) else -1) *
              (if blochF k1 k2 = 0 then 1 else star (blochF k1 k2) / (‖blochF k1 k2‖ : ℂ))) := rfl
        rw [hv1]
        set phase : ℂ := if blochF k1 k2 = 0 then 1 else star (blochF k1 k2) / (‖blochF k1 k2‖ : ℂ)
        set sgn : ℂ := if s then (1 : ℂ) else -1
        have hsgn : star sgn * sgn = 1 := by cases s <;> simp [sgn]
        have hrearr :
            star (((1 / Real.sqrt 2 : ℝ) : ℂ) * (sgn * phase)) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * (sgn * phase))
            = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (star sgn * sgn) * (star phase * phase) := by
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
          ring
        rw [hrearr, hsgn, hphase_norm, mul_one, mul_one]
        exact_mod_cast hsq
      have h0_val :
          star (blochVec s k1 k2 0) * blochVec s k1 k2 0 = ((1 / 2 : ℝ) : ℂ) := by
        rw [h0, Complex.star_def, Complex.conj_ofReal]
        exact_mod_cast hsq
      rw [dotProduct, Fin.sum_univ_two]
      simp only [Pi.star_apply, h0_val, h1_val]
      norm_num
    dsimp only at hbound
    rw [heig] at hbound
    have hL : (star ((lam : ℂ) • blochVec s k1 k2) ⬝ᵥ
        (K.M_ir k1 k2).mulVec ((lam : ℂ) • blochVec s k1 k2)).re
        = lam ^ 2 * (star (blochVec s k1 k2) ⬝ᵥ (K.M_ir k1 k2).mulVec (blochVec s k1 k2)).re := by
      rw [Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      simp only [Complex.star_def, Complex.conj_ofReal]
      have hmul : (lam : ℂ) * ((lam : ℂ) * (star (blochVec s k1 k2) ⬝ᵥ (K.M_ir k1 k2).mulVec (blochVec s k1 k2)))
          = ((lam ^ 2 : ℝ) : ℂ) * (star (blochVec s k1 k2) ⬝ᵥ (K.M_ir k1 k2).mulVec (blochVec s k1 k2)) := by
        push_cast; ring
      rw [hmul, Complex.re_ofReal_mul]
    have hR : (star (blochVec s k1 k2) ⬝ᵥ (lam : ℂ) • blochVec s k1 k2).re = lam := by
      rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hnorm_v, mul_one]
    rw [hL, hR] at hbound
    have h2lam_pos : 0 < 2 * lam ^ 2 := by positivity
    have hchi : chiBar K.g s k1 k2 / 2 = (1 / K.g * lam) / (2 * lam ^ 2) := by
      unfold chiBar
      dsimp only [lam]
      have hg_ne : K.g ≠ 0 := ne_of_gt K.hg_pos
      have hlam_ne : 3 * (1 - blochY s k1 k2) ≠ 0 := ne_of_gt hlam_pos
      field_simp [hg_ne, hlam_ne]
    rw [hchi, le_div_iff₀ h2lam_pos]
    linarith
  exact ⟨hpart0, hpart1a, hpart1b, hpart2a, hpart2b, hpart3a, hpart3b, hpart3c⟩

end KrausIR

section C6vAveraging

theorem lem_3_2_c6v_averaging_proof
    {Obs Field : Type*} (S : C6vStateData Obs Field) :
    let ωBar : Obs → ℂ := fun O => (∑ γ : DihedralGroup 6, S.ω γ O) / 12
    let ballBar : ℕ → ℝ := fun R => (∑ γ : DihedralGroup 6, S.ballSeq γ R) / 12
    (∀ O, ωBar (S.commH O) = 0) ∧
    (∀ O, 0 ≤ (ωBar (S.pertOp O)).re) ∧
    (∀ α : Fin 3, ωBar (S.bondOp α) = (((2 / 3 : ℝ) * S.ε0 : ℝ) : ℂ)) ∧
    (∀ h B, 0 ≤ (ωBar (S.pertOp B)).re - 2 * S.g * (ωBar (S.sourceOp h B)).re
      + (S.g / 2) * S.kappa h) ∧
    Filter.Tendsto ballBar Filter.atTop (nhds S.mSq) := by
  intro ωBar ballBar
  have hcard12_nat : Fintype.card (DihedralGroup 6) = 12 := by decide
  have hcard12 : (Fintype.card (DihedralGroup 6) : ℝ) = 12 := by exact_mod_cast hcard12_nat
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro O
    dsimp only [ωBar]
    simp [S.hstat]
  · intro O
    dsimp only [ωBar]
    have hre : ((∑ γ : DihedralGroup 6, S.ω γ (S.pertOp O)) / 12).re
        = (∑ γ : DihedralGroup 6, (S.ω γ (S.pertOp O)).re) / 12 := by
      rw [div_eq_mul_inv, show (12 : ℂ)⁻¹ = ((12⁻¹ : ℝ) : ℂ) by norm_num,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.re_sum, ← div_eq_mul_inv]
    rw [hre]
    exact div_nonneg (Finset.sum_nonneg fun γ _ => S.hpert γ O) (by norm_num)
  · intro α
    exact S.hbond_avg α
  · intro h B
    dsimp only [ωBar]
    have hre_div : ∀ f : DihedralGroup 6 → ℂ,
        ((∑ γ : DihedralGroup 6, f γ) / 12).re
          = (∑ γ : DihedralGroup 6, (f γ).re) / 12 := fun f => by
      rw [div_eq_mul_inv, show (12 : ℂ)⁻¹ = ((12⁻¹ : ℝ) : ℂ) by norm_num,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.re_sum, ← div_eq_mul_inv]
    rw [hre_div, hre_div]
    have hsum : 0 ≤ ∑ γ : DihedralGroup 6,
        ((S.ω γ (S.pertOp B)).re - 2 * S.g * (S.ω γ (S.sourceOp h B)).re + (S.g / 2) * S.kappa h) :=
      Finset.sum_nonneg fun γ _ => S.hkraus γ h B
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard12] at hsum
    linarith
  · obtain ⟨C, hC⟩ := S.hball_diff
    have htend := S.hball_tendsto
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨N1, hN1⟩ := htend (ε / 2) (by linarith)
    let Cabs := max (|C|) 1
    obtain ⟨N2, hN2⟩ := exists_nat_gt (2 * Cabs / ε)
    refine ⟨max N1 N2, fun R hR => ?_⟩
    have hR1 : N1 ≤ R := le_trans (le_max_left _ _) hR
    have hR2 : N2 ≤ R := le_trans (le_max_right _ _) hR
    have h1 : |S.ballSeq 1 R - S.mSq| < ε / 2 := by
      simpa [Real.dist_eq] using hN1 R hR1
    have hdiff_eq : ballBar R - S.ballSeq 1 R
        = (∑ γ : DihedralGroup 6, (S.ballSeq γ R - S.ballSeq 1 R)) / 12 := by
      dsimp only [ballBar]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard12]
      ring
    have hdiff_le : |ballBar R - S.ballSeq 1 R| ≤ Cabs / ((R : ℝ) + 1) := by
      rw [hdiff_eq, abs_div, show |(12 : ℝ)| = 12 by norm_num]
      have hsum_le : |∑ γ : DihedralGroup 6, (S.ballSeq γ R - S.ballSeq 1 R)|
          ≤ ∑ γ : DihedralGroup 6, |S.ballSeq γ R - S.ballSeq 1 R| :=
        Finset.abs_sum_le_sum_abs _ _
      have hterm_le : ∑ γ : DihedralGroup 6, |S.ballSeq γ R - S.ballSeq 1 R|
          ≤ ∑ _γ : DihedralGroup 6, (Cabs / ((R : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun γ _ => ?_
        calc |S.ballSeq γ R - S.ballSeq 1 R| ≤ C / ((R : ℝ) + 1) := hC γ R
          _ ≤ Cabs / ((R : ℝ) + 1) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact le_trans (le_abs_self C) (le_max_left _ _)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard12] at hterm_le
      linarith
    have h2 : Cabs / ((R : ℝ) + 1) < ε / 2 := by
      have hR_gt : 2 * Cabs / ε < (R : ℝ) + 1 := by
        have : (N2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have hmul := (div_lt_iff₀ hε).mp hR_gt
      linarith
    rw [Real.dist_eq]
    calc |ballBar R - S.mSq|
        = |(ballBar R - S.ballSeq 1 R) + (S.ballSeq 1 R - S.mSq)| := by ring_nf
      _ ≤ |ballBar R - S.ballSeq 1 R| + |S.ballSeq 1 R - S.mSq| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring

end C6vAveraging

section DoubleCommutator

private lemma kron2_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A B * kron2 C D = kron2 (A * C) (B * D) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron2, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma kron2_add_left (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 (A + B) C = kron2 A C + kron2 B C := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [kron2, add_mul]

private lemma kron2_add_right (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A (B + C) = kron2 A B + kron2 A C := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [kron2, mul_add]

private lemma kron2_smul_left (z : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 (z • A) B = z • kron2 A B := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [kron2, mul_assoc]

private lemma kron2_smul_right (z : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A (z • B) = z • kron2 A B := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [kron2]; ring

private lemma spin_alg :
    spinX * spinX = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    spinY * spinY = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    spinZ * spinZ = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    spinX * spinY = (Complex.I / 2 : ℂ) • spinZ ∧
    spinY * spinX = (-(Complex.I / 2) : ℂ) • spinZ ∧
    spinY * spinZ = (Complex.I / 2 : ℂ) • spinX ∧
    spinZ * spinY = (-(Complex.I / 2) : ℂ) • spinX ∧
    spinZ * spinX = (Complex.I / 2 : ℂ) • spinY ∧
    spinX * spinZ = (-(Complex.I / 2) : ℂ) • spinY := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [spinX, spinY, spinZ, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
      try (ring_nf; try rw [Complex.I_sq]; ring)

theorem eq_4_2_double_commutator_proof (Δ y _cX _cZ ε0 : ℝ) :
    (let X1 := kron2 spinX (1 : Matrix (Fin 2) (Fin 2) ℂ)
     let X2 := kron2 (1 : Matrix (Fin 2) (Fin 2) ℂ) spinX
     let Z1 := kron2 spinZ (1 : Matrix (Fin 2) (Fin 2) ℂ)
     let Z2 := kron2 (1 : Matrix (Fin 2) (Fin 2) ℂ) spinZ
     let XX := kron2 spinX spinX
     let YY := kron2 spinY spinY
     let ZZ := kron2 spinZ spinZ
     let H := bondHam Δ
     (X1 * (H * X1 - X1 * H) - (H * X1 - X1 * H) * X1 = -(YY + (Δ : ℂ) • ZZ)) ∧
     (X1 * (H * X2 - X2 * H) - (H * X2 - X2 * H) * X1 = (Δ : ℂ) • YY + ZZ) ∧
     (Z1 * (H * Z1 - Z1 * H) - (H * Z1 - Z1 * H) * Z1 = -(XX + YY)) ∧
     (Z1 * (H * Z2 - Z2 * H) - (H * Z2 - Z2 * H) * Z1 = XX + YY)) ∧
    (doubleCommX 1 y ((2 / 9 : ℝ) * ε0) ((2 / 9 : ℝ) * ε0) = -(4 / 3 : ℝ) * ε0 * (1 + y)) ∧
    (doubleCommZ y ((2 / 9 : ℝ) * ε0) = -(4 / 3 : ℝ) * ε0 * (1 + y)) := by
  obtain ⟨hXX, hYY, hZZ, hXY, hYX, hYZ, hZY, hZX, hXZ⟩ := spin_alg
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [bondHam]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- [X1, [H, X1]]
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        kron2_mul, one_mul, mul_one, hXX, hXY, hYX, hXZ, hZX,
        kron2_smul_left, smul_smul]
      ext ⟨a, b⟩ ⟨c, d⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    · -- [X1, [H, X2]]
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        kron2_mul, one_mul, mul_one, hXX, hXY, hYX, hXZ, hZX,
        kron2_smul_left, kron2_smul_right, smul_smul]
      ext ⟨a, b⟩ ⟨c, d⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    · -- [Z1, [H, Z1]]
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        kron2_mul, one_mul, mul_one, hZZ, hXZ, hZX, hYZ, hZY,
        kron2_smul_left, smul_smul]
      ext ⟨a, b⟩ ⟨c, d⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    · -- [Z1, [H, Z2]]
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        kron2_mul, one_mul, mul_one, hZZ, hXZ, hZX, hYZ, hZY,
        kron2_smul_left, kron2_smul_right, smul_smul]
      ext ⟨a, b⟩ ⟨c, d⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
  · unfold doubleCommX; ring
  · unfold doubleCommZ; ring

end DoubleCommutator

end HoneycombXY
