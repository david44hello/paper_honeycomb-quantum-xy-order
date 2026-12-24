-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StarBound
public import HoneycombXXZ.CircuitState
public import HoneycombXXZ.ConstantCap
public import HoneycombXXZ.StatementsC
public import HoneycombXXZ.SumRule
public import HoneycombXXZ.Kraus

/-!
# Theorem 6.2(2): order on the half-line `Δ ≥ 11/4`
-/

@[expose] public section

open scoped Matrix ComplexOrder
open MeasureTheory

noncomputable section

namespace HoneycombXXZ

private lemma spin_apply_diag {V : Type*} [Fintype V] [DecidableEq V]
    (a : Axis) (u : V) (s : V → Bool) :
    spin a u s s = spinMatrix a (s u) (s u) := by
  simp [spin, embed]

private lemma spin_apply_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (a : Axis) {u v : V} (huv : v ≠ u) {s t : V → Bool} (hst : s v ≠ t v) :
    spin a u s t = 0 := by
  unfold spin
  exact embed_apply_of_not (fun _ : Unit => u) _ fun h =>
    hst (h v (by rintro ⟨⟨⟩, hvu⟩; exact huv hvu.symm))

private lemma spin_mul_spin_diag {V : Type*} [Fintype V] [DecidableEq V]
    (a : Axis) {u v : V} (huv : u ≠ v) (s : V → Bool) :
    (spin a u * spin a v) s s = spinMatrix a (s u) (s u) * spinMatrix a (s v) (s v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single s]
  · rw [spin_apply_diag, spin_apply_diag]
  · intro r _ hrs
    by_cases hru : s u = r u
    · have ⟨w, hw⟩ : ∃ w, s w ≠ r w := by
        by_contra h
        push_neg at h
        exact hrs (funext fun w => (h w).symm)
      have hwu : w ≠ u := fun h => hw (h ▸ hru)
      rw [spin_apply_eq_zero a hwu hw, zero_mul]
    · rw [spin_apply_eq_zero a huv (Ne.symm hru), mul_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

private lemma circuitBond_nil (a : Axis) (c : Cell) (α : Fin 3) :
    circuitBond [] a c α = spinMatrix a false false * spinMatrix a false false := by
  unfold circuitBond
  simp only [List.reverse_nil, circuitExpect]
  have huv : (⟨(c, false), Finset.mem_insert_self _ _⟩ :
      ({(c, false), (c + step α, true)} : Finset Site)) ≠
      ⟨(c + step α, true), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ := by
    intro h
    have h2 := congrArg (fun x => x.1.2) h
    simp at h2
  exact spin_mul_spin_diag a huv (fun _ => false)

private lemma circuitComponent_nil_X : circuitComponent [] .X = 0 := by
  unfold circuitComponent
  have h0 : ∀ c α, circuitBond [] .X c α = 0 := fun c α => by
    rw [circuitBond_nil]
    simp [spinMatrix] <;> norm_num
  simp [h0]

private lemma circuitComponent_nil_Y : circuitComponent [] .Y = 0 := by
  unfold circuitComponent
  have h0 : ∀ c α, circuitBond [] .Y c α = 0 := fun c α => by
    rw [circuitBond_nil]
    simp [spinMatrix] <;> norm_num
  simp [h0]

private lemma circuitComponent_nil_Z : circuitComponent [] .Z = 3 / 8 := by
  unfold circuitComponent
  have hZ : ∀ c α, circuitBond [] .Z c α = (1 / 4 : ℂ) := fun c α => by
    rw [circuitBond_nil]
    simp [spinMatrix] <;> norm_num
  simp only [hZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard : ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset Cell).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
  have hval : ((4 : ℕ) : ℂ) * (((3 : ℕ) : ℂ) * (1 / 4 : ℂ)) = ((3 : ℝ) : ℂ) := by norm_num
  rw [hcard, hval, Complex.ofReal_re]

/-- The classical Néel state: `ε₀(Δ) ≤ -(3/8) Δ`. -/
theorem neel_ceiling {Δ ε₀ : ℝ} (hε : IsGroundEnergyDensity Δ ε₀) : ε₀ ≤ -(3 / 8) * Δ := by
  have hcheck : CircuitCheck .Z [] 0 (-(3 / 8)) := by
    refine ⟨?_, ?_⟩
    · rw [circuitComponent_nil_X, circuitComponent_nil_Y]
      norm_num
    · rw [circuitComponent_nil_Z]
      norm_num
  have h := circuit_ceiling hcheck hε
  push_cast at h
  linarith

/-- For `Δ > 1` the correlation `c_X` of a symmetric state satisfies
`-c_X / (2 Δ) ≤ 1 / (24 (Δ - 1))`. -/
theorem neg_correlation_le {Δ cX cZ ε₀ : ℝ} (hΔ : 1 < Δ) (hstar : -(5 / 12) ≤ 2 * cX + cZ)
    (henergy : 2 * cX + Δ * cZ = 2 / 3 * ε₀) (hneel : ε₀ ≤ -(3 / 8) * Δ) :
    -cX / (2 * Δ) ≤ 1 / (24 * (Δ - 1)) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hΔ0 : 0 ≤ Δ := by linarith
  have h1 : -(5 / 12) * Δ ≤ 2 * (Δ * cX) + Δ * cZ := by
    calc -(5 / 12) * Δ = Δ * -(5 / 12) := by ring
      _ ≤ Δ * (2 * cX + cZ) := mul_le_mul_of_nonneg_left hstar hΔ0
      _ = 2 * (Δ * cX) + Δ * cZ := by ring
  have h2 : -cX * (24 * (Δ - 1)) = 24 * cX - 24 * (Δ * cX) := by ring
  linarith

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have him : (star z * z).im = 0 := by simp [Complex.mul_im]; ring
  have hre : 0 ≤ (star z * z).re := by simp [Complex.mul_re]; nlinarith
  have heq : star z * z = ((star z * z).re : ℂ) := by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]; exact him
  have hnorm : (star z * z).re = ‖z‖ ^ 2 := by
    calc (star z * z).re = |(star z * z).re| := (abs_of_nonneg hre).symm
      _ = ‖(star z * z).re‖ := (Real.norm_eq_abs _).symm
      _ = ‖((star z * z).re : ℂ)‖ := (Complex.norm_real _).symm
      _ = ‖star z * z‖ := by rw [← heq]
      _ = ‖star z‖ * ‖z‖ := norm_mul _ _
      _ = ‖z‖ ^ 2 := by rw [norm_star, sq]
  rw [heq, hnorm]

private lemma bandValue_one (s : Bool) (k : ℝ × ℝ) : bandValue s k 1 = 1 := by
  unfold bandValue
  rw [Matrix.one_mulVec, dotProduct, Fintype.sum_bool]
  simp only [Pi.star_apply, star_mul_self_complex]
  rw [← Complex.ofReal_add, Complex.ofReal_re]
  have hsqrt : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h1 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfalse : ‖bandVector s k false‖ = 1 / Real.sqrt 2 := by
    change ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * 1‖ = _
    rw [mul_one, h1]
  have hsign : ‖((bandSign s : ℝ) : ℂ)‖ = 1 := by
    cases s <;> simp [bandSign]
  have hu : ‖if blochF k = 0 then (1 : ℂ) else star (blochF k) / (‖blochF k‖ : ℂ)‖ = 1 := by
    split_ifs with h
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]
  have htrue : ‖bandVector s k true‖ = 1 / Real.sqrt 2 := by
    change ‖((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ((bandSign s : ℂ) * (if blochF k = 0 then 1 else star (blochF k) / ‖blochF k‖))‖ = _
    rw [norm_mul, norm_mul, h1, hsign, hu, mul_one, mul_one]
  rw [htrue, hfalse, hsqrt]
  norm_num

private def constWeight : Weight where
  kernel R := if R = 0 then (1 : Matrix Bool Bool ℝ) else 0
  summable α β := by
    refine summable_of_ne_finset_zero (s := {(0 : Cell)}) ?_
    intro R hR
    have hR0 : R ≠ 0 := by simpa using hR
    simp [hR0]

private lemma constWeight_kernel_zero : constWeight.kernel 0 = 1 := by
  change (if (0 : Cell) = 0 then (1 : Matrix Bool Bool ℝ) else 0) = 1
  exact if_pos rfl

private lemma constWeight_kernel_ne {R : Cell} (hR : R ≠ 0) : constWeight.kernel R = 0 := by
  change (if R = 0 then (1 : Matrix Bool Bool ℝ) else 0) = 0
  exact if_neg hR

private lemma constWeight_symbol (k : ℝ × ℝ) : constWeight.symbol k = 1 := by
  ext β α
  unfold Weight.symbol constWeight
  rw [tsum_eq_single (0 : Cell)]
  · by_cases h : α = β
    · subst h
      simp [phase, Matrix.one_apply]
    · simp [phase, Matrix.one_apply, h, Ne.symm h]
  · intro R hR
    simp [hR]

private lemma constWeight_isBandDiagonal : constWeight.IsBandDiagonal where
  isHermitian k := by
    rw [constWeight_symbol]
    simp [Matrix.IsHermitian]
  commute k := by
    rw [constWeight_symbol, one_mul, mul_one]
  normalized := by
    rw [constWeight_symbol, bandValue_one]

private lemma staggeredAt_mul_self (a : Comp) (u : Site) :
    LocalAlgebra.staggeredAt a u * LocalAlgebra.staggeredAt a u =
      (1 / 4 : ℂ) • (1 : LocalAlgebra) := by
  unfold LocalAlgebra.staggeredAt
  rw [smul_mul_smul_comm, LocalAlgebra.spinAt_mul_self]
  have hs : (sublatticeSign u.2 : ℂ) * (sublatticeSign u.2 : ℂ) = 1 := by
    cases u.2 <;> simp [sublatticeSign]
  rw [hs, one_smul]

private lemma constWeight_correlation (ω : State) (a : Comp) :
    constWeight.correlation ω a = 1 / 4 := by
  unfold Weight.correlation
  rw [tsum_eq_single (0 : Cell)]
  · have hdiag : ∀ u : Site,
        (ω (LocalAlgebra.staggeredAt a u * LocalAlgebra.staggeredAt a u)).re = 1 / 4 := by
      intro u
      rw [staggeredAt_mul_self]
      have h1 : ω ((1 / 4 : ℂ) • (1 : LocalAlgebra)) = 1 / 4 := by
        change ω.toLinearMap ((1 / 4 : ℂ) • 1) = 1 / 4
        rw [map_smul, ω.map_one, smul_eq_mul, mul_one]
      rw [h1]
      norm_num
    have h0 : (0 : Cell) = (0, 0) := rfl
    simp_rw [constWeight_kernel_zero, h0]
    simp [Matrix.one_apply, Fintype.sum_bool, hdiag] <;> norm_num
  · intro R hR
    simp [constWeight_kernel_ne hR]

private lemma continuous_phase_hl (R : Cell) : Continuous (fun k : ℝ × ℝ => phase k R) := by
  unfold phase
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))))

private lemma continuous_blochF_hl : Continuous blochF := by
  unfold blochF
  exact (continuous_const.add (continuous_phase_hl (1, 0))).add (continuous_phase_hl (0, 1))

private lemma continuous_bandY (s : Bool) : Continuous (bandY s) := by
  unfold bandY
  exact (continuous_const.mul continuous_blochF_hl.norm).div_const 3

private lemma bandY_true_nonneg (k : ℝ × ℝ) : 0 ≤ bandY true k := by
  unfold bandY bandSign
  simp only [↓reduceIte, one_mul]
  exact div_nonneg (norm_nonneg _) (by norm_num)

private lemma bandY_true_le_one (k : ℝ × ℝ) : bandY true k ≤ 1 := by
  unfold bandY bandSign
  simp only [↓reduceIte, one_mul]
  rw [div_le_one (by norm_num : (0 : ℝ) < 3)]
  have hsq : ‖blochF k‖ ^ 2 ≤ 3 ^ 2 := by
    rw [normSq_blochF]
    have h1 := Real.cos_le_one k.1
    have h2 := Real.cos_le_one k.2
    have h3 := Real.cos_le_one (k.1 - k.2)
    linarith
  nlinarith [norm_nonneg (blochF k)]

private lemma bandY_abs_le_one (s : Bool) (k : ℝ × ℝ) : -1 ≤ bandY s k ∧ bandY s k ≤ 1 := by
  cases s
  · have hf : bandY false k = -bandY true k := by simp [bandY, bandSign] <;> ring
    rw [hf]
    constructor <;> linarith [bandY_true_nonneg k, bandY_true_le_one k]
  · exact ⟨by linarith [bandY_true_nonneg k], bandY_true_le_one k⟩

private lemma half_sqrt_sum_eq_inv_sqrt (k : ℝ × ℝ) :
    1 / 2 * (Real.sqrt ((1 + bandY true k) / (1 - bandY true k)) +
      Real.sqrt ((1 + bandY false k) / (1 - bandY false k))) =
    (Real.sqrt (1 - bandY true k ^ 2))⁻¹ := by
  have hfalse : bandY false k = -bandY true k := by
    simp [bandY, bandSign] <;> ring
  rw [hfalse]
  set q := bandY true k
  have hq0 : 0 ≤ q := bandY_true_nonneg k
  have hq1 : q ≤ 1 := bandY_true_le_one k
  by_cases hq : q = 1
  · rw [hq]
    simp
  · have hqlt : q < 1 := lt_of_le_of_ne hq1 hq
    have h1mq : 0 < 1 - q := by linarith
    have h1pq : 0 < 1 + q := by linarith
    have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt (1 - q ^ 2) := Real.sqrt_pos.mpr h1mq2
    have ha : Real.sqrt ((1 + q) / (1 - q)) = (1 + q) / Real.sqrt (1 - q ^ 2) := by
      rw [eq_div_iff hsqrt_pos.ne', ← Real.sqrt_mul (div_nonneg h1pq.le h1mq.le)]
      have hmul : (1 + q) / (1 - q) * (1 - q ^ 2) = (1 + q) ^ 2 := by
        have hfact : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
        rw [hfact]
        field_simp [h1mq.ne']
      rw [hmul, Real.sqrt_sq h1pq.le]
    have hb : Real.sqrt ((1 + -q) / (1 - -q)) = (1 - q) / Real.sqrt (1 - q ^ 2) := by
      rw [← sub_eq_add_neg, sub_neg_eq_add]
      rw [eq_div_iff hsqrt_pos.ne', ← Real.sqrt_mul (div_nonneg h1mq.le h1pq.le)]
      have hmul : (1 - q) / (1 + q) * (1 - q ^ 2) = (1 - q) ^ 2 := by
        have hfact : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
        rw [hfact]
        field_simp [h1pq.ne']
      rw [hmul, Real.sqrt_sq h1mq.le]
    rw [ha, hb, ← add_div, inv_eq_one_div]
    field_simp [hsqrt_pos.ne'] <;> ring

/-- The constant weight in the sum rule of a symmetric state. -/
theorem IsSymmetricState.order_ge_constantCap {Δ : ℝ} (hΔ : 0 < Δ) {ω : State}
    (hω : IsSymmetricState Δ .Z ω) {cX : ℝ}
    (hm : ∀ s k, bandValue s k (momentMatrix ω Δ .Z 1 k) = -3 * cX * (1 + bandY s k)) :
    ∃ m : ℝ, IsOrderParameter ω .Z m ∧
      1 / 4 - Real.sqrt (-cX / (2 * Δ)) * constantCapIntegral ≤ m := by
  have hcoupl : (Comp.Z).coupling Δ = Δ := by simp [Comp.coupling]
  have hg : 0 < (Comp.Z).coupling Δ := by rw [hcoupl]; exact hΔ
  obtain ⟨m, S, hm_ord, hS, hbound⟩ := hω.toIsInfraredState.sumRule hg
  let c : Bool → ℝ × ℝ → ℝ := fun s k =>
    Real.sqrt ((-3 * cX * (1 + bandY s k)) * (chiBar Δ s k / 2))
  have hc_ae : ∀ s, ∀ᵐ k ∂bzMeasure, bandValue s k (S k) ≤ c s k := by
    intro s
    filter_upwards [hbound s] with k hk
    dsimp only at hk
    have h1 := hk.1
    rw [hm s k, hcoupl] at h1
    exact h1
  have hc_eq : ∀ s k, c s k =
      Real.sqrt (-cX / (2 * Δ)) * Real.sqrt ((1 + bandY s k) / (1 - bandY s k)) := by
    intro s k
    dsimp only [c]
    have h1 : (-3 * cX * (1 + bandY s k)) * (chiBar Δ s k / 2) =
        (-cX / (2 * Δ)) * ((1 + bandY s k) / (1 - bandY s k)) := by
      unfold chiBar
      by_cases hy : 1 - bandY s k = 0
      · simp [hy]
      · field_simp [hΔ.ne', hy] <;> ring
    rw [h1, mul_comm, Real.sqrt_mul, mul_comm]
    have hb := bandY_abs_le_one s k
    exact div_nonneg (by linarith) (by linarith)
  have hint_c : ∀ s, Integrable (c s) bzMeasure := by
    intro s
    have hmeas : Measurable (c s) := by
      have hfun : c s = fun k =>
          Real.sqrt (-cX / (2 * Δ)) * Real.sqrt ((1 + bandY s k) / (1 - bandY s k)) :=
        funext (hc_eq s)
      rw [hfun]
      have hy : Measurable (bandY s) := (continuous_bandY s).measurable
      exact measurable_const.mul
        (Real.continuous_sqrt.measurable.comp
          ((measurable_const.add hy).div (measurable_const.sub hy)))
    refine (integrable_constantCap.const_mul (2 * Real.sqrt (-cX / (2 * Δ)))).mono'
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun k => ?_)
    rw [hc_eq s k, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have havg := half_sqrt_sum_eq_inv_sqrt k
    have hle : Real.sqrt ((1 + bandY s k) / (1 - bandY s k)) ≤
        2 * (Real.sqrt (1 - bandY true k ^ 2))⁻¹ := by
      cases s
      · linarith [Real.sqrt_nonneg ((1 + bandY true k) / (1 - bandY true k))]
      · linarith [Real.sqrt_nonneg ((1 + bandY false k) / (1 - bandY false k))]
    calc Real.sqrt (-cX / (2 * Δ)) * Real.sqrt ((1 + bandY s k) / (1 - bandY s k))
        ≤ Real.sqrt (-cX / (2 * Δ)) * (2 * (Real.sqrt (1 - bandY true k ^ 2))⁻¹) :=
          mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (-cX / (2 * Δ)) * (Real.sqrt (1 - bandY true k ^ 2))⁻¹ := by ring
  have hmax : ∀ s k, max 0 (bandValue s k (constWeight.symbol k)) * c s k = c s k := by
    intro s k
    rw [constWeight_symbol, bandValue_one, max_eq_right zero_le_one, one_mul]
  have hint : ∀ s,
      Integrable (fun k => max 0 (bandValue s k (constWeight.symbol k)) * c s k) bzMeasure := by
    intro s
    simp_rw [hmax]
    exact hint_c s
  have hrule := hS.sumRule constWeight constWeight_isBandDiagonal c hc_ae hint
  rw [constWeight_correlation] at hrule
  have hsum_eq :
      1 / 2 * ∑ s, ∫ k, max 0 (bandValue s k (constWeight.symbol k)) * c s k ∂bzMeasure =
        Real.sqrt (-cX / (2 * Δ)) * constantCapIntegral := by
    simp_rw [hmax]
    rw [Fintype.sum_bool, ← integral_add (hint_c true) (hint_c false), ← integral_const_mul]
    have hpt : ∀ k, (1 / 2 : ℝ) * (c true k + c false k) =
        Real.sqrt (-cX / (2 * Δ)) * (Real.sqrt (1 - bandY true k ^ 2))⁻¹ := by
      intro k
      rw [hc_eq true k, hc_eq false k]
      have havg := half_sqrt_sum_eq_inv_sqrt k
      calc (1 / 2 : ℝ) * (Real.sqrt (-cX / (2 * Δ)) *
              Real.sqrt ((1 + bandY true k) / (1 - bandY true k)) +
            Real.sqrt (-cX / (2 * Δ)) *
              Real.sqrt ((1 + bandY false k) / (1 - bandY false k)))
          = Real.sqrt (-cX / (2 * Δ)) * (1 / 2 *
              (Real.sqrt ((1 + bandY true k) / (1 - bandY true k)) +
                Real.sqrt ((1 + bandY false k) / (1 - bandY false k)))) := by ring
        _ = Real.sqrt (-cX / (2 * Δ)) * (Real.sqrt (1 - bandY true k ^ 2))⁻¹ := by rw [havg]
    simp_rw [hpt]
    rw [integral_const_mul]
    rfl
  rw [hsum_eq] at hrule
  exact ⟨m, hm_ord, hrule⟩

/-- **Theorem 6.2(2).** -/
theorem statement62Part2 : Statement62Part2 := by
  refine ⟨constantCapIntegral_lt, fun Δ hΔ ω hω => ?_⟩
  have hΔ_pos : 0 < Δ := by linarith
  have hcoupl : (Comp.Z).coupling Δ = Δ := by simp [Comp.coupling]
  have hg : 0 < (Comp.Z).coupling Δ := by rw [hcoupl]; exact hΔ_pos
  have hinf : IsInfraredState Δ .Z ω := hω.isInfraredState hΔ_pos.le hg
  obtain ⟨ω', hω', hord⟩ := exists_symmetricState hω hinf
  obtain ⟨ε₀, hε₀⟩ := exists_isEnergyDensity Δ .X isPeriodicField_zero
  have hε₀' : IsGroundEnergyDensity Δ ε₀ := hε₀
  obtain ⟨cX, cZ, _, _, hcorr, henergy⟩ := hω'.exists_correlations
  have hstar : -(5 / 12) ≤ 2 * cX + cZ := star_correlation_ge hcorr
  have hneel : ε₀ ≤ -(3 / 8) * Δ := neel_ceiling hε₀'
  have hcX : -cX / (2 * Δ) ≤ 1 / (24 * (Δ - 1)) :=
    neg_correlation_le (by linarith) hstar (henergy ε₀ hε₀') hneel
  have hm1 : ∀ s k, bandValue s k (momentMatrix ω' Δ .Z 1 k) = -3 * cX * (1 + bandY s k) :=
    bandValue_momentMatrix_one_Z hcorr
  obtain ⟨m, hm_ord', hm_ge⟩ := hω'.order_ge_constantCap hΔ_pos hm1
  have hI_nonneg : 0 ≤ constantCapIntegral :=
    integral_nonneg fun k => inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hsqrt_le : Real.sqrt (-cX / (2 * Δ)) ≤ 1 / Real.sqrt (24 * (Δ - 1)) := by
    calc Real.sqrt (-cX / (2 * Δ))
        ≤ Real.sqrt (1 / (24 * (Δ - 1))) := Real.sqrt_le_sqrt hcX
      _ = 1 / Real.sqrt (24 * (Δ - 1)) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hmul_le : Real.sqrt (-cX / (2 * Δ)) * constantCapIntegral ≤
      constantCapIntegral / Real.sqrt (24 * (Δ - 1)) := by
    calc Real.sqrt (-cX / (2 * Δ)) * constantCapIntegral
        ≤ 1 / Real.sqrt (24 * (Δ - 1)) * constantCapIntegral :=
          mul_le_mul_of_nonneg_right hsqrt_le hI_nonneg
      _ = constantCapIntegral / Real.sqrt (24 * (Δ - 1)) := by ring
  have h42_pos : 0 < Real.sqrt 42 := Real.sqrt_pos.mpr (by norm_num)
  have h42_le : Real.sqrt 42 ≤ Real.sqrt (24 * (Δ - 1)) := Real.sqrt_le_sqrt (by linarith)
  have hmono : constantCapIntegral / Real.sqrt (24 * (Δ - 1)) ≤
      constantCapIntegral / Real.sqrt 42 :=
    div_le_div_of_nonneg_left hI_nonneg h42_pos h42_le
  have hnum : 0.0108 < 1 / 4 - constantCapIntegral / Real.sqrt 42 := by
    have h0 : (0 : ℝ) ≤ (1 / 4 - 0.0108) * Real.sqrt 42 :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg 42)
    have hsq : (31 / 20 : ℝ) ^ 2 < ((1 / 4 - 0.0108 : ℝ) * Real.sqrt 42) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hlt : (31 / 20 : ℝ) < (1 / 4 - 0.0108) * Real.sqrt 42 := by
      nlinarith [h0]
    have hdiv : constantCapIntegral / Real.sqrt 42 < 1 / 4 - 0.0108 :=
      (div_lt_iff₀ h42_pos).mpr (lt_trans constantCapIntegral_lt hlt)
    linarith
  exact ⟨m, hord m hm_ord', by linarith, by linarith, hnum⟩

end HoneycombXXZ
