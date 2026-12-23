-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.FirstMoment
public import HoneycombXXZ.Caps
public import HoneycombXXZ.SumRule

/-!
# Lower bounds of the order parameter from linearized caps

The weights are polynomials `w(y)` in the normalized adjacency `A/3`, plus a multiple of the
difference of two fourth-neighbour harmonics. The static functional of `y^j` is the mean correlation
between `A(0,0)` and the end of a walk with `j` steps.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- One step of a walk along a bond of direction `α`. -/
def walkStep (u : Site) (α : Fin 3) : Site :=
  if u.2 then (u.1 - step α, false) else (u.1 + step α, true)

/-- The mean of `⟨τ₀ τ_v⟩` over the ends `v` of all walks with `j` steps from `A(0,0)`. -/
def walkMean (ω : State) (a : Comp) (j : ℕ) : ℝ :=
  (∑ w : Fin j → Fin 3, (ω (staggeredAt a ((0, 0), false) *
    staggeredAt a ((List.ofFn w).foldl walkStep ((0, 0), false)))).re) / 3 ^ j

/-- The static functional of the harmonic `H_L - H_S`: the mean of `⟨τ₀ τ_R⟩` over the three long
fourth-neighbour vectors minus the mean over the three short ones. -/
def harmonicMean (ω : State) (a : Comp) : ℝ :=
  let c : Cell → ℝ := fun R =>
    (ω (staggeredAt a ((0, 0), false) * staggeredAt a (R, false))).re
  (c (2, 0) + c (0, 2) + c (2, -2)) / 3 - (c (1, 1) + c (2, -1) + c (1, -2)) / 3

/-- The static functional `L_𝒲` of a cap. -/
def CapData.staticValue (P : CapData) (ω : State) (a : Comp) : ℝ :=
  ∑ j : Fin 5, (P.weights j : ℝ) * walkMean ω a j + P.angle * harmonicMean ω a

section WeightConstruction

private def walkEnd (α : Bool) {j : ℕ} (w : Fin j → Fin 3) : Site :=
  (List.ofFn w).foldl walkStep ((0, 0), α)

private def walkKernel (j : ℕ) (R : Cell) (α β : Bool) : ℝ :=
  (((Finset.univ : Finset (Fin j → Fin 3)).filter
    fun w => walkEnd α w = (R, β)).card : ℝ) / 3 ^ j

private def walkCells (j : ℕ) : Finset Cell :=
  Finset.univ.biUnion fun α : Bool =>
    Finset.univ.image fun w : Fin j → Fin 3 => (walkEnd α w).1

private def pairDelta (R₀ R : Cell) : ℝ :=
  (if R = R₀ then 1 / 6 else 0) + (if R = -R₀ then 1 / 6 else 0)

private def harmonicCoeff (R : Cell) : ℝ :=
  (pairDelta (2, 0) R + pairDelta (0, 2) R + pairDelta (2, -2) R)
    - (pairDelta (1, 1) R + pairDelta (2, -1) R + pairDelta (1, -2) R)

private def harmonicKernel (R : Cell) (α β : Bool) : ℝ :=
  if α = β then harmonicCoeff R else 0

private def harmonicCells : Finset Cell :=
  {(2, 0), (-2, 0), (0, 2), (0, -2), (2, -2), (-2, 2),
   (1, 1), (-1, -1), (2, -1), (-2, 1), (1, -2), (-1, 2)}

private def capSupport : Finset Cell :=
  (Finset.univ.biUnion fun j : Fin 5 => walkCells j) ∪ harmonicCells

private def capKernel (P : CapData) (R : Cell) (α β : Bool) : ℝ :=
  ∑ j : Fin 5, (P.weights j : ℝ) * walkKernel j R α β + (P.angle : ℝ) * harmonicKernel R α β

private lemma walkKernel_eq_zero_of_notMem {j : ℕ} {R : Cell} (hR : R ∉ walkCells j)
    (α β : Bool) : walkKernel j R α β = 0 := by
  simp only [walkKernel]
  have hempty : ((Finset.univ : Finset (Fin j → Fin 3)).filter
      fun w => walkEnd α w = (R, β)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _ hw
    apply hR
    refine Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, congrArg Prod.fst hw⟩
  simp [hempty]

private lemma pairDelta_eq_zero {R₀ R : Cell} (h1 : R ≠ R₀) (h2 : R ≠ -R₀) :
    pairDelta R₀ R = 0 := by
  simp [pairDelta, h1, h2]

private lemma harmonicCoeff_eq_zero_of_notMem {R : Cell} (hR : R ∉ harmonicCells) :
    harmonicCoeff R = 0 := by
  have hne : ∀ C ∈ harmonicCells, R ≠ C := fun C hC heq => hR (heq ▸ hC)
  have h20 : pairDelta (2, 0) R = 0 :=
    pairDelta_eq_zero (hne _ (by simp [harmonicCells])) (hne _ (by simp [harmonicCells]))
  have h02 : pairDelta (0, 2) R = 0 :=
    pairDelta_eq_zero (hne _ (by simp [harmonicCells])) (hne _ (by simp [harmonicCells]))
  have h2m2 : pairDelta (2, -2) R = 0 :=
    pairDelta_eq_zero (hne _ (by simp [harmonicCells])) (hne _ (by simp [harmonicCells]))
  have h11 : pairDelta (1, 1) R = 0 :=
    pairDelta_eq_zero (hne _ (by simp [harmonicCells])) (hne _ (by simp [harmonicCells]))
  have h2m1 : pairDelta (2, -1) R = 0 :=
    pairDelta_eq_zero (hne _ (by simp [harmonicCells])) (hne _ (by simp [harmonicCells]))
  have h1m2 : pairDelta (1, -2) R = 0 :=
    pairDelta_eq_zero (hne _ (by simp [harmonicCells])) (hne _ (by simp [harmonicCells]))
  simp [harmonicCoeff, h20, h02, h2m2, h11, h2m1, h1m2]

private lemma capKernel_eq_zero_of_notMem (P : CapData) {R : Cell} (hR : R ∉ capSupport)
    (α β : Bool) : capKernel P R α β = 0 := by
  have hwalk : ∀ j : Fin 5, R ∉ walkCells j := by
    intro j hj
    exact hR (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩))
  have hharm : R ∉ harmonicCells := fun hh => hR (Finset.mem_union_right _ hh)
  simp only [capKernel, harmonicKernel, harmonicCoeff_eq_zero_of_notMem hharm, ite_self, mul_zero,
    add_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [walkKernel_eq_zero_of_notMem (hwalk j), mul_zero]

private def capWeight (P : CapData) : Weight where
  kernel := capKernel P
  summable α β := summable_of_ne_finset_zero (s := capSupport) fun R hR => by
    simp [capKernel_eq_zero_of_notMem P hR]

private lemma phase_cell_zero (k : ℝ × ℝ) : phase k (0, 0) = 1 := by
  simp [phase]

private lemma phase_k_zero (R : Cell) : phase (0, 0) R = 1 := by
  simp [phase]

private lemma phase_cell_add (k : ℝ × ℝ) (R S : Cell) :
    phase k (R + S) = phase k R * phase k S := by
  simp only [phase, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_intCast]
  ring

private lemma sum_phase_step (k : ℝ × ℝ) : ∑ γ : Fin 3, phase k (step γ) = star (blochF k) := by
  have h := congrArg (starRingEnd ℂ) (phase_neg_step k)
  rw [map_sum] at h
  simp_rw [conj_phase, neg_neg] at h
  exact h

private lemma phase_add_phase_neg (k : ℝ × ℝ) (R : Cell) :
    phase k R + phase k (-R) = 2 * (Real.cos (k.1 * R.1 + k.2 * R.2) : ℂ) := by
  set θ : ℝ := k.1 * R.1 + k.2 * R.2
  have h1 : phase k R = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    simp only [phase, θ]
    congr 1
    push_cast
    ring
  have h2 : phase k (-R) = Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [phase, θ, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    congr 1
    push_cast
    ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private def finSuccFunEquiv (j : ℕ) : (Fin (j + 1) → Fin 3) ≃ Fin 3 × (Fin j → Fin 3) where
  toFun w := (w 0, fun i => w i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv w := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro k; simp
  right_inv p := by
    rcases p with ⟨γ, w⟩
    refine Prod.ext (by simp) ?_
    funext i
    simp

private lemma list_ofFn_cons {j : ℕ} (γ : Fin 3) (w : Fin j → Fin 3) :
    List.ofFn (Fin.cons γ w) = γ :: List.ofFn w := by
  rw [List.ofFn_succ]
  simp

private lemma foldl_walkStep_shift (d : Cell) (s : Bool) (l : List (Fin 3)) :
    l.foldl walkStep (d, s) =
      (d + (l.foldl walkStep ((0, 0), s)).1, (l.foldl walkStep ((0, 0), s)).2) := by
  induction l generalizing d s with
  | nil => simp
  | cons γ t ih =>
    simp only [List.foldl_cons]
    have hstep : walkStep (d, s) γ =
        (d + (walkStep ((0, 0), s) γ).1, (walkStep ((0, 0), s) γ).2) := by
      cases s <;> simp [walkStep, add_assoc, sub_eq_add_neg]
    rw [hstep, ih, ih (d := (walkStep ((0, 0), s) γ).1)]
    simp [add_assoc]

private lemma sum_walkKernel_mul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (j : ℕ) (α β : Bool) (S : Finset Cell) (hS : walkCells j ⊆ S) (f : Cell → M) :
    ∑ R ∈ S, (walkKernel j R α β) • f R =
      (1 / (3 : ℝ) ^ j) • ∑ w : Fin j → Fin 3,
        if (walkEnd α w).2 = β then f (walkEnd α w).1 else 0 := by
  have h1 : ∀ R, (walkKernel j R α β) • f R =
      (1 / (3 : ℝ) ^ j) • ∑ w ∈ (Finset.univ : Finset (Fin j → Fin 3)).filter
        (fun w => walkEnd α w = (R, β)), f R := by
    intro R
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, walkKernel, div_eq_inv_mul,
      one_div]
  simp_rw [h1, ← Finset.smul_sum]
  refine congrArg ((1 / (3 : ℝ) ^ j) • ·) ?_
  have h2 : ∑ R ∈ S, ∑ w ∈ (Finset.univ : Finset (Fin j → Fin 3)).filter
      (fun w => walkEnd α w = (R, β)), f R =
      ∑ R ∈ S, ∑ w ∈ (Finset.univ : Finset (Fin j → Fin 3)).filter
        (fun w => (walkEnd α w).1 = R), if (walkEnd α w).2 = β then f (walkEnd α w).1 else 0 := by
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun w hw => ?_
    · ext w
      simp [Prod.ext_iff]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact congrArg f hw.1.symm
  rw [h2]
  exact Finset.sum_fiberwise_of_maps_to
    (fun w _ => hS (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩))
    (fun w => if (walkEnd α w).2 = β then f (walkEnd α w).1 else 0)

private lemma sum_phase_walkEnd (j : ℕ) (k : ℝ × ℝ) (α β : Bool) :
    ((1 / (3 : ℝ) ^ j : ℝ) : ℂ) *
      (∑ w : Fin j → Fin 3, if (walkEnd α w).2 = β then phase k (walkEnd α w).1 else 0) =
      (((1 / 3 : ℂ) • blochA k) ^ j) β α := by
  induction j generalizing α β with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [walkEnd, List.ofFn_zero, List.foldl_nil, pow_zero, div_one, Complex.ofReal_one,
      one_mul, phase_cell_zero, Matrix.one_apply]
    cases α <;> cases β <;> simp
  | succ j ih =>
    have hsplit : ∑ w : Fin (j + 1) → Fin 3,
        (if (walkEnd α w).2 = β then phase k (walkEnd α w).1 else 0) =
        (∑ γ : Fin 3, phase k (walkStep ((0, 0), α) γ).1) *
          (∑ w : Fin j → Fin 3,
            if (walkEnd (!α) w).2 = β then phase k (walkEnd (!α) w).1 else 0) := by
      rw [← (finSuccFunEquiv j).symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun w _ => ?_
      have hs : (walkStep ((0, 0), α) γ).2 = !α := by cases α <;> rfl
      have hend : walkEnd α ((finSuccFunEquiv j).symm (γ, w)) =
          ((walkStep ((0, 0), α) γ).1 + (walkEnd (!α) w).1, (walkEnd (!α) w).2) := by
        simp only [finSuccFunEquiv, Equiv.coe_fn_symm_mk, walkEnd, list_ofFn_cons,
          List.foldl_cons]
        conv_lhs =>
          rw [show walkStep ((0, 0), α) γ = ((walkStep ((0, 0), α) γ).1, !α) from
            Prod.ext rfl hs]
        exact foldl_walkStep_shift (walkStep ((0, 0), α) γ).1 (!α) (List.ofFn w)
      rw [hend]
      split_ifs
      · exact phase_cell_add k _ _
      · rw [mul_zero]
    have hstep_sum : ∑ γ : Fin 3, phase k (walkStep ((0, 0), α) γ).1 = blochA k (!α) α := by
      cases α
      · simp only [walkStep, Bool.false_eq_true, ↓reduceIte, zero_add, Bool.not_false, blochA]
        exact sum_phase_step k
      · simp only [walkStep, ↓reduceIte, zero_sub, Bool.not_true, blochA, Bool.false_eq_true]
        exact phase_neg_step k
    have hpow : (((1 / 3 : ℂ) • blochA k) ^ (j + 1)) β α =
        (((1 / 3 : ℂ) • blochA k) ^ j) β (!α) * ((1 / 3 : ℂ) * blochA k (!α) α) := by
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_bool]
      cases α <;> simp [blochA]
    rw [hsplit, hstep_sum, hpow, ← ih (!α) β]
    push_cast [pow_succ]
    ring

private lemma sum_pairDelta_mul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (R₀ : Cell) (h1 : R₀ ∈ capSupport) (h2 : -R₀ ∈ capSupport) (f : Cell → M) :
    ∑ R ∈ capSupport, (pairDelta R₀ R) • f R = (1 / 6 : ℝ) • f R₀ + (1 / 6 : ℝ) • f (-R₀) := by
  simp only [pairDelta, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq', h1, h2, ↓reduceIte]

private lemma sum_phase_pairDelta (k : ℝ × ℝ) (R₀ : Cell)
    (h1 : R₀ ∈ capSupport) (h2 : -R₀ ∈ capSupport) :
    ∑ R ∈ capSupport, (pairDelta R₀ R) • phase k R =
      ((Real.cos (k.1 * R₀.1 + k.2 * R₀.2) / 3 : ℝ) : ℂ) := by
  rw [sum_pairDelta_mul R₀ h1 h2 (phase k)]
  simp only [Complex.real_smul]
  calc ((1 / 6 : ℝ) : ℂ) * phase k R₀ + ((1 / 6 : ℝ) : ℂ) * phase k (-R₀)
      = ((1 / 6 : ℝ) : ℂ) * (phase k R₀ + phase k (-R₀)) := by ring
    _ = ((1 / 6 : ℝ) : ℂ) * (2 * (Real.cos (k.1 * R₀.1 + k.2 * R₀.2) : ℂ)) := by
        rw [phase_add_phase_neg]
    _ = ((Real.cos (k.1 * R₀.1 + k.2 * R₀.2) / 3 : ℝ) : ℂ) := by push_cast; ring

private lemma sum_phase_harmonicCoeff (k : ℝ × ℝ) :
    ∑ R ∈ capSupport, (harmonicCoeff R) • phase k R = (harmonic k : ℂ) := by
  have hm : ∀ C ∈ harmonicCells, C ∈ capSupport := fun C hC => Finset.mem_union_right _ hC
  simp only [harmonicCoeff, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_phase_pairDelta k (2, 0) (hm _ (by simp [harmonicCells])) (hm _ (by simp [harmonicCells])),
    sum_phase_pairDelta k (0, 2) (hm _ (by simp [harmonicCells])) (hm _ (by simp [harmonicCells])),
    sum_phase_pairDelta k (2, -2) (hm _ (by simp [harmonicCells])) (hm _ (by simp [harmonicCells])),
    sum_phase_pairDelta k (1, 1) (hm _ (by simp [harmonicCells])) (hm _ (by simp [harmonicCells])),
    sum_phase_pairDelta k (2, -1) (hm _ (by simp [harmonicCells])) (hm _ (by simp [harmonicCells])),
    sum_phase_pairDelta k (1, -2) (hm _ (by simp [harmonicCells])) (hm _ (by simp [harmonicCells]))]
  have e1 : k.1 * ((2 : ℤ) : ℝ) + k.2 * ((0 : ℤ) : ℝ) = 2 * k.1 := by push_cast; ring
  have e2 : k.1 * ((0 : ℤ) : ℝ) + k.2 * ((2 : ℤ) : ℝ) = 2 * k.2 := by push_cast; ring
  have e3 : k.1 * ((2 : ℤ) : ℝ) + k.2 * ((-2 : ℤ) : ℝ) = 2 * (k.1 - k.2) := by push_cast; ring
  have e4 : k.1 * ((1 : ℤ) : ℝ) + k.2 * ((1 : ℤ) : ℝ) = k.1 + k.2 := by push_cast; ring
  have e5 : k.1 * ((2 : ℤ) : ℝ) + k.2 * ((-1 : ℤ) : ℝ) = 2 * k.1 - k.2 := by push_cast; ring
  have e6 : k.1 * ((1 : ℤ) : ℝ) + k.2 * ((-2 : ℤ) : ℝ) = k.1 - 2 * k.2 := by push_cast; ring
  rw [e1, e2, e3, e4, e5, e6]
  simp only [harmonic]
  push_cast
  ring

private lemma capWeight_symbol (P : CapData) (k : ℝ × ℝ) :
    (capWeight P).symbol k =
      ∑ j : Fin 5, ((P.weights j : ℝ) : ℂ) • ((1 / 3 : ℂ) • blochA k) ^ (j : ℕ)
        + ((P.angle : ℝ) : ℂ) • ((harmonic k : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
  ext β α
  simp only [Weight.symbol, capWeight]
  rw [tsum_eq_sum (s := capSupport) fun R hR => by
    simp [capKernel_eq_zero_of_notMem P hR]]
  simp only [capKernel, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : walkCells j ⊆ capSupport := fun R hR =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hR⟩)
    calc ∑ R ∈ capSupport, phase k R * (((P.weights j : ℝ) : ℂ) * (walkKernel j R α β : ℂ))
        = ((P.weights j : ℝ) : ℂ) * ∑ R ∈ capSupport, (walkKernel j R α β) • phase k R := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun R _ => ?_
            rw [Complex.real_smul]
            ring
      _ = ((P.weights j : ℝ) : ℂ) * (((1 / 3 : ℂ) • blochA k) ^ (j : ℕ)) β α := by
            rw [sum_walkKernel_mul j α β capSupport hsub (phase k), Complex.real_smul,
              sum_phase_walkEnd]
  · calc ∑ R ∈ capSupport, phase k R * (((P.angle : ℝ) : ℂ) * (harmonicKernel R α β : ℂ))
        = ((P.angle : ℝ) : ℂ) * ∑ R ∈ capSupport, (harmonicKernel R α β) • phase k R := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun R _ => ?_
            rw [Complex.real_smul]
            ring
      _ = ((P.angle : ℝ) : ℂ) * ((harmonic k : ℂ) * if β = α then 1 else 0) := by
            refine congrArg (((P.angle : ℝ) : ℂ) * ·) ?_
            by_cases hαβ : α = β
            · subst hαβ
              simp only [harmonicKernel, ↓reduceIte, mul_one]
              exact sum_phase_harmonicCoeff k
            · have hβα : β ≠ α := Ne.symm hαβ
              simp [harmonicKernel, hαβ, hβα]

private lemma blochA_isHermitian (k : ℝ × ℝ) : (blochA k).IsHermitian := by
  ext α β
  cases α <;> cases β <;> simp [Matrix.conjTranspose_apply, blochA]

private lemma isHermitian_pow {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (j : ℕ) : (M ^ j).IsHermitian := by
  induction j with
  | zero => exact Matrix.isHermitian_one
  | succ j ih =>
    rw [pow_succ]
    show (M ^ j * M)ᴴ = M ^ j * M
    rw [Matrix.conjTranspose_mul, ih.eq, hM.eq, ← pow_succ', pow_succ]

private lemma isHermitian_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (r : ℝ) : ((r : ℂ) • M).IsHermitian := by
  show ((r : ℂ) • M)ᴴ = (r : ℂ) • M
  rw [Matrix.conjTranspose_smul, hM.eq, Complex.star_def, Complex.conj_ofReal]

private lemma isHermitian_sum {ι n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  show (∑ i ∈ s, f i)ᴴ = ∑ i ∈ s, f i
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hf i hi).eq

private lemma capWeight_isHermitian (P : CapData) (k : ℝ × ℝ) :
    ((capWeight P).symbol k).IsHermitian := by
  rw [capWeight_symbol]
  have hA : ((1 / 3 : ℂ) • blochA k).IsHermitian := by
    have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by norm_num
    rw [h13]
    exact isHermitian_real_smul (blochA_isHermitian k) (1 / 3)
  have h1 : (∑ j : Fin 5, ((P.weights j : ℝ) : ℂ) • ((1 / 3 : ℂ) • blochA k) ^ (j : ℕ)).IsHermitian :=
    isHermitian_sum _ _ fun j _ => isHermitian_real_smul (isHermitian_pow hA j) _
  have h2 : (((P.angle : ℝ) : ℂ) • ((harmonic k : ℂ) • (1 : Matrix Bool Bool ℂ))).IsHermitian :=
    isHermitian_real_smul (isHermitian_real_smul Matrix.isHermitian_one _) _
  show (_ + _)ᴴ = _ + _
  rw [Matrix.conjTranspose_add, h1.eq, h2.eq]

private lemma capWeight_commute (P : CapData) (k : ℝ × ℝ) :
    (capWeight P).symbol k * blochA k = blochA k * (capWeight P).symbol k := by
  have hpow : ∀ j : ℕ, (((1 / 3 : ℂ) • blochA k) ^ j) * blochA k =
      blochA k * (((1 / 3 : ℂ) • blochA k) ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Matrix.mul_assoc]
      have h1 : ((1 / 3 : ℂ) • blochA k) * blochA k = blochA k * ((1 / 3 : ℂ) • blochA k) := by
        rw [Matrix.smul_mul, Matrix.mul_smul]
      rw [h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  rw [capWeight_symbol, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hpow]
  · simp [Matrix.smul_mul, Matrix.mul_smul]

private lemma cap_bandSign_mul_self (s : Bool) : bandSign s * bandSign s = 1 := by
  cases s <;> norm_num [bandSign]

private lemma blochA_mulVec_bandVector (s : Bool) (k : ℝ × ℝ) :
    blochA k *ᵥ bandVector s k = ((3 * bandY s k : ℝ) : ℂ) • bandVector s k := by
  ext α
  have hy : (3 * bandY s k : ℝ) = bandSign s * ‖blochF k‖ := by
    rw [bandY]
    ring
  rw [Pi.smul_apply, smul_eq_mul, hy]
  by_cases hf : blochF k = 0
  · cases α <;>
      simp [Matrix.mulVec, dotProduct, blochA, bandVector, hf]
  · have hnorm : (‖blochF k‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr hf
    have hmul : blochF k * star (blochF k) = ((‖blochF k‖ : ℂ) ^ 2) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hsign : (bandSign s : ℂ) * (bandSign s : ℂ) = 1 := by
      exact_mod_cast cap_bandSign_mul_self s
    cases α
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, blochA, bandVector, hf,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_mul, add_zero, zero_add,
        mul_one, Complex.ofReal_mul]
      calc blochF k * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              ((bandSign s : ℂ) * (star (blochF k) / (‖blochF k‖ : ℂ))))
          = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (bandSign s : ℂ) *
              ((blochF k * star (blochF k)) / (‖blochF k‖ : ℂ)) := by ring
        _ = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (bandSign s : ℂ) *
              (((‖blochF k‖ : ℂ) ^ 2) / (‖blochF k‖ : ℂ)) := by rw [hmul]
        _ = (bandSign s : ℂ) * (‖blochF k‖ : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
            field_simp [hnorm]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, blochA, bandVector, hf,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_mul, add_zero, zero_add,
        mul_one, Complex.ofReal_mul]
      calc star (blochF k) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
          = ((bandSign s : ℂ) * (bandSign s : ℂ)) * (((‖blochF k‖ : ℂ) / (‖blochF k‖ : ℂ)) *
              (star (blochF k) * ((1 / Real.sqrt 2 : ℝ) : ℂ))) := by
              rw [hsign, div_self hnorm, one_mul, one_mul]
        _ = (bandSign s : ℂ) * (‖blochF k‖ : ℂ) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                ((bandSign s : ℂ) * (star (blochF k) / (‖blochF k‖ : ℂ)))) := by ring

private lemma smul_blochA_pow_mulVec_bandVector (s : Bool) (k : ℝ × ℝ) (j : ℕ) :
    (((1 / 3 : ℂ) • blochA k) ^ j) *ᵥ bandVector s k =
      ((bandY s k : ℂ) ^ j) • bandVector s k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec,
      blochA_mulVec_bandVector, smul_smul, smul_smul, pow_succ']
    congr 1
    push_cast
    ring

private lemma bandPhase_unit (k : ℝ × ℝ) :
    let u : ℂ := if blochF k = 0 then 1 else star (blochF k) / (‖blochF k‖ : ℂ)
    star u * u = 1 := by
  intro u
  by_cases hf : blochF k = 0
  · simp [u, hf]
  · have hnorm : (‖blochF k‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hf
    have hmul : blochF k * (starRingEnd ℂ) (blochF k) = ((‖blochF k‖ : ℂ) ^ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [u, hf, ↓reduceIte, star_div₀, star_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    calc (blochF k / (‖blochF k‖ : ℂ)) * ((starRingEnd ℂ) (blochF k) / (‖blochF k‖ : ℂ))
        = (blochF k * (starRingEnd ℂ) (blochF k)) / ((‖blochF k‖ : ℂ) ^ 2) := by ring
      _ = ((‖blochF k‖ : ℂ) ^ 2) / ((‖blochF k‖ : ℂ) ^ 2) := by rw [hmul]
      _ = 1 := div_self (pow_ne_zero 2 hnorm)

private lemma inv_sqrt_two_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rfl

private lemma star_bandVector_dotProduct_bandVector (s : Bool) (k : ℝ × ℝ) :
    star (bandVector s k) ⬝ᵥ bandVector s k = 1 := by
  set u : ℂ := if blochF k = 0 then 1 else star (blochF k) / (‖blochF k‖ : ℂ)
  set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hu : star u * u = 1 := bandPhase_unit k
  have hc_star : star c = c := by
    simp only [c, Complex.star_def, Complex.conj_ofReal]
  have hc_sq : c * c = (1 / 2 : ℂ) := inv_sqrt_two_mul_self
  have hsign : (bandSign s : ℂ) * (bandSign s : ℂ) = 1 := by
    exact_mod_cast cap_bandSign_mul_self s
  have hsign_star : star (bandSign s : ℂ) = (bandSign s : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hvf : bandVector s k false = c := by simp [bandVector, c]
  have hvt : bandVector s k true = c * ((bandSign s : ℂ) * u) := by simp [bandVector, c, u]
  simp only [dotProduct, Fintype.sum_bool, Pi.star_apply, hvf, hvt, star_mul', hc_star,
    hsign_star]
  calc (c * ((bandSign s : ℂ) * star u)) * (c * ((bandSign s : ℂ) * u)) + c * c
      = (star u * u) * ((bandSign s : ℂ) * (bandSign s : ℂ)) * (c * c) + c * c := by ring
    _ = 1 := by rw [hu, hsign, hc_sq]; ring

private lemma bandValue_capWeight_symbol (P : CapData) (s : Bool) (k : ℝ × ℝ) :
    bandValue s k ((capWeight P).symbol k) = P.bandWeight s k := by
  have hmv : (capWeight P).symbol k *ᵥ bandVector s k = (P.bandWeight s k : ℂ) • bandVector s k := by
    rw [capWeight_symbol, Matrix.add_mulVec, Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec, smul_blochA_pow_mulVec_bandVector, smul_smul]
    rw [Matrix.one_mulVec, ← Finset.sum_smul, ← add_smul]
    congr 1
    simp only [CapData.bandWeight]
    push_cast
    rfl
  rw [bandValue, hmv, dotProduct_smul, star_bandVector_dotProduct_bandVector, smul_eq_mul, mul_one,
    Complex.ofReal_re]

private lemma bandY_true_zero : bandY true (0, 0) = 1 := by
  have hf : blochF (0, 0) = 3 := by
    simp only [blochF, phase_k_zero]
    norm_num
  rw [bandY, bandSign, if_pos rfl, hf]
  norm_num

private lemma harmonic_zero : harmonic (0, 0) = 0 := by
  simp [harmonic]

private lemma capWeight_isBandDiagonal (P : CapData) (hsum : ∑ j, P.weights j = 1) :
    (capWeight P).IsBandDiagonal where
  isHermitian := capWeight_isHermitian P
  commute := capWeight_commute P
  normalized := by
    rw [bandValue_capWeight_symbol, CapData.bandWeight, bandY_true_zero, harmonic_zero]
    simp only [one_pow, mul_one, mul_zero, add_zero]
    rw [← Rat.cast_sum, hsum, Rat.cast_one]

private lemma sublatticeSign_not (s : Bool) :
    (sublatticeSign (!s) : ℂ) = -(sublatticeSign s : ℂ) := by
  cases s <;> simp [sublatticeSign]

private lemma relabel_invertSite_staggeredAt (a : Comp) (u : Site) :
    HoneycombXXZ.relabel invertSite (staggeredAt a u) = -staggeredAt a (invertSite u) := by
  simp only [staggeredAt, map_smul]
  rw [HoneycombXXZ.relabel_spinAt isLatticeSymmetry_invertSite.bijective.injective]
  have hs : (sublatticeSign (invertSite u).2 : ℂ) = -(sublatticeSign u.2 : ℂ) := by
    simpa [invertSite] using sublatticeSign_not u.2
  rw [hs, neg_smul, neg_neg]

private lemma invertSite_walkStep (u : Site) (γ : Fin 3) :
    walkStep (invertSite u) γ = invertSite (walkStep u γ) := by
  cases h : u.2 <;>
    simp [walkStep, invertSite, h, sub_eq_add_neg, neg_add] <;>
    exact add_comm _ _

private lemma invertSite_walkEnd {j : ℕ} (w : Fin j → Fin 3) :
    walkEnd true w = invertSite (walkEnd false w) := by
  have hfold : ∀ (l : List (Fin 3)) (u : Site),
      l.foldl walkStep (invertSite u) = invertSite (l.foldl walkStep u) := by
    intro l
    induction l with
    | nil => intro u; rfl
    | cons γ t ih =>
      intro u
      simp only [List.foldl_cons, invertSite_walkStep, ih]
  simpa [walkEnd, invertSite] using hfold (List.ofFn w) ((0, 0), false)

private lemma corr_invert_eq {Δ : ℝ} {a : Comp} {ω : State} (hω : IsSymmetricState Δ a ω)
    (u v : Site) :
    ω (staggeredAt a (invertSite u) * staggeredAt a (invertSite v)) =
      ω (staggeredAt a u * staggeredAt a v) := by
  have h := hω.invert (staggeredAt a u * staggeredAt a v)
  rw [map_mul, relabel_invertSite_staggeredAt, relabel_invertSite_staggeredAt, neg_mul_neg] at h
  exact h

private lemma corr_neg_eq {Δ : ℝ} {a : Comp} {ω : State} (hω : IsSymmetricState Δ a ω)
    (R : Cell) :
    ω (staggeredAt a ((0, 0), false) * staggeredAt a (-R, false)) =
      ω (staggeredAt a ((0, 0), false) * staggeredAt a (R, false)) := by
  by_cases hR : R = (0, 0)
  · simp [hR]
  · have htr := hω.translate R (staggeredAt a ((0, 0), false) * staggeredAt a (-R, false))
    rw [map_mul, translate_staggeredAt', translate_staggeredAt'] at htr
    have h0R : ((0, 0) : Cell) + R = R := zero_add R
    have hnegR : -R + R = ((0, 0) : Cell) := neg_add_cancel R
    rw [h0R, hnegR] at htr
    have hne : (R, false) ≠ ((0, 0), false) := fun heq => hR (congrArg Prod.fst heq)
    have hcomm : staggeredAt a (R, false) * staggeredAt a ((0, 0), false) =
        staggeredAt a ((0, 0), false) * staggeredAt a (R, false) := by
      simp only [staggeredAt, smul_mul_assoc, mul_smul_comm]
      rw [spinAt_commute a.axis a.axis hne]
    rw [← htr, hcomm]

private lemma corr_true_eq_false {Δ : ℝ} {a : Comp} {ω : State} (hω : IsSymmetricState Δ a ω)
    (R : Cell) :
    ω (staggeredAt a ((0, 0), true) * staggeredAt a (R, true)) =
      ω (staggeredAt a ((0, 0), false) * staggeredAt a (R, false)) := by
  have h1 : ((0, 0), true) = invertSite ((0, 0), false) := by simp [invertSite]
  have h2 : (R, true) = invertSite (-R, false) := by simp [invertSite]
  rw [h1, h2, corr_invert_eq hω, corr_neg_eq hω]

private lemma capWeight_correlation {Δ : ℝ} {a : Comp} {ω : State} (hω : IsSymmetricState Δ a ω)
    (P : CapData) :
    (capWeight P).correlation ω a = P.staticValue ω a := by
  set f : Bool → Bool → Cell → ℝ := fun α β R =>
    (ω (staggeredAt a ((0, 0), α) * staggeredAt a (R, β))).re
  have htsum : (capWeight P).correlation ω a =
      1 / 2 * ∑ R ∈ capSupport, ∑ α : Bool, ∑ β : Bool, capKernel P R α β * f α β R := by
    simp only [Weight.correlation, capWeight, f]
    rw [tsum_eq_sum (s := capSupport) fun R hR => by
      simp [capKernel_eq_zero_of_notMem P hR]]
  rw [htsum]
  have hswap : ∑ R ∈ capSupport, ∑ α : Bool, ∑ β : Bool, capKernel P R α β * f α β R =
      (∑ j : Fin 5, (P.weights j : ℝ) *
        ∑ α : Bool, ∑ β : Bool, ∑ R ∈ capSupport, walkKernel j R α β * f α β R)
      + (P.angle : ℝ) *
        ∑ α : Bool, ∑ β : Bool, ∑ R ∈ capSupport, harmonicKernel R α β * f α β R := by
    simp only [capKernel, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · calc ∑ R ∈ capSupport, ∑ α : Bool, ∑ β : Bool,
            ∑ j : Fin 5, (P.weights j : ℝ) * walkKernel j R α β * f α β R
          = ∑ R ∈ capSupport, ∑ α : Bool, ∑ j : Fin 5, ∑ β : Bool,
              (P.weights j : ℝ) * walkKernel j R α β * f α β R := by
            refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun α _ =>
              Finset.sum_comm
        _ = ∑ R ∈ capSupport, ∑ j : Fin 5, ∑ α : Bool, ∑ β : Bool,
              (P.weights j : ℝ) * walkKernel j R α β * f α β R := by
            refine Finset.sum_congr rfl fun R _ => Finset.sum_comm
        _ = ∑ j : Fin 5, ∑ R ∈ capSupport, ∑ α : Bool, ∑ β : Bool,
              (P.weights j : ℝ) * walkKernel j R α β * f α β R := Finset.sum_comm
        _ = ∑ j : Fin 5, ∑ α : Bool, ∑ R ∈ capSupport, ∑ β : Bool,
              (P.weights j : ℝ) * walkKernel j R α β * f α β R := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j : Fin 5, ∑ α : Bool, ∑ β : Bool, ∑ R ∈ capSupport,
              (P.weights j : ℝ) * walkKernel j R α β * f α β R := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ =>
              Finset.sum_comm
        _ = ∑ j : Fin 5, (P.weights j : ℝ) *
              ∑ α : Bool, ∑ β : Bool, ∑ R ∈ capSupport, walkKernel j R α β * f α β R := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp_rw [mul_assoc, ← Finset.mul_sum]
    · calc ∑ R ∈ capSupport, ∑ α : Bool, ∑ β : Bool,
            (P.angle : ℝ) * harmonicKernel R α β * f α β R
          = ∑ α : Bool, ∑ R ∈ capSupport, ∑ β : Bool,
              (P.angle : ℝ) * harmonicKernel R α β * f α β R := Finset.sum_comm
        _ = ∑ α : Bool, ∑ β : Bool, ∑ R ∈ capSupport,
              (P.angle : ℝ) * harmonicKernel R α β * f α β R := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = (P.angle : ℝ) *
              ∑ α : Bool, ∑ β : Bool, ∑ R ∈ capSupport, harmonicKernel R α β * f α β R := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hswap]
  have hwalk_term : ∀ j : Fin 5,
      ∑ α : Bool, ∑ β : Bool, ∑ R ∈ capSupport, walkKernel j R α β * f α β R =
        2 * walkMean ω a j := by
    intro j
    have hsub : walkCells j ⊆ capSupport := fun R hR =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hR⟩)
    have hα : ∀ α : Bool,
        ∑ β : Bool, ∑ R ∈ capSupport, walkKernel j R α β * f α β R =
          (∑ w : Fin (j : ℕ) → Fin 3,
            (ω (staggeredAt a ((0, 0), α) * staggeredAt a (walkEnd α w))).re) / 3 ^ (j : ℕ) := by
      intro α
      have hβ : ∀ β : Bool,
          ∑ R ∈ capSupport, walkKernel j R α β * f α β R =
            (1 / (3 : ℝ) ^ (j : ℕ)) * ∑ w : Fin (j : ℕ) → Fin 3,
              if (walkEnd α w).2 = β then
                (ω (staggeredAt a ((0, 0), α) * staggeredAt a (walkEnd α w))).re
              else 0 := by
        intro β
        have h := sum_walkKernel_mul (M := ℝ) j α β capSupport hsub (f α β)
        simp only [smul_eq_mul] at h
        rw [h]
        refine congrArg ((1 / (3 : ℝ) ^ (j : ℕ)) * ·) ?_
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs with hw
        · simp only [f, ← hw, Prod.mk.eta]
        · rfl
      simp_rw [hβ, ← Finset.mul_sum]
      rw [Finset.sum_comm, one_div, inv_mul_eq_div]
      refine congrArg (· / (3 : ℝ) ^ (j : ℕ)) ?_
      refine Finset.sum_congr rfl fun w _ => ?_
      simp
    rw [Fintype.sum_bool, hα true, hα false]
    have htrue : ∑ w : Fin (j : ℕ) → Fin 3,
        (ω (staggeredAt a ((0, 0), true) * staggeredAt a (walkEnd true w))).re =
        ∑ w : Fin (j : ℕ) → Fin 3,
          (ω (staggeredAt a ((0, 0), false) * staggeredAt a (walkEnd false w))).re := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have h0 : ((0, 0), true) = invertSite ((0, 0), false) := by simp [invertSite]
      rw [h0, invertSite_walkEnd w, corr_invert_eq hω]
    rw [htrue, walkMean]
    simp only [walkEnd]
    ring
  have hharm_term :
      ∑ α : Bool, ∑ β : Bool, ∑ R ∈ capSupport, harmonicKernel R α β * f α β R =
        2 * harmonicMean ω a := by
    have hm : ∀ C ∈ harmonicCells, C ∈ capSupport := fun C hC => Finset.mem_union_right _ hC
    have hα : ∀ α : Bool,
        ∑ β : Bool, ∑ R ∈ capSupport, harmonicKernel R α β * f α β R = harmonicMean ω a := by
      intro α
      have hβ : ∑ β : Bool, ∑ R ∈ capSupport, harmonicKernel R α β * f α β R =
          ∑ R ∈ capSupport, (harmonicCoeff R) • f false false R := by
        rw [Fintype.sum_bool]
        cases α
        · simp only [harmonicKernel, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero,
            zero_add, smul_eq_mul]
        · simp only [harmonicKernel, Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero,
            add_zero, smul_eq_mul]
          refine Finset.sum_congr rfl fun R _ => ?_
          simp only [f, corr_true_eq_false hω]
      rw [hβ]
      have hpair : ∀ R₀ : Cell, R₀ ∈ capSupport → -R₀ ∈ capSupport →
          ∑ R ∈ capSupport, (pairDelta R₀ R) • f false false R = f false false R₀ / 3 := by
        intro R₀ h1 h2
        rw [sum_pairDelta_mul R₀ h1 h2 (f false false)]
        have hneg : f false false (-R₀) = f false false R₀ := by
          simp only [f, corr_neg_eq hω]
        simp only [smul_eq_mul, hneg]
        ring
      simp only [harmonicCoeff, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hpair (2, 0) (hm _ (by simp [harmonicCells])) (hm _ (by simp [harmonicCells])),
        hpair (0, 2) (hm _ (by simp [harmonicCells])) (hm _ (by simp [harmonicCells])),
        hpair (2, -2) (hm _ (by simp [harmonicCells])) (hm _ (by simp [harmonicCells])),
        hpair (1, 1) (hm _ (by simp [harmonicCells])) (hm _ (by simp [harmonicCells])),
        hpair (2, -1) (hm _ (by simp [harmonicCells])) (hm _ (by simp [harmonicCells])),
        hpair (1, -2) (hm _ (by simp [harmonicCells])) (hm _ (by simp [harmonicCells]))]
      simp only [harmonicMean, f]
      ring
    rw [Fintype.sum_bool, hα true, hα false]
    ring
  simp_rw [hwalk_term, hharm_term]
  simp only [CapData.staticValue, mul_add, ← mul_assoc, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => by ring
  · ring

end WeightConstruction

/-- The spatial kernel of the weight of a cap. -/
theorem CapData.exists_weight (P : CapData) (hsum : ∑ j, P.weights j = 1) :
    ∃ W : Weight, W.IsBandDiagonal ∧ (∀ s k, bandValue s k (W.symbol k) = P.bandWeight s k) ∧
      ∀ (Δ : ℝ) (a : Comp) (ω : State), IsSymmetricState Δ a ω →
        W.correlation ω a = P.staticValue ω a :=
  ⟨capWeight P, capWeight_isBandDiagonal P hsum, bandValue_capWeight_symbol P,
    fun _ _ _ hω => capWeight_correlation hω P⟩

section CorrelationSign

private lemma bandValue_true_add_bandValue_false (k : ℝ × ℝ) (M : Matrix Bool Bool ℂ) :
    bandValue true k M + bandValue false k M = (M false false + M true true).re := by
  set u : ℂ := if blochF k = 0 then 1 else star (blochF k) / (‖blochF k‖ : ℂ)
  set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hu : star u * u = 1 := bandPhase_unit k
  have hc_star : star c = c := by
    simp only [c, Complex.star_def, Complex.conj_ofReal]
  have hc_sq : c * c = (1 / 2 : ℂ) := inv_sqrt_two_mul_self
  have htf : bandVector true k false = c := by simp [bandVector, c]
  have htt : bandVector true k true = c * u := by simp [bandVector, bandSign, c, u]
  have hff : bandVector false k false = c := by simp [bandVector, c]
  have hft : bandVector false k true = -(c * u) := by
    simp only [bandVector, bandSign, Bool.false_eq_true, ↓reduceIte, c, u]
    push_cast
    ring
  have hsum :
      star (bandVector true k) ⬝ᵥ M *ᵥ bandVector true k +
        star (bandVector false k) ⬝ᵥ M *ᵥ bandVector false k =
        M false false + M true true := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, Pi.star_apply, htf, htt, hff, hft,
      star_neg, star_mul', hc_star]
    calc (c * star u) * (M true true * (c * u) + M true false * c)
          + c * (M false true * (c * u) + M false false * c)
          + (-(c * star u) * (M true true * -(c * u) + M true false * c)
            + c * (M false true * -(c * u) + M false false * c))
        = (2 * (c * c)) * M false false + (2 * (c * c) * (star u * u)) * M true true := by ring
      _ = M false false + M true true := by rw [hc_sq, hu]; ring
  rw [bandValue, bandValue, ← Complex.add_re, hsum]

private lemma spinAt_commute_bondAt (Δ : ℝ) (a : Axis) {w : Site} {b : Cell × Fin 3}
    (hw1 : w ≠ (b.1, false)) (hw2 : w ≠ (b.1 + step b.2, true)) :
    spinAt a w * bondAt Δ b = bondAt Δ b * spinAt a w := by
  have hpair : ∀ c : Axis,
      spinAt a w * (spinAt c (b.1, false) * spinAt c (b.1 + step b.2, true)) =
        (spinAt c (b.1, false) * spinAt c (b.1 + step b.2, true)) * spinAt a w := by
    intro c
    rw [← mul_assoc, spinAt_commute a c hw1, mul_assoc, spinAt_commute a c hw2, ← mul_assoc]
  simp only [bondAt, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hpair]

private lemma spinAt_commute_commutatorH (Δ : ℝ) (a : Axis) (α : Bool) {R : Cell}
    (hR : R ≠ (0, 0)) :
    spinAt a ((0, 0), α) * commutatorH Δ (spinAt a (R, α)) =
      commutatorH Δ (spinAt a (R, α)) * spinAt a ((0, 0), α) := by
  set w : Site := ((0, 0), α)
  have hcommH : commutatorH Δ (spinAt a (R, α)) =
      ∑ b ∈ bondsMeeting {(R, α)}, (bondAt Δ b * spinAt a (R, α) - spinAt a (R, α) * bondAt Δ b) :=
    commutatorH_ofLocal Δ {(R, α)} (spin a ⟨(R, α), Finset.mem_singleton_self _⟩)
      (Finset.Subset.refl _)
  rw [hcommH, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwR : w ≠ (R, α) := fun heq => hR (congrArg Prod.fst heq).symm
  have hw1 : w ≠ (b.1, false) := by
    rcases mem_bondsMeeting.mp hb with h | h
    · rw [Finset.mem_singleton] at h
      intro heq
      exact hR (congrArg Prod.fst (h.symm.trans heq.symm))
    · rw [Finset.mem_singleton] at h
      intro heq
      have h1 : α = true := (congrArg Prod.snd h).symm
      have h2 : α = false := congrArg Prod.snd heq
      exact Bool.noConfusion (h1.symm.trans h2)
  have hw2 : w ≠ (b.1 + step b.2, true) := by
    rcases mem_bondsMeeting.mp hb with h | h
    · rw [Finset.mem_singleton] at h
      intro heq
      have h1 : α = false := (congrArg Prod.snd h).symm
      have h2 : α = true := congrArg Prod.snd heq
      exact Bool.noConfusion (h1.symm.trans h2)
    · rw [Finset.mem_singleton] at h
      intro heq
      exact hR (congrArg Prod.fst (h.symm.trans heq.symm))
  have hbond := spinAt_commute_bondAt Δ a hw1 hw2
  have hcomm := spinAt_commute a a hwR
  rw [mul_sub, sub_mul]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [← mul_assoc, hbond, mul_assoc, hcomm, ← mul_assoc]
  · rw [← mul_assoc, hcomm, mul_assoc, hbond, ← mul_assoc]

private lemma staggeredAt_commute_commutatorH (Δ : ℝ) (a : Comp) (α : Bool) {R : Cell}
    (hR : R ≠ (0, 0)) :
    staggeredAt a ((0, 0), α) * commutatorH Δ (staggeredAt a (R, α)) =
      commutatorH Δ (staggeredAt a (R, α)) * staggeredAt a ((0, 0), α) := by
  simp only [staggeredAt, commutatorH_smul, smul_mul_assoc, mul_smul_comm,
    spinAt_commute_commutatorH Δ a.axis α hR]

private lemma finsum_eq_at_zero {M : Type*} [AddCommMonoid M] (f : Cell → M)
    (hf : ∀ R : Cell, R ≠ (0, 0) → f R = 0) :
    ∑ᶠ R : Cell, f R = f (0, 0) := by
  classical
  have hsub : Function.support f ⊆ {(0, 0)} := fun R hR => by
    by_contra hne
    exact hR (hf R (by simpa using hne))
  have hfin : (Function.support f).Finite := (Set.finite_singleton ((0, 0) : Cell)).subset hsub
  have hfin' : Function.HasFiniteSupport f := hfin
  have hsub' : hfin.toFinset ⊆ {(0, 0)} := fun R hR => by
    simpa using hsub (hfin.mem_toFinset.mp hR)
  have hsum : ∑ R ∈ hfin.toFinset, f R = f (0, 0) := by
    rw [Finset.sum_subset hsub' fun R _ hR => by
      by_contra hne
      exact hR (hfin.mem_toFinset.mpr hne)]
    simp
  rw [finsum_def]
  refine Eq.trans ?_ hsum
  exact dif_pos hfin'

private lemma momentMatrix_one_diag_re_nonneg {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) (α : Bool) :
    0 ≤ (momentMatrix ω Δ .Z 1 (0, 0) α α).re := by
  simp only [momentMatrix, Function.iterate_one]
  rw [finsum_eq_at_zero _ (fun R hR => by
    rw [staggeredAt_commute_commutatorH Δ .Z α hR, sub_self]
    change star (phase (0, 0) R) * (ω.toLinearMap 0 / 2) = 0
    rw [ω.toLinearMap.map_zero, zero_div, mul_zero])]
  set A : LocalAlgebra := staggeredAt .Z ((0, 0), α)
  have hstat := hω.stationary (A * A)
  rw [commutatorH_mul] at hstat
  have hadd : ω (commutatorH Δ A * A) + ω (A * commutatorH Δ A) = 0 := by
    rw [← map_add ω.toLinearMap, hstat]
  have hsub : ω (A * commutatorH Δ A - commutatorH Δ A * A) = 2 * ω (A * commutatorH Δ A) := by
    rw [map_sub ω.toLinearMap]
    linear_combination -hadd
  rw [phase_cell_zero, star_one, one_mul, hsub, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  have hAstar : star A = A := star_staggeredAt .Z ((0, 0), α)
  have hnn : 0 ≤ (ω (star A * commutatorH Δ A)).re := (RCLike.nonneg_iff.mp (hω.nonneg A)).1
  rwa [hAstar] at hnn

end CorrelationSign

/-- The correlation `c_X` of a symmetric state is not positive. -/
theorem IsSymmetricState.correlation_nonpos {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) {cX : ℝ}
    (hc : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = cX ∧
      ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = cX) : cX ≤ 0 := by
  obtain ⟨cX', cZ', -, -, hcorr, -⟩ := hω.exists_correlations
  have hcX : cX' = cX := by
    have h1 := (hcorr (0, 0) 0).1
    have h2 := (hc (0, 0) 0).1
    exact Complex.ofReal_injective (h1.symm.trans h2)
  subst hcX
  have ht := bandValue_momentMatrix_one_Z (Δ := Δ) hcorr true (0, 0)
  have hf := bandValue_momentMatrix_one_Z (Δ := Δ) hcorr false (0, 0)
  have hy : bandY false (0, 0) = -bandY true (0, 0) := by
    simp [bandY, bandSign] <;> ring
  have hsum : bandValue true (0, 0) (momentMatrix ω Δ .Z 1 (0, 0)) +
      bandValue false (0, 0) (momentMatrix ω Δ .Z 1 (0, 0)) = -6 * cX' := by
    rw [ht, hf, hy]
    ring
  have htr := bandValue_true_add_bandValue_false (0, 0) (momentMatrix ω Δ .Z 1 (0, 0))
  have h0f := momentMatrix_one_diag_re_nonneg hω false
  have h0t := momentMatrix_one_diag_re_nonneg hω true
  rw [Complex.add_re] at htr
  linarith

section CapIntegrability

private lemma norm_blochF_le_three (k : ℝ × ℝ) : ‖blochF k‖ ≤ 3 := by
  calc ‖blochF k‖ = ‖(1 : ℂ) + phase k (1, 0) + phase k (0, 1)‖ := rfl
    _ ≤ ‖(1 : ℂ) + phase k (1, 0)‖ + ‖phase k (0, 1)‖ := norm_add_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖phase k (1, 0)‖) + ‖phase k (0, 1)‖ := by
        gcongr
        exact norm_add_le _ _
    _ = 3 := by rw [norm_one, phase_norm, phase_norm]; norm_num

private lemma abs_bandY_le_one (s : Bool) (k : ℝ × ℝ) : |bandY s k| ≤ 1 := by
  have hsign : |bandSign s| = 1 := by cases s <;> norm_num [bandSign]
  rw [bandY, abs_div, abs_mul, hsign, one_mul, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  linarith [norm_blochF_le_three k]

private lemma abs_harmonic_le_two (k : ℝ × ℝ) : |harmonic k| ≤ 2 := by
  have h1 := Real.abs_cos_le_one (2 * k.1)
  have h2 := Real.abs_cos_le_one (2 * k.2)
  have h3 := Real.abs_cos_le_one (2 * (k.1 - k.2))
  have h4 := Real.abs_cos_le_one (k.1 + k.2)
  have h5 := Real.abs_cos_le_one (2 * k.1 - k.2)
  have h6 := Real.abs_cos_le_one (k.1 - 2 * k.2)
  rw [abs_le] at h1 h2 h3 h4 h5 h6 ⊢
  simp only [harmonic]
  constructor <;> linarith

private lemma abs_bandWeight_le (P : CapData) (s : Bool) (k : ℝ × ℝ) :
    |P.bandWeight s k| ≤ (∑ j : Fin 5, |(P.weights j : ℝ)|) + |(P.angle : ℝ)| * 2 := by
  rw [CapData.bandWeight]
  calc |∑ j : Fin 5, (P.weights j : ℝ) * bandY s k ^ (j : ℕ) + (P.angle : ℝ) * harmonic k|
      ≤ |∑ j : Fin 5, (P.weights j : ℝ) * bandY s k ^ (j : ℕ)| + |(P.angle : ℝ) * harmonic k| :=
        abs_add_le _ _
    _ ≤ (∑ j : Fin 5, |(P.weights j : ℝ) * bandY s k ^ (j : ℕ)|) +
          |(P.angle : ℝ)| * |harmonic k| := by
        rw [abs_mul]
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ j : Fin 5, |(P.weights j : ℝ)|) + |(P.angle : ℝ)| * 2 := by
        refine add_le_add (Finset.sum_le_sum fun j _ => ?_)
          (mul_le_mul_of_nonneg_left (abs_harmonic_le_two k) (abs_nonneg _))
        rw [abs_mul, abs_pow]
        have hpow : |bandY s k| ^ (j : ℕ) ≤ 1 :=
          pow_le_one₀ (abs_nonneg _) (abs_bandY_le_one s k)
        nlinarith [abs_nonneg (P.weights j : ℝ)]

private lemma tangent_bounds (P : CapData) (hP : ∀ y : ℝ, |y| ≤ 1 → 0 < P.tangent y) :
    ∃ pmin pmax : ℝ, 0 < pmin ∧ pmin ≤ pmax ∧
      ∀ y : ℝ, |y| ≤ 1 → pmin ≤ P.tangent y ∧ P.tangent y ≤ pmax := by
  refine ⟨min (P.tangent (-1)) (P.tangent 1), max (P.tangent (-1)) (P.tangent 1),
    lt_min (hP (-1) (by norm_num)) (hP 1 (by norm_num)),
    (min_le_left _ _).trans (le_max_left _ _), fun y hy => ?_⟩
  rw [abs_le] at hy
  have hmin_l := min_le_left (P.tangent (-1)) (P.tangent 1)
  have hmin_r := min_le_right (P.tangent (-1)) (P.tangent 1)
  have hmax_l := le_max_left (P.tangent (-1)) (P.tangent 1)
  have hmax_r := le_max_right (P.tangent (-1)) (P.tangent 1)
  simp only [CapData.tangent] at hmin_l hmin_r hmax_l hmax_r ⊢
  rcases le_total 0 ((P.amp : ℝ) * (P.ratio : ℝ)) with h | h <;>
    constructor <;> nlinarith

private lemma cap_norm_blochF_sq (k : ℝ × ℝ) :
    ‖blochF k‖ ^ 2 = 3 + 2 * Real.cos k.1 + 2 * Real.cos k.2 + 2 * Real.cos (k.1 - k.2) := by
  have hp1 : phase k (1, 0) = (Real.cos k.1 : ℂ) - (Real.sin k.1 : ℂ) * Complex.I := by
    have h : phase k (1, 0) = Complex.exp (((-k.1 : ℝ) : ℂ) * Complex.I) := by
      simp only [phase]
      congr 1
      push_cast
      ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hp2 : phase k (0, 1) = (Real.cos k.2 : ℂ) - (Real.sin k.2 : ℂ) * Complex.I := by
    have h : phase k (0, 1) = Complex.exp (((-k.2 : ℝ) : ℂ) * Complex.I) := by
      simp only [phase]
      congr 1
      push_cast
      ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hre : (blochF k).re = 1 + Real.cos k.1 + Real.cos k.2 := by
    simp only [blochF, hp1, hp2, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (blochF k).im = -Real.sin k.1 - Real.sin k.2 := by
    simp only [blochF, hp1, hp2, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  nlinarith [Real.cos_sq_add_sin_sq k.1, Real.cos_sq_add_sin_sq k.2, Real.cos_sub k.1 k.2]

private lemma one_sub_cos_ge {x : ℝ} (hx : x ∈ Set.Ioc (-Real.pi) Real.pi) :
    2 * x ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos x := by
  have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have hadd : Real.cos x = Real.cos (x / 2 + x / 2) := by ring_nf
    rw [hadd, Real.cos_add]
    nlinarith [Real.cos_sq_add_sin_sq (x / 2)]
  have habs : |x / 2| ≤ Real.pi / 2 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hj := Real.mul_le_sin (abs_nonneg (x / 2)) habs
  have hsin_sq : Real.sin |x / 2| ^ 2 = Real.sin (x / 2) ^ 2 := by
    rcases le_total 0 (x / 2) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sin_neg, neg_sq]
  have hnonneg : 0 ≤ 2 / Real.pi * |x / 2| :=
    mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (abs_nonneg _)
  have hsq : (2 / Real.pi * |x / 2|) ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
    rw [← hsin_sq]
    nlinarith
  have hlhs : (2 / Real.pi * |x / 2|) ^ 2 = x ^ 2 / Real.pi ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [hcos, mul_div_assoc]
  linarith [hlhs ▸ hsq]

private lemma one_sub_bandY_sq_ge (s : Bool) {k : ℝ × ℝ} (hk : k ∈ brillouin) :
    4 / (9 * Real.pi ^ 2) * (k.1 ^ 2 + k.2 ^ 2) ≤ 1 - bandY s k ^ 2 := by
  have hsign : bandSign s ^ 2 = 1 := by cases s <;> norm_num [bandSign]
  have hy2 : 1 - bandY s k ^ 2 =
      2 / 9 * ((1 - Real.cos k.1) + (1 - Real.cos k.2) + (1 - Real.cos (k.1 - k.2))) := by
    rw [bandY, div_pow, mul_pow, hsign, one_mul, cap_norm_blochF_sq]
    ring
  have h1 := one_sub_cos_ge hk.1
  have h2 := one_sub_cos_ge hk.2
  have h3 : 0 ≤ 1 - Real.cos (k.1 - k.2) := by linarith [Real.cos_le_one (k.1 - k.2)]
  rw [hy2]
  have : 4 / (9 * Real.pi ^ 2) * (k.1 ^ 2 + k.2 ^ 2) =
      2 / 9 * (2 * k.1 ^ 2 / Real.pi ^ 2 + 2 * k.2 ^ 2 / Real.pi ^ 2) := by ring
  linarith

private lemma bzMeasure_eq_zero_of_volume {s : Set (ℝ × ℝ)} (hs : volume s = 0) :
    bzMeasure s = 0 := by
  have h1 : (volume.restrict brillouin) s = 0 :=
    le_antisymm ((Measure.restrict_apply_le brillouin s).trans hs.le) bot_le
  rw [bzMeasure, Measure.smul_apply, h1, smul_zero]

private lemma ae_fst_ne_zero : ∀ᵐ k : ℝ × ℝ ∂bzMeasure, k.1 ≠ 0 := by
  rw [ae_iff]
  have heq : {k : ℝ × ℝ | ¬ k.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext k; simp
  rw [heq]
  apply bzMeasure_eq_zero_of_volume
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma ae_snd_ne_zero : ∀ᵐ k : ℝ × ℝ ∂bzMeasure, k.2 ≠ 0 := by
  rw [ae_iff]
  have heq : {k : ℝ × ℝ | ¬ k.2 ≠ 0} = (Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by
    ext k; simp
  rw [heq]
  apply bzMeasure_eq_zero_of_volume
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma ae_bandY_mem_Ioo (s : Bool) :
    ∀ᵐ k ∂bzMeasure, -1 < bandY s k ∧ bandY s k < 1 := by
  filter_upwards [ae_mem_brillouin, ae_fst_ne_zero] with k hk hk1
  have hge := one_sub_bandY_sq_ge s hk
  have hpos : 0 < 4 / (9 * Real.pi ^ 2) * (k.1 ^ 2 + k.2 ^ 2) := by
    refine mul_pos (div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos Real.pi_pos 2))) ?_
    have h1 : 0 < k.1 ^ 2 := sq_pos_of_ne_zero hk1
    have h2 : 0 ≤ k.2 ^ 2 := sq_nonneg k.2
    linarith
  have hlt : bandY s k ^ 2 < 1 := by linarith
  constructor <;> nlinarith

private lemma integrableOn_inv_sqrt_abs :
    IntegrableOn (fun x : ℝ => (Real.sqrt |x|)⁻¹) (Set.Ioc (-Real.pi) Real.pi) volume := by
  set f : ℝ → ℝ := fun x => (Real.sqrt |x|)⁻¹
  have hrpow : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 Real.pi :=
    intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
  have hpos_rpow : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hrpow
  have hpos : IntegrableOn f (Set.Ioc 0 Real.pi) volume := by
    refine hpos_rpow.congr_fun (fun x hx => ?_) measurableSet_Ioc
    dsimp only [f]
    rw [abs_of_pos hx.1, Real.sqrt_eq_rpow, Real.rpow_neg hx.1.le]
  have hpos_ind : Integrable ((Set.Ioc 0 Real.pi).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hpos
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hneg_ind : Integrable (((Set.Ioc 0 Real.pi).indicator f) ∘ fun x : ℝ => -x) volume :=
    (hmp.integrable_comp_emb (Homeomorph.neg ℝ).measurableEmbedding).mpr hpos_ind
  have hcomp : (((Set.Ioc 0 Real.pi).indicator f) ∘ fun x : ℝ => -x) =
      (Set.Ico (-Real.pi) 0).indicator f := by
    funext x
    change (Set.Ioc 0 Real.pi).indicator f (-x) = (Set.Ico (-Real.pi) 0).indicator f x
    by_cases hx : x ∈ Set.Ico (-Real.pi) 0
    · have hnx : -x ∈ Set.Ioc 0 Real.pi := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp [Set.indicator, hx, hnx, f]
    · have hnx : -x ∉ Set.Ioc 0 Real.pi := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [Set.indicator, hx, hnx]
  rw [hcomp] at hneg_ind
  have hneg_Ico : IntegrableOn f (Set.Ico (-Real.pi) 0) volume :=
    (integrable_indicator_iff measurableSet_Ico).mp hneg_ind
  have hzero : IntegrableOn f {0} volume := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr Real.volume_singleton]
    exact integrable_zero_measure
  have hsub : Set.Ioc (-Real.pi) Real.pi ⊆ (Set.Ico (-Real.pi) 0 ∪ {0}) ∪ Set.Ioc 0 Real.pi := by
    intro x hx
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact Or.inl (Or.inl ⟨hx.1.le, h⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨h, hx.2⟩
  exact ((hneg_Ico.union hzero).union hpos).mono_set hsub

private lemma cap_continuous_blochF : Continuous blochF :=
  (continuous_const.add (continuous_phase (1, 0))).add (continuous_phase (0, 1))

private lemma continuous_bandY (s : Bool) : Continuous (bandY s) :=
  (continuous_const.mul cap_continuous_blochF.norm).div_const 3

private lemma continuous_harmonic : Continuous harmonic := by
  have c1 : Continuous fun k : ℝ × ℝ => Real.cos (2 * k.1) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_fst)
  have c2 : Continuous fun k : ℝ × ℝ => Real.cos (2 * k.2) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_snd)
  have c3 : Continuous fun k : ℝ × ℝ => Real.cos (2 * (k.1 - k.2)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_fst.sub continuous_snd))
  have c4 : Continuous fun k : ℝ × ℝ => Real.cos (k.1 + k.2) :=
    Real.continuous_cos.comp (continuous_fst.add continuous_snd)
  have c5 : Continuous fun k : ℝ × ℝ => Real.cos (2 * k.1 - k.2) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_fst).sub continuous_snd)
  have c6 : Continuous fun k : ℝ × ℝ => Real.cos (k.1 - 2 * k.2) :=
    Real.continuous_cos.comp (continuous_fst.sub (continuous_const.mul continuous_snd))
  exact (((c1.add c2).add c3).div_const 3).sub (((c4.add c5).add c6).div_const 3)

private lemma continuous_bandWeight (P : CapData) (s : Bool) : Continuous (P.bandWeight s) := by
  change Continuous fun k =>
    ∑ j : Fin 5, (P.weights j : ℝ) * bandY s k ^ (j : ℕ) + (P.angle : ℝ) * harmonic k
  refine Continuous.add ?_ (continuous_const.mul continuous_harmonic)
  refine continuous_finset_sum Finset.univ fun j _ => ?_
  exact continuous_const.mul ((continuous_bandY s).pow (j : ℕ))

private lemma continuous_tangent (P : CapData) : Continuous P.tangent :=
  continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))

private lemma integrable_inv_sqrt_one_sub_bandY (s : Bool) :
    Integrable (fun k => (Real.sqrt (1 - bandY s k))⁻¹) bzMeasure := by
  have hprod : Integrable (fun k : ℝ × ℝ => (Real.sqrt |k.1|)⁻¹ * (Real.sqrt |k.2|)⁻¹)
      (volume.restrict brillouin) := by
    have h := integrableOn_inv_sqrt_abs.mul_prod integrableOn_inv_sqrt_abs
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have hdom : Integrable (fun k : ℝ × ℝ =>
      (3 * Real.pi / 2) * ((Real.sqrt |k.1|)⁻¹ * (Real.sqrt |k.2|)⁻¹)) bzMeasure :=
    (hprod.smul_measure ENNReal.ofReal_ne_top).const_mul (3 * Real.pi / 2)
  have hmeas : AEStronglyMeasurable (fun k : ℝ × ℝ => (Real.sqrt (1 - bandY s k))⁻¹) bzMeasure :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_bandY s))).measurable.inv.aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_mem_brillouin, ae_fst_ne_zero, ae_snd_ne_zero] with k hk hk1 hk2
  have hge := one_sub_bandY_sq_ge s hk
  have hamgm : 2 * (|k.1| * |k.2|) ≤ k.1 ^ 2 + k.2 ^ 2 := by
    nlinarith [sq_abs k.1, sq_abs k.2, sq_nonneg (|k.1| - |k.2|)]
  have hy := abs_le.mp (abs_bandY_le_one s k)
  have h1my2 : 1 - bandY s k ^ 2 ≤ 2 * (1 - bandY s k) := by nlinarith
  have hcoeff : 0 ≤ 4 / (9 * Real.pi ^ 2) :=
    div_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg Real.pi))
  have h1my : ((2 / (3 * Real.pi)) * (Real.sqrt |k.1| * Real.sqrt |k.2|)) ^ 2 ≤
      1 - bandY s k := by
    have hsq : ((2 / (3 * Real.pi)) * (Real.sqrt |k.1| * Real.sqrt |k.2|)) ^ 2 =
        4 / (9 * Real.pi ^ 2) * (|k.1| * |k.2|) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
      ring
    rw [hsq]
    nlinarith
  have hsqrt : (2 / (3 * Real.pi)) * (Real.sqrt |k.1| * Real.sqrt |k.2|) ≤
      Real.sqrt (1 - bandY s k) := Real.le_sqrt_of_sq_le h1my
  have hpos : 0 < (2 / (3 * Real.pi)) * (Real.sqrt |k.1| * Real.sqrt |k.2|) :=
    mul_pos (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos))
      (mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr hk1)) (Real.sqrt_pos.mpr (abs_pos.mpr hk2)))
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc (Real.sqrt (1 - bandY s k))⁻¹
      ≤ ((2 / (3 * Real.pi)) * (Real.sqrt |k.1| * Real.sqrt |k.2|))⁻¹ := inv_anti₀ hpos hsqrt
    _ = (3 * Real.pi / 2) * ((Real.sqrt |k.1|)⁻¹ * (Real.sqrt |k.2|)⁻¹) := by
        rw [mul_inv, mul_inv, inv_div]

private lemma integrable_bandWeight_mul (P : CapData) (s : Bool) (F : ℝ → ℝ)
    (hFm : Measurable F) {C : ℝ}
    (hF : ∀ y, |y| ≤ 1 → |F y| ≤ C * (Real.sqrt (1 - y))⁻¹) :
    Integrable (fun k => max 0 (P.bandWeight s k) * F (bandY s k)) bzMeasure := by
  set M : ℝ := (∑ j : Fin 5, |(P.weights j : ℝ)|) + |(P.angle : ℝ)| * 2
  have hM0 : 0 ≤ M :=
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (by norm_num))
  have hmeas : AEStronglyMeasurable (fun k => max 0 (P.bandWeight s k) * F (bandY s k))
      bzMeasure :=
    ((continuous_const.max (continuous_bandWeight P s)).measurable.mul
      (hFm.comp (continuous_bandY s).measurable)).aestronglyMeasurable
  refine ((integrable_inv_sqrt_one_sub_bandY s).const_mul (M * C)).mono' hmeas ?_
  refine Filter.Eventually.of_forall fun k => ?_
  have hw0 : 0 ≤ max 0 (P.bandWeight s k) := le_max_left _ _
  have hwM : max 0 (P.bandWeight s k) ≤ M :=
    max_le hM0 ((le_abs_self _).trans (abs_bandWeight_le P s k))
  have hFk := hF (bandY s k) (abs_bandY_le_one s k)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
  calc max 0 (P.bandWeight s k) * |F (bandY s k)|
      ≤ M * (C * (Real.sqrt (1 - bandY s k))⁻¹) :=
        mul_le_mul hwM hFk (abs_nonneg _) hM0
    _ = M * C * (Real.sqrt (1 - bandY s k))⁻¹ := by ring

end CapIntegrability

/-- The linearized cap for the easy axis. -/
theorem IsSymmetricState.order_ge_axisCap {Δ : ℝ} (hΔ : 0 < Δ) {ω : State}
    (hω : IsSymmetricState Δ .Z ω) (P : CapData) (hP : ∀ y : ℝ, |y| ≤ 1 → 0 < P.tangent y)
    (hsum : ∑ j, P.weights j = 1) {cX : ℝ}
    (hm : ∀ s k, bandValue s k (momentMatrix ω Δ .Z 1 k) = -3 * cX * (1 + bandY s k)) :
    ∃ m : ℝ, IsOrderParameter ω .Z m ∧
      P.staticValue ω .Z - Real.sqrt (2 / Δ) *
        (P.bandIntegral (fun y => Real.sqrt (P.tangent y) * Real.sqrt (1 + y)
            / (4 * Real.sqrt (1 - y)))
          + P.bandIntegral (fun y => Real.sqrt (1 + y)
            / (4 * Real.sqrt (P.tangent y) * Real.sqrt (1 - y))) * (-cX)) ≤ m := by
  have hcz : Comp.Z.coupling Δ = Δ := by simp [Comp.coupling]
  have hg : 0 < Comp.Z.coupling Δ := by rwa [hcz]
  obtain ⟨m, S, hm_ord, hS, hcap⟩ := hω.toIsInfraredState.sumRule hg
  obtain ⟨W, hW_diag, hW_sym, hW_corr⟩ := P.exists_weight hsum
  obtain ⟨pmin, pmax, hpmin_pos, -, hpbounds⟩ := tangent_bounds P hP
  set F₁ : ℝ → ℝ := fun y => Real.sqrt (P.tangent y) * Real.sqrt (1 + y) / (4 * Real.sqrt (1 - y))
  set F₂ : ℝ → ℝ := fun y => Real.sqrt (1 + y) / (4 * Real.sqrt (P.tangent y) * Real.sqrt (1 - y))
  set c : Bool → ℝ × ℝ → ℝ := fun s k =>
    Real.sqrt (2 / Δ) * (F₁ (bandY s k) + F₂ (bandY s k) * (-cX))
  have hmeas_p : Measurable fun y => Real.sqrt (P.tangent y) :=
    (Real.continuous_sqrt.comp (continuous_tangent P)).measurable
  have hmeas_1py : Measurable fun y : ℝ => Real.sqrt (1 + y) :=
    (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).measurable
  have hmeas_1my : Measurable fun y : ℝ => Real.sqrt (1 - y) :=
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable
  have hint1 : ∀ s, Integrable (fun k => max 0 (P.bandWeight s k) * F₁ (bandY s k)) bzMeasure := by
    intro s
    refine integrable_bandWeight_mul P s F₁
      ((hmeas_p.mul hmeas_1py).div (measurable_const.mul hmeas_1my))
      (C := Real.sqrt pmax * Real.sqrt 2 / 4) fun y hy => ?_
    have hpy := (hpbounds y hy).2
    have hy1 : 1 + y ≤ 2 := by linarith [(abs_le.mp hy).2]
    have hnn : 0 ≤ F₁ y :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    rw [abs_of_nonneg hnn]
    have heq : F₁ y = (Real.sqrt (P.tangent y) * Real.sqrt (1 + y) / 4) *
        (Real.sqrt (1 - y))⁻¹ := by
      simp only [F₁, div_eq_mul_inv, mul_inv]
      ring
    rw [heq]
    gcongr
  have hint2 : ∀ s, Integrable (fun k => max 0 (P.bandWeight s k) * F₂ (bandY s k)) bzMeasure := by
    intro s
    refine integrable_bandWeight_mul P s F₂
      (hmeas_1py.div ((measurable_const.mul hmeas_p).mul hmeas_1my))
      (C := Real.sqrt 2 / (4 * Real.sqrt pmin)) fun y hy => ?_
    have hpy := (hpbounds y hy).1
    have hy1 : 1 + y ≤ 2 := by linarith [(abs_le.mp hy).2]
    have hnn : 0 ≤ F₂ y :=
      div_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    rw [abs_of_nonneg hnn]
    have heq : F₂ y = (Real.sqrt (1 + y) / (4 * Real.sqrt (P.tangent y))) *
        (Real.sqrt (1 - y))⁻¹ := by
      simp only [F₂, div_eq_mul_inv, mul_inv]
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact div_le_div₀ (Real.sqrt_nonneg 2) (Real.sqrt_le_sqrt hy1)
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpmin_pos))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpy) (by norm_num))
  have hc_bound : ∀ s, ∀ᵐ k ∂bzMeasure, bandValue s k (S k) ≤ c s k := by
    intro s
    filter_upwards [hcap s, ae_bandY_mem_Ioo s] with k hk hy
    set y := bandY s k
    set p := P.tangent y
    have hyabs : |y| ≤ 1 := abs_bandY_le_one s k
    have hp : 0 < p := hP y hyabs
    have h1my : 0 < 1 - y := by linarith [hy.2]
    have h1py : 0 < 1 + y := by linarith [hy.1]
    have h1my2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hsq_p : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
    have hsq_1my : 0 < Real.sqrt (1 - y) := Real.sqrt_pos.mpr h1my
    have hsq_1py : 0 < Real.sqrt (1 + y) := Real.sqrt_pos.mpr h1py
    have hsq_Δ : 0 < Real.sqrt (2 / Δ) := Real.sqrt_pos.mpr (div_pos (by norm_num) hΔ)
    have hsq_prod : Real.sqrt (1 - y ^ 2) = Real.sqrt (1 - y) * Real.sqrt (1 + y) := by
      rw [show 1 - y ^ 2 = (1 - y) * (1 + y) by ring, Real.sqrt_mul h1my.le]
    set γ : ℝ := Real.sqrt (2 / Δ) / (6 * Real.sqrt p * Real.sqrt (1 - y ^ 2))
    have hγ : 0 < γ :=
      div_pos hsq_Δ (mul_pos (mul_pos (by norm_num) hsq_p) (Real.sqrt_pos.mpr h1my2))
    have hle := hk.2.1 γ hγ
    refine hle.trans_eq ?_
    rw [hm s k, hcz, chiBar]
    have hsq1 : Real.sqrt (1 - y) ^ 2 = 1 - y := Real.sq_sqrt h1my.le
    have hsq2 : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt h1py.le
    have hsq3 : Real.sqrt (2 / Δ) ^ 2 = 2 / Δ := Real.sq_sqrt (div_nonneg (by norm_num) hΔ.le)
    have hp_eq : P.tangent y = p := rfl
    have hterm1 : γ * (-3 * cX * (1 + y)) / 2 =
        Real.sqrt (2 / Δ) * (F₂ y * (-cX)) := by
      have h1 : -3 * cX * (1 + y) = -3 * cX * Real.sqrt (1 + y) ^ 2 := by rw [hsq2]
      rw [h1]
      simp only [γ, F₂, hp_eq, hsq_prod]
      field_simp [hsq_p.ne', hsq_1my.ne', hsq_1py.ne'] <;> ring
    have hterm2 : (1 / (3 * Δ * (1 - y)) / 2 / γ) / 2 =
        Real.sqrt (2 / Δ) * F₁ y := by
      have h1 : 3 * Δ * (1 - y) =
          3 * (2 / Real.sqrt (2 / Δ) ^ 2) * Real.sqrt (1 - y) ^ 2 := by
        rw [hsq1, hsq3]
        field_simp [hΔ.ne'] <;> ring
      rw [h1]
      simp only [γ, F₁, hp_eq, hsq_prod]
      field_simp [hsq_Δ.ne', hsq_p.ne', hsq_1my.ne', hsq_1py.ne'] <;> ring
    calc (γ * (-3 * cX * (1 + y)) + 1 / (3 * Δ * (1 - y)) / 2 / γ) / 2
        = γ * (-3 * cX * (1 + y)) / 2 + (1 / (3 * Δ * (1 - y)) / 2 / γ) / 2 := by ring
      _ = Real.sqrt (2 / Δ) * (F₂ y * (-cX)) + Real.sqrt (2 / Δ) * F₁ y := by
          rw [hterm1, hterm2]
      _ = c s k := by simp only [c]; ring
  have hint : ∀ s, Integrable (fun k => max 0 (bandValue s k (W.symbol k)) * c s k) bzMeasure := by
    intro s
    have heq : (fun k => max 0 (bandValue s k (W.symbol k)) * c s k) =
        fun k => Real.sqrt (2 / Δ) *
          (max 0 (P.bandWeight s k) * F₁ (bandY s k) +
            (max 0 (P.bandWeight s k) * F₂ (bandY s k)) * (-cX)) := by
      funext k
      rw [hW_sym s k]
      simp only [c]
      ring
    rw [heq]
    exact ((hint1 s).add ((hint2 s).mul_const (-cX))).const_mul (Real.sqrt (2 / Δ))
  have hsumrule := hS.sumRule W hW_diag c hc_bound hint
  have hcor := hW_corr Δ .Z ω hω
  have hint_eq : 1 / 2 * ∑ s, ∫ k, max 0 (bandValue s k (W.symbol k)) * c s k ∂bzMeasure =
      Real.sqrt (2 / Δ) * (P.bandIntegral F₁ + P.bandIntegral F₂ * (-cX)) := by
    have hs_eq : ∀ s, ∫ k, max 0 (bandValue s k (W.symbol k)) * c s k ∂bzMeasure =
        Real.sqrt (2 / Δ) *
          ((∫ k, max 0 (P.bandWeight s k) * F₁ (bandY s k) ∂bzMeasure) +
            (∫ k, max 0 (P.bandWeight s k) * F₂ (bandY s k) ∂bzMeasure) * (-cX)) := by
      intro s
      have heq : (fun k => max 0 (bandValue s k (W.symbol k)) * c s k) =
          fun k => Real.sqrt (2 / Δ) *
            (max 0 (P.bandWeight s k) * F₁ (bandY s k) +
              (max 0 (P.bandWeight s k) * F₂ (bandY s k)) * (-cX)) := by
        funext k
        rw [hW_sym s k]
        simp only [c]
        ring
      rw [heq, integral_const_mul, integral_add (hint1 s) ((hint2 s).mul_const (-cX)),
        integral_mul_const]
    simp_rw [hs_eq, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      CapData.bandIntegral]
    ring
  rw [hcor, hint_eq] at hsumrule
  exact ⟨m, hm_ord, hsumrule⟩

/-- The linearized cap for the easy plane. -/
theorem IsSymmetricState.order_ge_planeCap {Δ : ℝ} (hΔ : 0 ≤ Δ) {ω : State}
    (hω : IsSymmetricState Δ .X ω) (P : CapData) (hP : ∀ y : ℝ, |y| ≤ 1 → 0 < P.tangent y)
    (hsum : ∑ j, P.weights j = 1) {cX cZ : ℝ}
    (hm : ∀ s k, bandValue s k (momentMatrix ω Δ .X 1 k)
      = -(3 / 2) * ((1 + Δ * bandY s k) * cX + (Δ + bandY s k) * cZ)) :
    ∃ m : ℝ, IsOrderParameter ω .X m ∧
      P.staticValue ω .X
        - (P.bandIntegral (fun y => Real.sqrt (P.tangent y) / (4 * Real.sqrt (1 - y)))
          + P.bandIntegral (fun y => 1 / (4 * Real.sqrt (P.tangent y) * Real.sqrt (1 - y)))
            * (-cX - Δ * cZ)
          + P.bandIntegral (fun y => y / (4 * Real.sqrt (P.tangent y) * Real.sqrt (1 - y)))
            * (-cZ - Δ * cX)) ≤ m := by
  have _ := hΔ
  have hcx : Comp.X.coupling Δ = 1 := by simp [Comp.coupling]
  have hg : 0 < Comp.X.coupling Δ := by rw [hcx]; norm_num
  obtain ⟨m, S, hm_ord, hS, hcap⟩ := hω.toIsInfraredState.sumRule hg
  obtain ⟨W, hW_diag, hW_sym, hW_corr⟩ := P.exists_weight hsum
  obtain ⟨pmin, pmax, hpmin_pos, -, hpbounds⟩ := tangent_bounds P hP
  set F₁ : ℝ → ℝ := fun y => Real.sqrt (P.tangent y) / (4 * Real.sqrt (1 - y))
  set F₂ : ℝ → ℝ := fun y => 1 / (4 * Real.sqrt (P.tangent y) * Real.sqrt (1 - y))
  set F₃ : ℝ → ℝ := fun y => y / (4 * Real.sqrt (P.tangent y) * Real.sqrt (1 - y))
  set c : Bool → ℝ × ℝ → ℝ := fun s k =>
    F₁ (bandY s k) + F₂ (bandY s k) * (-cX - Δ * cZ) + F₃ (bandY s k) * (-cZ - Δ * cX)
  have hmeas_p : Measurable fun y => Real.sqrt (P.tangent y) :=
    (Real.continuous_sqrt.comp (continuous_tangent P)).measurable
  have hmeas_1my : Measurable fun y : ℝ => Real.sqrt (1 - y) :=
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable
  have hint1 : ∀ s, Integrable (fun k => max 0 (P.bandWeight s k) * F₁ (bandY s k)) bzMeasure := by
    intro s
    refine integrable_bandWeight_mul P s F₁
      (hmeas_p.div (measurable_const.mul hmeas_1my))
      (C := Real.sqrt pmax / 4) fun y hy => ?_
    have hpy := (hpbounds y hy).2
    have hnn : 0 ≤ F₁ y :=
      div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    rw [abs_of_nonneg hnn]
    have heq : F₁ y = (Real.sqrt (P.tangent y) / 4) * (Real.sqrt (1 - y))⁻¹ := by
      simp only [F₁, div_eq_mul_inv, mul_inv]
      ring
    rw [heq]
    gcongr
  have hint2 : ∀ s, Integrable (fun k => max 0 (P.bandWeight s k) * F₂ (bandY s k)) bzMeasure := by
    intro s
    refine integrable_bandWeight_mul P s F₂
      (measurable_const.div ((measurable_const.mul hmeas_p).mul hmeas_1my))
      (C := 1 / (4 * Real.sqrt pmin)) fun y hy => ?_
    have hpy := (hpbounds y hy).1
    have hnn : 0 ≤ F₂ y :=
      div_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    rw [abs_of_nonneg hnn]
    have heq : F₂ y = (1 / (4 * Real.sqrt (P.tangent y))) * (Real.sqrt (1 - y))⁻¹ := by
      simp only [F₂, div_eq_mul_inv, mul_inv]
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact div_le_div₀ (by norm_num) le_rfl
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpmin_pos))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpy) (by norm_num))
  have hint3 : ∀ s, Integrable (fun k => max 0 (P.bandWeight s k) * F₃ (bandY s k)) bzMeasure := by
    intro s
    refine integrable_bandWeight_mul P s F₃
      (measurable_id.div ((measurable_const.mul hmeas_p).mul hmeas_1my))
      (C := 1 / (4 * Real.sqrt pmin)) fun y hy => ?_
    have hpy := (hpbounds y hy).1
    have hden_nn : 0 ≤ 4 * Real.sqrt (P.tangent y) * Real.sqrt (1 - y) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have heq : |F₃ y| = (|y| / (4 * Real.sqrt (P.tangent y))) * (Real.sqrt (1 - y))⁻¹ := by
      simp only [F₃]
      rw [abs_div, abs_of_nonneg hden_nn]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact div_le_div₀ (by norm_num) hy
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpmin_pos))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpy) (by norm_num))
  have hc_bound : ∀ s, ∀ᵐ k ∂bzMeasure, bandValue s k (S k) ≤ c s k := by
    intro s
    filter_upwards [hcap s, ae_bandY_mem_Ioo s] with k hk hy
    set y := bandY s k
    set p := P.tangent y
    have hyabs : |y| ≤ 1 := abs_bandY_le_one s k
    have hp : 0 < p := hP y hyabs
    have h1my : 0 < 1 - y := by linarith [hy.2]
    have hsq_p : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
    have hsq_1my : 0 < Real.sqrt (1 - y) := Real.sqrt_pos.mpr h1my
    set γ : ℝ := 1 / (3 * Real.sqrt p * Real.sqrt (1 - y))
    have hγ : 0 < γ := div_pos one_pos (mul_pos (mul_pos (by norm_num) hsq_p) hsq_1my)
    have hle := hk.2.1 γ hγ
    refine hle.trans_eq ?_
    rw [hm s k, hcx, chiBar]
    have hsq1 : Real.sqrt (1 - y) ^ 2 = 1 - y := Real.sq_sqrt h1my.le
    have hp_eq : P.tangent y = p := rfl
    have hterm1 : γ * (-(3 / 2) * ((1 + Δ * y) * cX + (Δ + y) * cZ)) / 2 =
        F₂ y * (-cX - Δ * cZ) + F₃ y * (-cZ - Δ * cX) := by
      simp only [γ, F₂, F₃, hp_eq]
      field_simp [hsq_p.ne', hsq_1my.ne'] <;> ring
    have hterm2 : (1 / (3 * 1 * (1 - y)) / 2 / γ) / 2 = F₁ y := by
      have h1 : 3 * 1 * (1 - y) = 3 * Real.sqrt (1 - y) ^ 2 := by rw [hsq1]; ring
      rw [h1]
      simp only [γ, F₁, hp_eq]
      field_simp [hsq_p.ne', hsq_1my.ne'] <;> ring
    calc (γ * (-(3 / 2) * ((1 + Δ * y) * cX + (Δ + y) * cZ)) +
            1 / (3 * 1 * (1 - y)) / 2 / γ) / 2
        = γ * (-(3 / 2) * ((1 + Δ * y) * cX + (Δ + y) * cZ)) / 2 +
            (1 / (3 * 1 * (1 - y)) / 2 / γ) / 2 := by ring
      _ = F₂ y * (-cX - Δ * cZ) + F₃ y * (-cZ - Δ * cX) + F₁ y := by rw [hterm1, hterm2]
      _ = c s k := by simp only [c]; ring
  have hint : ∀ s, Integrable (fun k => max 0 (bandValue s k (W.symbol k)) * c s k) bzMeasure := by
    intro s
    have heq : (fun k => max 0 (bandValue s k (W.symbol k)) * c s k) =
        fun k => max 0 (P.bandWeight s k) * F₁ (bandY s k) +
          (max 0 (P.bandWeight s k) * F₂ (bandY s k)) * (-cX - Δ * cZ) +
          (max 0 (P.bandWeight s k) * F₃ (bandY s k)) * (-cZ - Δ * cX) := by
      funext k
      rw [hW_sym s k]
      simp only [c]
      ring
    rw [heq]
    exact ((hint1 s).add ((hint2 s).mul_const (-cX - Δ * cZ))).add
      ((hint3 s).mul_const (-cZ - Δ * cX))
  have hsumrule := hS.sumRule W hW_diag c hc_bound hint
  have hcor := hW_corr Δ .X ω hω
  have hint_eq : 1 / 2 * ∑ s, ∫ k, max 0 (bandValue s k (W.symbol k)) * c s k ∂bzMeasure =
      P.bandIntegral F₁ + P.bandIntegral F₂ * (-cX - Δ * cZ) +
        P.bandIntegral F₃ * (-cZ - Δ * cX) := by
    have hs_eq : ∀ s, ∫ k, max 0 (bandValue s k (W.symbol k)) * c s k ∂bzMeasure =
        (∫ k, max 0 (P.bandWeight s k) * F₁ (bandY s k) ∂bzMeasure) +
          (∫ k, max 0 (P.bandWeight s k) * F₂ (bandY s k) ∂bzMeasure) * (-cX - Δ * cZ) +
          (∫ k, max 0 (P.bandWeight s k) * F₃ (bandY s k) ∂bzMeasure) * (-cZ - Δ * cX) := by
      intro s
      have heq : (fun k => max 0 (bandValue s k (W.symbol k)) * c s k) =
          fun k => (max 0 (P.bandWeight s k) * F₁ (bandY s k) +
            max 0 (P.bandWeight s k) * F₂ (bandY s k) * (-cX - Δ * cZ)) +
            max 0 (P.bandWeight s k) * F₃ (bandY s k) * (-cZ - Δ * cX) := by
        funext k
        rw [hW_sym s k]
        simp only [c]
        ring
      have hint12 : Integrable
          (fun k => max 0 (P.bandWeight s k) * F₁ (bandY s k) +
            max 0 (P.bandWeight s k) * F₂ (bandY s k) * (-cX - Δ * cZ)) bzMeasure :=
        (hint1 s).add ((hint2 s).mul_const (-cX - Δ * cZ))
      calc ∫ k, max 0 (bandValue s k (W.symbol k)) * c s k ∂bzMeasure
          = ∫ k, (max 0 (P.bandWeight s k) * F₁ (bandY s k) +
              max 0 (P.bandWeight s k) * F₂ (bandY s k) * (-cX - Δ * cZ)) +
              max 0 (P.bandWeight s k) * F₃ (bandY s k) * (-cZ - Δ * cX) ∂bzMeasure := by
              rw [heq]
        _ = (∫ k, max 0 (P.bandWeight s k) * F₁ (bandY s k) +
              max 0 (P.bandWeight s k) * F₂ (bandY s k) * (-cX - Δ * cZ) ∂bzMeasure) +
            (∫ k, max 0 (P.bandWeight s k) * F₃ (bandY s k) * (-cZ - Δ * cX) ∂bzMeasure) :=
              integral_add hint12 ((hint3 s).mul_const (-cZ - Δ * cX))
        _ = (∫ k, max 0 (P.bandWeight s k) * F₁ (bandY s k) ∂bzMeasure) +
            (∫ k, max 0 (P.bandWeight s k) * F₂ (bandY s k) * (-cX - Δ * cZ) ∂bzMeasure) +
            (∫ k, max 0 (P.bandWeight s k) * F₃ (bandY s k) * (-cZ - Δ * cX) ∂bzMeasure) :=
              congrArg₂ (· + ·) (integral_add (hint1 s) ((hint2 s).mul_const (-cX - Δ * cZ))) rfl
        _ = (∫ k, max 0 (P.bandWeight s k) * F₁ (bandY s k) ∂bzMeasure) +
            (∫ k, max 0 (P.bandWeight s k) * F₂ (bandY s k) ∂bzMeasure) * (-cX - Δ * cZ) +
            (∫ k, max 0 (P.bandWeight s k) * F₃ (bandY s k) ∂bzMeasure) * (-cZ - Δ * cX) := by
              rw [integral_mul_const, integral_mul_const]
    simp_rw [hs_eq, Finset.sum_add_distrib, ← Finset.sum_mul, CapData.bandIntegral]
    ring
  rw [hcor, hint_eq] at hsumrule
  exact ⟨m, hm_ord, hsumrule⟩

end HoneycombXXZ
