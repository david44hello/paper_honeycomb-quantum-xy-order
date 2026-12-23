-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.MomentMeasure
public import HoneycombXXZ.PolynomialDensity
public import HoneycombXXZ.StieltjesUnique

/-!
# Essential self-adjointness by moments, and the resolvent
-/

@[expose] public section

open scoped InnerProductSpace
open MeasureTheory

noncomputable section

namespace HoneycombXXZ

variable {H 𝓥 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup 𝓥] [Module ℂ 𝓥]

/-- The closure of the operator `ι A ↦ ι (L A)`: the operator whose graph is the closure of the
set of all pairs `(ι A, ι (L A))`. -/
def closedOperator (ι : 𝓥 →ₗ[ℂ] H) (L : 𝓥 →ₗ[ℂ] 𝓥) : H →ₗ.[ℂ] H :=
  (Submodule.span ℂ (Set.range fun A : 𝓥 => (ι A, ι (L A)))).topologicalClosure.toLinearPMap

/-- `μ` is the spectral measure of `T` at `ψ`, see `HoneycombXXZ.IsSpectralMeasure`. -/
def IsResolventMeasure (T : H →ₗ.[ℂ] H) (ψ : H) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ z : ℂ, z.im ≠ 0 → ∃ φ : T.domain,
    T φ - z • (φ : H) = ψ ∧ ⟪ψ, (φ : H)⟫_ℂ = ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ

variable {ι : 𝓥 →ₗ[ℂ] H} {L : 𝓥 →ₗ[ℂ] 𝓥}

private theorem inner_self_real_sq_closedOperator (x : H) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow] <;> rfl

private theorem inner_pairing_topologicalClosure_closedOperator {u v : H}
    (h : ∀ A : 𝓥, ⟪u, ι A⟫_ℂ = ⟪v, ι (L A)⟫_ℂ) {p : H × H}
    (hp : p ∈
      (Submodule.span ℂ (Set.range fun A : 𝓥 => (ι A, ι (L A)))).topologicalClosure) :
    ⟪u, p.1⟫_ℂ = ⟪v, p.2⟫_ℂ := by
  have hspan :
      ∀ q ∈ Submodule.span ℂ (Set.range fun A : 𝓥 => (ι A, ι (L A))),
        ⟪u, q.1⟫_ℂ = ⟪v, q.2⟫_ℂ := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
        obtain ⟨A, rfl⟩ := hq
        exact h A
    | zero =>
        simp
    | add q r hq hr ihq ihr =>
        change ⟪u, q.1 + r.1⟫_ℂ = ⟪v, q.2 + r.2⟫_ℂ
        rw [inner_add_right, inner_add_right, ihq, ihr]
    | smul c q hq ih =>
        change ⟪u, c • q.1⟫_ℂ = ⟪v, c • q.2⟫_ℂ
        simp only [inner_smul_right, ih]
  have hclosed :
      IsClosed {q : H × H | ⟪u, q.1⟫_ℂ = ⟪v, q.2⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_fst)
      (continuous_const.inner continuous_snd)
  have hsub :
      closure
          ((Submodule.span ℂ (Set.range fun A : 𝓥 => (ι A, ι (L A)))) :
            Set (H × H)) ⊆
        {q : H × H | ⟪u, q.1⟫_ℂ = ⟪v, q.2⟫_ℂ} :=
    closure_minimal (fun q hq => hspan q hq) hclosed
  apply hsub
  rw [← Submodule.topologicalClosure_coe]
  exact hp

/-- The closure of the graph is again a graph, because `L` is symmetric and `ι` has dense range. -/
theorem closedOperator_graph (hdense : DenseRange ι)
    (hsymm : ∀ A B, ⟪ι (L A), ι B⟫_ℂ = ⟪ι A, ι (L B)⟫_ℂ) :
    (closedOperator ι L).graph =
      (Submodule.span ℂ (Set.range fun A : 𝓥 => (ι A, ι (L A)))).topologicalClosure := by
  unfold closedOperator
  apply Submodule.toLinearPMap_graph_eq
  intro p hp hp0
  have hd : Dense (Set.range ι) := hdense
  apply hd.eq_zero_of_inner_right ℂ
  rintro _ ⟨B, rfl⟩
  have h :=
    inner_pairing_topologicalClosure_closedOperator
      (ι := ι) (L := L) (u := ι (L B)) (v := ι B)
      (fun A => hsymm B A) hp
  rw [hp0, inner_zero_right] at h
  exact h.symm

/-- The closure is symmetric. -/
theorem closedOperator_symmetric (hdense : DenseRange ι)
    (hsymm : ∀ A B, ⟪ι (L A), ι B⟫_ℂ = ⟪ι A, ι (L B)⟫_ℂ) (x y : (closedOperator ι L).domain) :
    ⟪closedOperator ι L x, (y : H)⟫_ℂ = ⟪(x : H), closedOperator ι L y⟫_ℂ := by
  have hx : ((x : H), closedOperator ι L x) ∈
      (Submodule.span ℂ (Set.range fun A : 𝓥 => (ι A, ι (L A)))).topologicalClosure := by
    rw [← closedOperator_graph hdense hsymm]
    exact (closedOperator ι L).mem_graph x
  have hy : ((y : H), closedOperator ι L y) ∈
      (Submodule.span ℂ (Set.range fun A : 𝓥 => (ι A, ι (L A)))).topologicalClosure := by
    rw [← closedOperator_graph hdense hsymm]
    exact (closedOperator ι L).mem_graph y
  refine inner_pairing_topologicalClosure_closedOperator
    (ι := ι) (L := L) (u := closedOperator ι L x) (v := (x : H))
    (p := ((y : H), closedOperator ι L y)) ?_ hy
  intro A
  have h :=
    inner_pairing_topologicalClosure_closedOperator
      (ι := ι) (L := L) (u := ι (L A)) (v := ι A)
      (fun B => hsymm A B) hx
  simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) h).symm

private theorem inner_pow_transfer_closedOperator
    (hsymm : ∀ A B, ⟪ι (L A), ι B⟫_ℂ = ⟪ι A, ι (L B)⟫_ℂ)
    (A B : 𝓥) (n : ℕ) :
    ⟪ι ((L ^ n) A), ι B⟫_ℂ = ⟪ι A, ι ((L ^ n) B)⟫_ℂ := by
  induction n generalizing B with
  | zero =>
      simp
  | succ n ih =>
      calc
        ⟪ι ((L ^ (n + 1)) A), ι B⟫_ℂ =
            ⟪ι (L ((L ^ n) A)), ι B⟫_ℂ := by
              rw [pow_succ', Module.End.mul_apply]
        _ = ⟪ι ((L ^ n) A), ι (L B)⟫_ℂ := hsymm _ _
        _ = ⟪ι A, ι ((L ^ n) (L B))⟫_ℂ := ih (L B)
        _ = ⟪ι A, ι ((L ^ (n + 1)) B)⟫_ℂ := by
              rw [pow_succ, Module.End.mul_apply]

private theorem aeval_monomial_apply_closedOperator (A : 𝓥) (n : ℕ) (c : ℂ) :
    (Polynomial.aeval L (Polynomial.monomial n c)) A = c • ((L ^ n) A) := by
  change ((Polynomial.monomial n c).eval₂
    (algebraMap ℂ (Module.End ℂ 𝓥)) L) A = _
  rw [Polynomial.eval₂_monomial, Module.End.mul_apply]
  rfl

private theorem polynomial_pairing_closedOperator
    (hsymm : ∀ A B, ⟪ι (L A), ι B⟫_ℂ = ⟪ι A, ι (L B)⟫_ℂ)
    (A : 𝓥) {μ : Measure ℝ}
    (hmom : ∀ n : ℕ, Integrable (fun E : ℝ => E ^ n) μ ∧
      ((∫ E, E ^ n ∂μ : ℝ) : ℂ) = ⟪ι A, ι ((L ^ n) A)⟫_ℂ)
    (p q : Polynomial ℂ) :
    Integrable
        (fun E : ℝ => (starRingEnd ℂ) (p.eval (E : ℂ)) * q.eval (E : ℂ)) μ ∧
      (∫ E : ℝ, (starRingEnd ℂ) (p.eval (E : ℂ)) * q.eval (E : ℂ) ∂μ) =
        ⟪ι ((Polynomial.aeval L p) A), ι ((Polynomial.aeval L q) A)⟫_ℂ := by
  have hpow (n : ℕ) :
      Integrable (fun E : ℝ => (E : ℂ) ^ n) μ ∧
        (∫ E : ℝ, (E : ℂ) ^ n ∂μ) = ⟪ι A, ι ((L ^ n) A)⟫_ℂ := by
    have hi : Integrable (fun E : ℝ => ((E ^ n : ℝ) : ℂ)) μ :=
      Complex.ofRealCLM.integrable_comp (hmom n).1
    have he :
        (∫ E : ℝ, ((E ^ n : ℝ) : ℂ) ∂μ) =
          ((∫ E : ℝ, E ^ n ∂μ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hmom n).1
    constructor
    · simpa only [Complex.ofReal_pow] using hi
    · simpa only [Complex.ofReal_pow] using he.trans (hmom n).2
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
      constructor
      · refine (hp.1.add hr.1).congr ?_
        exact Filter.Eventually.of_forall fun E => by
          simp only [Pi.add_apply, Polynomial.eval_add, map_add, add_mul]
      · simp only [Polynomial.eval_add, map_add, LinearMap.add_apply,
          inner_add_left, add_mul]
        rw [integral_add hp.1 hr.1, hp.2, hr.2]
  | monomial m c =>
      induction q using Polynomial.induction_on' with
      | add q r hq hr =>
          constructor
          · refine (hq.1.add hr.1).congr ?_
            exact Filter.Eventually.of_forall fun E => by
              simp only [Pi.add_apply, Polynomial.eval_add, mul_add]
          · simp only [Polynomial.eval_add, map_add, LinearMap.add_apply,
              inner_add_right, mul_add]
            rw [integral_add hq.1 hr.1, hq.2, hr.2]
      | monomial n d =>
          have hfun :
              (fun E : ℝ =>
                (starRingEnd ℂ) ((Polynomial.monomial m c).eval (E : ℂ)) *
                  (Polynomial.monomial n d).eval (E : ℂ)) =
                (fun E : ℝ => ((starRingEnd ℂ) c * d) * (E : ℂ) ^ (m + n)) := by
            funext E
            simp [Polynomial.eval_monomial, pow_add] <;> ring
          have hpair :
              ⟪ι ((L ^ m) A), ι ((L ^ n) A)⟫_ℂ =
                ⟪ι A, ι ((L ^ (m + n)) A)⟫_ℂ := by
            calc
              ⟪ι ((L ^ m) A), ι ((L ^ n) A)⟫_ℂ =
                  ⟪ι A, ι ((L ^ m) ((L ^ n) A))⟫_ℂ :=
                inner_pow_transfer_closedOperator hsymm A ((L ^ n) A) m
              _ = ⟪ι A, ι ((L ^ (m + n)) A)⟫_ℂ := by
                rw [pow_add, Module.End.mul_apply]
          constructor
          · rw [hfun]
            exact (hpow (m + n)).1.const_mul _
          · rw [hfun, integral_const_mul, (hpow (m + n)).2]
            simp only [aeval_monomial_apply_closedOperator, map_smul,
              inner_smul_left, inner_smul_right]
            rw [hpair]
            ring

private theorem polynomial_scalar_moments_closedOperator
    (hsymm : ∀ A B, ⟪ι (L A), ι B⟫_ℂ = ⟪ι A, ι (L B)⟫_ℂ)
    (A : 𝓥) {μ : Measure ℝ}
    (hmom : ∀ n : ℕ, Integrable (fun E : ℝ => E ^ n) μ ∧
      ((∫ E, E ^ n ∂μ : ℝ) : ℂ) = ⟪ι A, ι ((L ^ n) A)⟫_ℂ)
    (p : Polynomial ℂ) :
    Integrable (fun E : ℝ => p.eval (E : ℂ)) μ ∧
      (∫ E : ℝ, p.eval (E : ℂ) ∂μ) =
        ⟪ι A, ι ((Polynomial.aeval L p) A)⟫_ℂ := by
  simpa using polynomial_pairing_closedOperator hsymm A hmom (1 : Polynomial ℂ) p

private theorem polynomial_norm_sq_closedOperator
    (hsymm : ∀ A B, ⟪ι (L A), ι B⟫_ℂ = ⟪ι A, ι (L B)⟫_ℂ)
    (A : 𝓥) {μ : Measure ℝ}
    (hmom : ∀ n : ℕ, Integrable (fun E : ℝ => E ^ n) μ ∧
      ((∫ E, E ^ n ∂μ : ℝ) : ℂ) = ⟪ι A, ι ((L ^ n) A)⟫_ℂ)
    (p : Polynomial ℂ) :
    Integrable (fun E : ℝ => ‖p.eval (E : ℂ)‖ ^ 2) μ ∧
      (∫ E : ℝ, ‖p.eval (E : ℂ)‖ ^ 2 ∂μ) =
        ‖ι ((Polynomial.aeval L p) A)‖ ^ 2 := by
  have hp := polynomial_pairing_closedOperator hsymm A hmom p p
  have hmul (w : ℂ) :
      (starRingEnd ℂ) w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    simpa [inner, mul_comm] using inner_self_real_sq_closedOperator w
  have hi :
      Integrable
        (fun E : ℝ =>
          ((starRingEnd ℂ) (p.eval (E : ℂ)) * p.eval (E : ℂ)).re) μ :=
    Complex.reCLM.integrable_comp hp.1
  have he :
      (∫ E : ℝ,
        ((starRingEnd ℂ) (p.eval (E : ℂ)) * p.eval (E : ℂ)).re ∂μ) =
        (∫ E : ℝ,
          (starRingEnd ℂ) (p.eval (E : ℂ)) * p.eval (E : ℂ) ∂μ).re :=
    Complex.reCLM.integral_comp_comm hp.1
  constructor
  · simpa only [hmul, Complex.ofReal_re] using hi
  · rw [hp.2, inner_self_real_sq_closedOperator, Complex.ofReal_re] at he
    simpa only [hmul, Complex.ofReal_re] using he

private theorem norm_sub_smul_lower_closedOperator
    (u v : H) (huv : ⟪v, u⟫_ℂ = ⟪u, v⟫_ℂ) (z : ℂ) :
    |z.im| * ‖u‖ ≤ ‖v - z • u‖ := by
  have hconj :
      (starRingEnd ℂ) ⟪u, v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [inner_conj_symm, huv]
  have hreal : (⟪u, v⟫_ℂ).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  have him :
      (⟪u, v - z • u⟫_ℂ).im = -z.im * ‖u‖ ^ 2 := by
    rw [inner_sub_right, inner_smul_right, inner_self_real_sq_closedOperator]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hreal, mul_zero, add_zero]
    ring
  have habs : |z.im| * ‖u‖ ^ 2 ≤ ‖u‖ * ‖v - z • u‖ := by
    calc
      |z.im| * ‖u‖ ^ 2 = |(⟪u, v - z • u⟫_ℂ).im| := by
        rw [him, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖u‖)]
      _ ≤ ‖⟪u, v - z • u⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖u‖ * ‖v - z • u‖ := norm_inner_le_norm _ _
  by_cases hu : ‖u‖ = 0
  · simpa only [hu, mul_zero] using norm_nonneg (v - z • u)
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
    apply (mul_le_mul_iff_right₀ hupos).mp
    nlinarith only [habs]

private theorem resolvent_range_isClosed_closedOperator
    (T : H →ₗ.[ℂ] H)
    (hclosed : IsClosed (T.graph : Set (H × H)))
    (hsymm : ∀ x y : T.domain, ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ)
    (z : ℂ) (hz : z.im ≠ 0) :
    IsClosed (Set.range fun x : T.domain => T x - z • (x : H)) := by
  let F : H × H →L[ℂ] H :=
    ContinuousLinearMap.snd ℂ H H - z • ContinuousLinearMap.fst ℂ H H
  let d : ℝ := |z.im|⁻¹
  have hd : 0 ≤ d := by
    dsimp [d]
    positivity
  let K : NNReal :=
    ⟨max d (1 + ‖z‖ * d), le_trans hd (le_max_left _ _)⟩
  letI : CompleteSpace T.graph := hclosed.completeSpace_coe
  have hbound (p : T.graph) :
      ‖(p : H × H)‖ ≤ (K : ℝ) * ‖F (p : H × H)‖ := by
    obtain ⟨x, hx, hTx⟩ :=
      (LinearPMap.mem_graph_iff T).mp p.property
    change max ‖(p : H × H).1‖ ‖(p : H × H).2‖ ≤
      (K : ℝ) * ‖(p : H × H).2 - z • (p : H × H).1‖
    rw [← hx, ← hTx]
    have hxbound : ‖(x : H)‖ ≤ d * ‖T x - z • (x : H)‖ := by
      have hlower :=
        norm_sub_smul_lower_closedOperator (x : H) (T x) (hsymm x x) z
      calc
        ‖(x : H)‖ ≤ ‖T x - z • (x : H)‖ / |z.im| := by
          apply (le_div_iff₀ (abs_pos.mpr hz)).2
          simpa only [mul_comm] using hlower
        _ = d * ‖T x - z • (x : H)‖ := by
          dsimp [d]
          ring
    have hTxbound :
        ‖T x‖ ≤ (1 + ‖z‖ * d) * ‖T x - z • (x : H)‖ := by
      calc
        ‖T x‖ = ‖(T x - z • (x : H)) + z • (x : H)‖ := by
          congr 1
          abel
        _ ≤ ‖T x - z • (x : H)‖ + ‖z‖ * ‖(x : H)‖ := by
          simpa only [norm_smul] using
            norm_add_le (T x - z • (x : H)) (z • (x : H))
        _ ≤ ‖T x - z • (x : H)‖ +
            ‖z‖ * (d * ‖T x - z • (x : H)‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hxbound (norm_nonneg _))
        _ = (1 + ‖z‖ * d) * ‖T x - z • (x : H)‖ := by ring
    apply max_le
    · exact hxbound.trans
        (mul_le_mul_of_nonneg_right
          (show d ≤ (K : ℝ) from le_max_left _ _) (norm_nonneg _))
    · exact hTxbound.trans
        (mul_le_mul_of_nonneg_right
          (show 1 + ‖z‖ * d ≤ (K : ℝ) from le_max_right _ _) (norm_nonneg _))
  have hanti :
      AntilipschitzWith K (fun p : T.graph => F (p : H × H)) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro p q
    simpa [dist_eq_norm] using hbound (p - q)
  have hrange :
      Set.range (fun p : T.graph => F (p : H × H)) =
        Set.range (fun x : T.domain => T x - z • (x : H)) := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨x, hx, hTx⟩ :=
        (LinearPMap.mem_graph_iff T).mp p.property
      refine ⟨x, ?_⟩
      change T x - z • (x : H) =
        (p : H × H).2 - z • (p : H × H).1
      rw [hx, hTx]
    · rintro ⟨x, rfl⟩
      exact ⟨⟨((x : H), T x), T.mem_graph x⟩, rfl⟩
  rw [← hrange]
  exact hanti.isClosed_range
    (F.uniformContinuous.comp uniformContinuous_subtype_val)

private theorem integral_norm_sq_le_closedOperator
    {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℂ}
    (hf : Integrable f μ)
    (hf2 : Integrable (fun E : ℝ => ‖f E‖ ^ 2) μ) :
    ‖∫ E : ℝ, f E ∂μ‖ ^ 2 ≤
      ((∫ _ : ℝ, (1 : ℝ) ∂μ) + 1) * ∫ E : ℝ, ‖f E‖ ^ 2 ∂μ := by
  let M : ℝ := ∫ _ : ℝ, (1 : ℝ) ∂μ
  let J : ℝ := ∫ E : ℝ, ‖f E‖ ∂μ
  let S : ℝ := ∫ E : ℝ, ‖f E‖ ^ 2 ∂μ
  let K : ℝ := M + 1
  have hM : 0 ≤ M := integral_nonneg (fun _ => zero_le_one)
  have hK : 0 < K := by
    dsimp [K]
    linarith
  have hOne : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
  have hexpand :
      (fun E : ℝ => (K * ‖f E‖ - J) ^ 2) =
        (fun E : ℝ =>
          K ^ 2 * ‖f E‖ ^ 2 - (2 * K * J) * ‖f E‖ + J ^ 2 * 1) := by
    funext E
    ring
  have hquad_int :
      (∫ E : ℝ, (K * ‖f E‖ - J) ^ 2 ∂μ) =
        K ^ 2 * S - (2 * K * J) * J + J ^ 2 * M := by
    have h1 : Integrable (fun E : ℝ => K ^ 2 * ‖f E‖ ^ 2) μ := hf2.const_mul _
    have h2 : Integrable (fun E : ℝ => 2 * K * J * ‖f E‖) μ := hf.norm.const_mul _
    have h3 : Integrable (fun _ : ℝ => J ^ 2 * (1 : ℝ)) μ := hOne.const_mul _
    have h12 : Integrable (fun E : ℝ => K ^ 2 * ‖f E‖ ^ 2 - 2 * K * J * ‖f E‖) μ := h1.sub h2
    rw [hexpand, integral_add h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hquad : 0 ≤ K * (K * S - J ^ 2) - J ^ 2 := by
    have h :
        0 ≤ ∫ E : ℝ, (K * ‖f E‖ - J) ^ 2 ∂μ :=
      integral_nonneg (fun E => sq_nonneg (K * ‖f E‖ - J))
    rw [hquad_int] at h
    dsimp only [K] at h ⊢
    nlinarith only [h]
  have hJS : J ^ 2 ≤ K * S := by
    by_contra hn
    have hneg : K * S - J ^ 2 < 0 := sub_neg.mpr (lt_of_not_ge hn)
    have hmul : K * (K * S - J ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hK hneg
    nlinarith only [hquad, hmul, sq_nonneg J]
  have hN : ‖∫ E : ℝ, f E ∂μ‖ ≤ J :=
    norm_integral_le_integral_norm _
  have hN2 : ‖∫ E : ℝ, f E ∂μ‖ ^ 2 ≤ J ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hN 2
  exact hN2.trans hJS

private theorem weighted_exponential_integrable_closedOperator
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a)
    (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) (z : ℂ) :
    Integrable
      (fun E : ℝ => ‖(E : ℂ) - z‖ ^ 2 * Real.exp ((a / 2) * |E|)) μ := by
  have hzero : Integrable (fun E : ℝ => Real.exp (0 * |E|)) μ := by
    simpa only [zero_mul, Real.exp_zero] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) μ)
  have hhalf : Integrable (fun E : ℝ => Real.exp ((a / 2) * |E|)) μ :=
    ProbabilityTheory.integrable_exp_mul_of_le_of_le
      (X := fun E : ℝ => |E|) (t := a / 2) hzero hexp
      (by linarith) (by linarith)
  have hpos :
      Integrable (fun E : ℝ => Real.exp ((a / 2 + a / 2) * |E|)) μ := by
    have heq : a / 2 + a / 2 = a := by ring
    simpa only [heq] using hexp
  have hneg :
      Integrable (fun E : ℝ => Real.exp ((a / 2 - a / 2) * |E|)) μ := by
    simpa only [sub_self] using hzero
  have hpow :
      Integrable (fun E : ℝ => |E| ^ 2 * Real.exp ((a / 2) * |E|)) μ := by
    have h :=
      ProbabilityTheory.integrable_pow_abs_mul_exp_add_of_integrable_exp_mul
        (μ := μ) (X := fun E : ℝ => |E|) (v := a / 2) (t := a / 2)
        (x := 0) hpos hneg le_rfl
        (by
          rw [abs_of_pos (half_pos ha)]
          exact half_pos ha) 2
    simpa only [abs_abs, zero_mul, add_zero] using h
  have hmajor :
      Integrable
        (fun E : ℝ =>
          2 * (|E| ^ 2 * Real.exp ((a / 2) * |E|)) +
            (2 * ‖z‖ ^ 2) * Real.exp ((a / 2) * |E|)) μ :=
    (hpow.const_mul 2).add (hhalf.const_mul (2 * ‖z‖ ^ 2))
  have hcont :
      Continuous
        (fun E : ℝ => ‖(E : ℂ) - z‖ ^ 2 * Real.exp ((a / 2) * |E|)) := by
    fun_prop
  refine hmajor.mono' hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun E => ?_
  have hn : ‖(E : ℂ) - z‖ ≤ |E| + ‖z‖ := by
    calc
      ‖(E : ℂ) - z‖ ≤ ‖(E : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ = |E| + ‖z‖ := by simp
  have hn2 : ‖(E : ℂ) - z‖ ^ 2 ≤ (|E| + ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hsq : ‖(E : ℂ) - z‖ ^ 2 ≤ 2 * |E| ^ 2 + 2 * ‖z‖ ^ 2 := by
    nlinarith only [hn2, sq_nonneg (|E| - ‖z‖)]
  calc
    ‖‖(E : ℂ) - z‖ ^ 2 * Real.exp ((a / 2) * |E|)‖ =
        ‖(E : ℂ) - z‖ ^ 2 * Real.exp ((a / 2) * |E|) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ (2 * |E| ^ 2 + 2 * ‖z‖ ^ 2) * Real.exp ((a / 2) * |E|) :=
      mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = 2 * (|E| ^ 2 * Real.exp ((a / 2) * |E|)) +
        (2 * ‖z‖ ^ 2) * Real.exp ((a / 2) * |E|) := by ring

set_option maxHeartbeats 2000000 in
private theorem isResolventMeasure_of_polynomial_norms_closedOperator
    (hdense : DenseRange ι)
    (hsymm : ∀ A B, ⟪ι (L A), ι B⟫_ℂ = ⟪ι A, ι (L B)⟫_ℂ)
    (A : 𝓥) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hnorm : ∀ p : Polynomial ℂ,
      Integrable (fun E : ℝ => ‖p.eval (E : ℂ)‖ ^ 2) μ ∧
        (∫ E : ℝ, ‖p.eval (E : ℂ)‖ ^ 2 ∂μ) =
          ‖ι ((Polynomial.aeval L p) A)‖ ^ 2)
    (hscalar : ∀ p : Polynomial ℂ,
      Integrable (fun E : ℝ => p.eval (E : ℂ)) μ ∧
        (∫ E : ℝ, p.eval (E : ℂ) ∂μ) =
          ⟪ι A, ι ((Polynomial.aeval L p) A)⟫_ℂ)
    {a : ℝ} (ha : 0 < a) (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) :
    IsResolventMeasure (closedOperator ι L) (ι A) μ := by
  refine ⟨inferInstance, ?_⟩
  intro z hz
  have hdenom (E : ℝ) : (E : ℂ) - z ≠ 0 := by
    intro hE
    apply hz
    have him := congrArg Complex.im hE
    simpa using him
  have hcont : Continuous (fun E : ℝ => ((E : ℂ) - z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ hdenom
  have hlower (E : ℝ) : |z.im| ≤ ‖(E : ℂ) - z‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      (Complex.abs_im_le_norm ((E : ℂ) - z))
  have hbound (E : ℝ) : ‖((E : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ (abs_pos.mpr hz) (hlower E)
  have hint : Integrable (fun E : ℝ => ((E : ℂ) - z)⁻¹) μ :=
    (integrable_const (|z.im|⁻¹)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  have herror (E : ℝ) (p : Polynomial ℂ) :
      ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 =
        ‖(E : ℂ) - z‖ ^ 2 *
          ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2 := by
    have hid :
        (1 : ℂ) - ((E : ℂ) - z) * p.eval (E : ℂ) =
          ((E : ℂ) - z) * (((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)) := by
      rw [mul_sub, mul_inv_cancel₀ (hdenom E)]
    rw [hid, norm_mul, mul_pow]
  have hpoly_eval (p : Polynomial ℂ) (E : ℝ) :
      (1 - (Polynomial.X - Polynomial.C z) * p).eval (E : ℂ) =
        1 - ((E : ℂ) - z) * p.eval (E : ℂ) := by
    change
      (Polynomial.evalRingHom (E : ℂ))
        (1 - (Polynomial.X - Polynomial.C z) * p) = _
    rw [map_sub, map_one, map_mul, map_sub]
    change
      1 - ((Polynomial.X : Polynomial ℂ).eval (E : ℂ) -
        (Polynomial.C z).eval (E : ℂ)) * p.eval (E : ℂ) = _
    rw [Polynomial.eval_X, Polynomial.eval_C]
  have hpoly_norm_fun (p : Polynomial ℂ) :
      (fun E : ℝ =>
        ‖(1 - (Polynomial.X - Polynomial.C z) * p).eval (E : ℂ)‖ ^ 2) =
        (fun E : ℝ => ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2) := by
    funext E
    rw [hpoly_eval]
  have hwexp :
      Integrable
        (fun E : ℝ => ‖(E : ℂ) - z‖ ^ 2 * Real.exp ((a / 2) * |E|)) μ :=
    weighted_exponential_integrable_closedOperator ha hexp z
  have hw : Integrable (fun E : ℝ => ‖(E : ℂ) - z‖ ^ 2) μ := by
    have hwcont : Continuous (fun E : ℝ => ‖(E : ℂ) - z‖ ^ 2) := by
      fun_prop
    refine hwexp.mono' hwcont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun E => ?_
    have he : 1 ≤ Real.exp ((a / 2) * |E|) :=
      Real.one_le_exp (by positivity)
    calc
      ‖‖(E : ℂ) - z‖ ^ 2‖ = ‖(E : ℂ) - z‖ ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ‖(E : ℂ) - z‖ ^ 2 * Real.exp ((a / 2) * |E|) := by
        nlinarith only
          [mul_nonneg (sq_nonneg ‖(E : ℂ) - z‖) (sub_nonneg.mpr he)]
  let w : ℝ → NNReal := fun E => ‖(E : ℂ) - z‖₊ ^ 2
  have hwmeas : Measurable w := by
    fun_prop
  let ν : Measure ℝ := μ.withDensity (fun E => (w E : ENNReal))
  have hνone : Integrable (fun _ : ℝ => (1 : ℝ)) ν := by
    change Integrable (fun _ : ℝ => (1 : ℝ))
      (μ.withDensity (fun E => (w E : ENNReal)))
    apply (integrable_withDensity_iff_integrable_smul hwmeas).2
    simpa [w, NNReal.smul_def, smul_eq_mul] using hw
  have hνexp :
      Integrable (fun E : ℝ => Real.exp ((a / 2) * |E|)) ν := by
    change Integrable (fun E : ℝ => Real.exp ((a / 2) * |E|))
      (μ.withDensity (fun E => (w E : ENNReal)))
    apply (integrable_withDensity_iff_integrable_smul hwmeas).2
    simpa [w, NNReal.smul_def, smul_eq_mul] using hwexp
  letI : IsFiniteMeasure ν :=
    (integrable_const_iff_isFiniteMeasure
      (one_ne_zero : (1 : ℝ) ≠ 0)).mp hνone
  have hνinv : MemLp (fun E : ℝ => ((E : ℂ) - z)⁻¹) 2 ν :=
    MemLp.of_bound hcont.aestronglyMeasurable (|z.im|⁻¹)
      (Filter.Eventually.of_forall hbound)
  have hresidual_integrable (p : Polynomial ℂ) :
      Integrable
        (fun E : ℝ => ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2) μ := by
    rw [← hpoly_norm_fun p]
    exact (hnorm (1 - (Polynomial.X - Polynomial.C z) * p)).1
  have hνerror (p : Polynomial ℂ) :
      Integrable
        (fun E : ℝ => ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2) ν := by
    change Integrable
      (fun E : ℝ => ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2)
      (μ.withDensity (fun E => (w E : ENNReal)))
    apply (integrable_withDensity_iff_integrable_smul hwmeas).2
    have heq :
        (fun E : ℝ => w E • ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2) =
          (fun E : ℝ => ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2) := by
      funext E
      simpa [w, NNReal.smul_def, smul_eq_mul] using (herror E p).symm
    rw [heq]
    exact hresidual_integrable p
  have happrox :
      ∀ ε : ℝ, 0 < ε → ∃ p : Polynomial ℂ,
        Integrable
            (fun E : ℝ => ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2) ν ∧
          (∫ E : ℝ, ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2 ∂ν) < ε := by
    intro ε hε
    obtain ⟨p, hp⟩ :=
      exists_polynomial_approx (half_pos ha) hνexp hνinv hε
    exact ⟨p, hνerror p, hp⟩
  have hweighted_integral (p : Polynomial ℂ) :
      (∫ E : ℝ, ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2 ∂ν) =
        ∫ E : ℝ, ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 ∂μ := by
    change
      (∫ E : ℝ, ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2
        ∂(μ.withDensity (fun E => (w E : ENNReal)))) = _
    rw [integral_withDensity_eq_integral_smul hwmeas]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun E => by
      simpa [w, NNReal.smul_def, smul_eq_mul] using (herror E p).symm
  have hμerror (p : Polynomial ℂ) :
      Integrable
          (fun E : ℝ => ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2) μ ∧
        (∫ E : ℝ, ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2 ∂μ) ≤
          (|z.im| ^ 2)⁻¹ *
            ∫ E : ℝ, ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 ∂μ := by
    have hδ : 0 < |z.im| ^ 2 := pow_pos (abs_pos.mpr hz) 2
    have hb (E : ℝ) :
        ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2 ≤
          (|z.im| ^ 2)⁻¹ *
            ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 := by
      have hquot :
          ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2 ≤
            ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 / |z.im| ^ 2 := by
        apply (le_div_iff₀ hδ).2
        calc
          ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2 * |z.im| ^ 2 =
              |z.im| ^ 2 *
                ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2 := mul_comm _ _
          _ ≤ ‖(E : ℂ) - z‖ ^ 2 *
              ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hlower E) 2) (sq_nonneg _)
          _ = ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 :=
            (herror E p).symm
      calc
        ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2 ≤
            ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 / |z.im| ^ 2 := hquot
        _ = (|z.im| ^ 2)⁻¹ *
            ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 := by
          rw [div_eq_mul_inv]
          exact mul_comm _ _
    have hm :
        Integrable
          (fun E : ℝ => (|z.im| ^ 2)⁻¹ *
            ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2) μ :=
      (hresidual_integrable p).const_mul _
    have hi :
        Integrable
          (fun E : ℝ => ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2) μ := by
      refine hm.mono'
        ((hint.sub (hscalar p).1).aestronglyMeasurable.norm.pow 2) ?_
      exact Filter.Eventually.of_forall fun E => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hb E
    refine ⟨hi, ?_⟩
    calc
      (∫ E : ℝ, ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2 ∂μ) ≤
          ∫ E : ℝ, (|z.im| ^ 2)⁻¹ *
            ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 ∂μ :=
        integral_mono hi hm hb
      _ = (|z.im| ^ 2)⁻¹ *
          ∫ E : ℝ, ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 ∂μ := by
        rw [integral_const_mul]
  have hresidual_small :
      ∀ ε : ℝ, 0 < ε → ∃ p : Polynomial ℂ,
        (∫ E : ℝ, ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 ∂μ) < ε := by
    intro ε hε
    obtain ⟨p, _, hp⟩ := happrox ε hε
    refine ⟨p, ?_⟩
    rw [← hweighted_integral p]
    exact hp
  have heval_residual (p : Polynomial ℂ) :
      ι ((Polynomial.aeval L
        (1 - (Polynomial.X - Polynomial.C z) * p)) A) =
        ι A - (ι (L ((Polynomial.aeval L p) A)) -
          z • ι ((Polynomial.aeval L p) A)) := by
    have hp :
        Polynomial.aeval L (1 - (Polynomial.X - Polynomial.C z) * p) =
          1 - (L - algebraMap ℂ (Module.End ℂ 𝓥) z) *
            Polynomial.aeval L p := by
      simp only [map_sub, map_one, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hp]
    change
      ι (A - (L ((Polynomial.aeval L p) A) -
        z • ((Polynomial.aeval L p) A))) = _
    simp only [map_sub, map_smul]
  have hresidual_vector_norm (p : Polynomial ℂ) :
      ‖ι A - (ι (L ((Polynomial.aeval L p) A)) -
        z • ι ((Polynomial.aeval L p) A))‖ ^ 2 =
        ∫ E : ℝ, ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 ∂μ := by
    calc
      ‖ι A - (ι (L ((Polynomial.aeval L p) A)) -
          z • ι ((Polynomial.aeval L p) A))‖ ^ 2 =
          ‖ι ((Polynomial.aeval L
            (1 - (Polynomial.X - Polynomial.C z) * p)) A)‖ ^ 2 := by
        rw [heval_residual p]
      _ = ∫ E : ℝ, ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 ∂μ := by
        rw [← hpoly_norm_fun p]
        exact (hnorm (1 - (Polynomial.X - Polynomial.C z) * p)).2.symm
  have hgraph_polynomial (p : Polynomial ℂ) :
      (ι ((Polynomial.aeval L p) A), ι (L ((Polynomial.aeval L p) A))) ∈
        (closedOperator ι L).graph := by
    rw [closedOperator_graph hdense hsymm]
    change
      (ι ((Polynomial.aeval L p) A), ι (L ((Polynomial.aeval L p) A))) ∈
        ((Submodule.span ℂ
          (Set.range fun A : 𝓥 => (ι A, ι (L A)))).topologicalClosure :
          Set (H × H))
    rw [Submodule.topologicalClosure_coe]
    apply subset_closure
    exact Submodule.subset_span ⟨(Polynomial.aeval L p) A, rfl⟩
  have happrox_domain :
      ∀ ε : ℝ, 0 < ε → ∃ u : (closedOperator ι L).domain,
        ‖ι A - (closedOperator ι L u - z • (u : H))‖ ^ 2 < ε := by
    intro ε hε
    obtain ⟨p, hp⟩ := hresidual_small ε hε
    obtain ⟨u, hu, hTu⟩ :=
      (LinearPMap.mem_graph_iff (closedOperator ι L)).mp (hgraph_polynomial p)
    change (u : H) = ι ((Polynomial.aeval L p) A) at hu
    change closedOperator ι L u = ι (L ((Polynomial.aeval L p) A)) at hTu
    refine ⟨u, ?_⟩
    rw [hTu, hu, hresidual_vector_norm p]
    exact hp
  have hιA_closure :
      ι A ∈ closure
        (Set.range fun u : (closedOperator ι L).domain =>
          closedOperator ι L u - z • (u : H)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨u, hu⟩ := happrox_domain (ε ^ 2) (pow_pos hε 2)
    refine ⟨closedOperator ι L u - z • (u : H), ⟨u, rfl⟩, ?_⟩
    have hu' : ‖ι A - (closedOperator ι L u - z • (u : H))‖ < ε := by
      nlinarith only
        [hu, hε, norm_nonneg (ι A - (closedOperator ι L u - z • (u : H)))]
    simpa only [dist_eq_norm, norm_sub_rev] using hu'
  have hTclosed : IsClosed ((closedOperator ι L).graph : Set (H × H)) := by
    rw [closedOperator_graph hdense hsymm]
    change
      IsClosed
        ((Submodule.span ℂ
          (Set.range fun A : 𝓥 => (ι A, ι (L A)))).topologicalClosure :
          Set (H × H))
    rw [Submodule.topologicalClosure_coe]
    exact isClosed_closure
  have hTsymm := closedOperator_symmetric hdense hsymm
  have hrange_closed :=
    resolvent_range_isClosed_closedOperator
      (closedOperator ι L) hTclosed hTsymm z hz
  rw [hrange_closed.closure_eq] at hιA_closure
  obtain ⟨φ, hφ⟩ := hιA_closure
  refine ⟨φ, hφ, ?_⟩
  let R : Polynomial ℂ → ℝ := fun p =>
    ∫ E : ℝ, ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖ ^ 2 ∂μ
  let M : ℝ := (∫ _ : ℝ, (1 : ℝ) ∂μ) + 1
  let C : ℝ := (|z.im| ^ 2)⁻¹
  let K : ℝ := 2 * (‖ι A‖ ^ 2 + M) * C
  have hM : 0 ≤ M := by
    have hm : 0 ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ :=
      integral_nonneg (fun _ => zero_le_one)
    dsimp [M]
    linarith
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hestimate (p : Polynomial ℂ) :
      ‖⟪ι A, (φ : H)⟫_ℂ -
        ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ‖ ^ 2 ≤ K * R p := by
    let Q : H := ι ((Polynomial.aeval L p) A)
    let v : H :=
      ι A - (ι (L ((Polynomial.aeval L p) A)) - z • Q)
    obtain ⟨u, hu, hTu⟩ :=
      (LinearPMap.mem_graph_iff (closedOperator ι L)).mp (hgraph_polynomial p)
    change (u : H) = Q at hu
    change closedOperator ι L u = ι (L ((Polynomial.aeval L p) A)) at hTu
    have hs :
        ⟪closedOperator ι L φ - closedOperator ι L u,
          (φ : H) - (u : H)⟫_ℂ =
        ⟪(φ : H) - (u : H),
          closedOperator ι L φ - closedOperator ι L u⟫_ℂ := by
      simp only [inner_sub_left, inner_sub_right]
      rw [hTsymm φ φ, hTsymm φ u, hTsymm u φ, hTsymm u u] <;> abel
    have hres_eq :
        (closedOperator ι L φ - closedOperator ι L u) -
            z • ((φ : H) - (u : H)) =
          ι A - (closedOperator ι L u - z • (u : H)) := by
      calc
        (closedOperator ι L φ - closedOperator ι L u) -
            z • ((φ : H) - (u : H)) =
            (closedOperator ι L φ - z • (φ : H)) -
              (closedOperator ι L u - z • (u : H)) := by
          rw [smul_sub]
          abel
        _ = ι A - (closedOperator ι L u - z • (u : H)) := by
          rw [show closedOperator ι L φ - z • (φ : H) = ι A from hφ]
    have hlow :=
      norm_sub_smul_lower_closedOperator
        ((φ : H) - (u : H))
        (closedOperator ι L φ - closedOperator ι L u) hs z
    rw [hres_eq, hTu, hu] at hlow
    change |z.im| * ‖(φ : H) - Q‖ ≤ ‖v‖ at hlow
    have hrv : ‖v‖ ^ 2 = R p := hresidual_vector_norm p
    have hlow2 :
        (|z.im| * ‖(φ : H) - Q‖) ^ 2 ≤ R p := by
      rw [← hrv]
      exact pow_le_pow_left₀
        (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hlow 2
    have hdist2 : ‖(φ : H) - Q‖ ^ 2 ≤ C * R p := by
      calc
        ‖(φ : H) - Q‖ ^ 2 ≤ R p / |z.im| ^ 2 := by
          apply (le_div_iff₀ (pow_pos (abs_pos.mpr hz) 2)).2
          nlinarith only [hlow2]
        _ = C * R p := by
          dsimp [C]
          ring
    have hinner2 :
        ‖⟪ι A, (φ : H) - Q⟫_ℂ‖ ^ 2 ≤
          ‖ι A‖ ^ 2 * C * R p := by
      calc
        ‖⟪ι A, (φ : H) - Q⟫_ℂ‖ ^ 2 ≤
            (‖ι A‖ * ‖(φ : H) - Q‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ = ‖ι A‖ ^ 2 * ‖(φ : H) - Q‖ ^ 2 := by ring
        _ ≤ ‖ι A‖ ^ 2 * (C * R p) :=
          mul_le_mul_of_nonneg_left hdist2 (sq_nonneg _)
        _ = ‖ι A‖ ^ 2 * C * R p := by ring
    have hscalar2 :
        ‖∫ E : ℝ, ((E : ℂ) - z)⁻¹ - p.eval (E : ℂ) ∂μ‖ ^ 2 ≤
          M * C * R p := by
      calc
        ‖∫ E : ℝ, ((E : ℂ) - z)⁻¹ - p.eval (E : ℂ) ∂μ‖ ^ 2 ≤
            M * ∫ E : ℝ, ‖((E : ℂ) - z)⁻¹ - p.eval (E : ℂ)‖ ^ 2 ∂μ :=
          integral_norm_sq_le_closedOperator
            (hint.sub (hscalar p).1) (hμerror p).1
        _ ≤ M * (C * R p) :=
          mul_le_mul_of_nonneg_left (hμerror p).2 hM
        _ = M * C * R p := by ring
    have hid :
        ⟪ι A, (φ : H)⟫_ℂ -
            (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) =
          ⟪ι A, (φ : H) - Q⟫_ℂ -
            ∫ E : ℝ, ((E : ℂ) - z)⁻¹ - p.eval (E : ℂ) ∂μ := by
      rw [inner_sub_right, integral_sub hint (hscalar p).1, (hscalar p).2]
      dsimp [Q]
      abel
    have htriangle :
        ‖⟪ι A, (φ : H)⟫_ℂ -
          ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ‖ ≤
          ‖⟪ι A, (φ : H) - Q⟫_ℂ‖ +
            ‖∫ E : ℝ, ((E : ℂ) - z)⁻¹ - p.eval (E : ℂ) ∂μ‖ := by
      rw [hid]
      exact norm_sub_le _ _
    have htriangle2 :=
      pow_le_pow_left₀ (norm_nonneg _) htriangle 2
    have hsumbound :
        ‖⟪ι A, (φ : H)⟫_ℂ -
          ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ‖ ^ 2 ≤
          2 * (‖⟪ι A, (φ : H) - Q⟫_ℂ‖ ^ 2 +
            ‖∫ E : ℝ, ((E : ℂ) - z)⁻¹ - p.eval (E : ℂ) ∂μ‖ ^ 2) := by
      nlinarith only
        [htriangle2,
          sq_nonneg
            (‖⟪ι A, (φ : H) - Q⟫_ℂ‖ -
              ‖∫ E : ℝ, ((E : ℂ) - z)⁻¹ - p.eval (E : ℂ) ∂μ‖)]
    calc
      ‖⟪ι A, (φ : H)⟫_ℂ -
          ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ‖ ^ 2 ≤
          2 * (‖⟪ι A, (φ : H) - Q⟫_ℂ‖ ^ 2 +
            ‖∫ E : ℝ, ((E : ℂ) - z)⁻¹ - p.eval (E : ℂ) ∂μ‖ ^ 2) :=
        hsumbound
      _ ≤ 2 * (‖ι A‖ ^ 2 * C * R p + M * C * R p) := by
        linarith only [hinner2, hscalar2]
      _ = K * R p := by
        dsimp [K]
        ring
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  by_contra hnonzero
  have hDpos :
      0 < ‖⟪ι A, (φ : H)⟫_ℂ -
        ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ‖ ^ 2 :=
    pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnonzero)) 2
  have hKpos : 0 < K + 1 := by linarith
  obtain ⟨p, hp⟩ := hresidual_small
    (‖⟪ι A, (φ : H)⟫_ℂ -
      ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ‖ ^ 2 / (K + 1))
    (div_pos hDpos hKpos)
  change R p <
    ‖⟪ι A, (φ : H)⟫_ℂ -
      ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ‖ ^ 2 / (K + 1) at hp
  have hp' := (lt_div_iff₀ hKpos).mp hp
  have he := hestimate p
  have hR : 0 ≤ R p :=
    integral_nonneg (fun E => sq_nonneg
      ‖1 - ((E : ℂ) - z) * p.eval (E : ℂ)‖)
  nlinarith only [hp', he, hR]

/-- The moment measure satisfies the resolvent equation. -/
theorem isResolventMeasure_of_moments (hdense : DenseRange ι)
    (hsymm : ∀ A B, ⟪ι (L A), ι B⟫_ℂ = ⟪ι A, ι (L B)⟫_ℂ) (A : 𝓥) {μ : Measure ℝ}
    [IsFiniteMeasure μ]
    (hmom : ∀ n : ℕ, Integrable (fun E : ℝ => E ^ n) μ ∧
      ((∫ E, E ^ n ∂μ : ℝ) : ℂ) = ⟪ι A, ι ((L ^ n) A)⟫_ℂ)
    {a : ℝ} (ha : 0 < a) (hexp : Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) :
    IsResolventMeasure (closedOperator ι L) (ι A) μ := by
  exact isResolventMeasure_of_polynomial_norms_closedOperator hdense hsymm A
    (polynomial_norm_sq_closedOperator hsymm A hmom)
    (polynomial_scalar_moments_closedOperator hsymm A hmom) ha hexp

/-- Every vector `ι A` has a spectral measure on `[0, ∞)` with an exponential moment and the
moments `⟨ι A, ι (Lⁿ A)⟩`. -/
theorem exists_spectralMeasure (hdense : DenseRange ι)
    (hsymm : ∀ A B, ⟪ι (L A), ι B⟫_ℂ = ⟪ι A, ι (L B)⟫_ℂ)
    (hnonneg : ∀ A, 0 ≤ (⟪ι A, ι (L A)⟫_ℂ).re)
    (hgrowth : ∀ A, ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ n : ℕ,
      ‖ι ((L ^ n) A)‖ ≤ C ^ (n + 1) * (n + k).factorial) (A : 𝓥) :
    ∃ μ : Measure ℝ, IsResolventMeasure (closedOperator ι L) (ι A) μ ∧ μ (Set.Iio 0) = 0 ∧
      (∃ a : ℝ, 0 < a ∧ Integrable (fun E : ℝ => Real.exp (a * |E|)) μ) ∧
      ∀ n : ℕ, Integrable (fun E : ℝ => E ^ n) μ ∧
        ((∫ E, E ^ n ∂μ : ℝ) : ℂ) = ⟪ι A, ι ((L ^ n) A)⟫_ℂ := by
  obtain ⟨μ, hfinite, hsupp, hmom⟩ :=
    exists_moment_measure ι L hsymm hnonneg A
  letI : IsFiniteMeasure μ := hfinite
  obtain ⟨C, k, hC, hbound⟩ := hgrowth A
  have heven (n : ℕ) :
      (∫ E : ℝ, E ^ (2 * n) ∂μ) = ‖ι ((L ^ n) A)‖ ^ 2 := by
    have h := (hmom (2 * n)).2
    have hp :
        ⟪ι A, ι ((L ^ (2 * n)) A)⟫_ℂ =
          ⟪ι ((L ^ n) A), ι ((L ^ n) A)⟫_ℂ := by
      calc
        ⟪ι A, ι ((L ^ (2 * n)) A)⟫_ℂ =
            ⟪ι A, ι ((L ^ n) ((L ^ n) A))⟫_ℂ := by
              rw [two_mul, pow_add, Module.End.mul_apply]
        _ = ⟪ι ((L ^ n) A), ι ((L ^ n) A)⟫_ℂ :=
          (inner_pow_transfer_closedOperator hsymm A ((L ^ n) A) n).symm
    rw [hp, inner_self_real_sq_closedOperator] at h
    exact congrArg Complex.re h
  have hgrowthμ :
      ∀ n : ℕ, ∫ E : ℝ, E ^ (2 * n) ∂μ ≤
        (C ^ (n + 1) * (n + k).factorial) ^ 2 := by
    intro n
    rw [heven n]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound n) 2
  obtain ⟨a, ha, hexp⟩ :=
    integrable_exp_of_moments (fun n => (hmom n).1) hC hgrowthμ
  exact ⟨μ, isResolventMeasure_of_moments hdense hsymm A hmom ha hexp,
    hsupp, ⟨a, ha, hexp⟩, hmom⟩

private theorem norm_sq_add_skew_smul_closedOperator
    (u v : H) (huv : ⟪v, u⟫_ℂ = ⟪u, v⟫_ℂ)
    (c : ℂ) (hc : (starRingEnd ℂ) c = -c) (hc2 : c * c = -1) :
    ‖v + c • u‖ ^ 2 = ‖v‖ ^ 2 + ‖u‖ ^ 2 := by
  have h :
      ⟪v + c • u, v + c • u⟫_ℂ =
        ((‖v‖ ^ 2 + ‖u‖ ^ 2 : ℝ) : ℂ) := by
    calc
      ⟪v + c • u, v + c • u⟫_ℂ =
          ⟪v, v⟫_ℂ + (-(c * c)) * ⟪u, u⟫_ℂ := by
            simp only [inner_add_left, inner_add_right, inner_smul_left,
              inner_smul_right, hc, huv]
            ring
      _ = ((‖v‖ ^ 2 + ‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [hc2]
        simp only [neg_neg, one_mul, inner_self_real_sq_closedOperator,
          Complex.ofReal_add]
  rw [inner_self_real_sq_closedOperator] at h
  exact congrArg Complex.re h

private theorem range_add_skew_smul_isClosed_closedOperator
    (T : H →ₗ.[ℂ] H)
    (hclosed : IsClosed (T.graph : Set (H × H)))
    (hsymm : ∀ x y : T.domain, ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ)
    (c : ℂ) (hc : (starRingEnd ℂ) c = -c) (hc2 : c * c = -1) :
    IsClosed (Set.range fun x : T.domain => T x + c • (x : H)) := by
  let F : H × H →L[ℂ] H :=
    ContinuousLinearMap.snd ℂ H H + c • ContinuousLinearMap.fst ℂ H H
  letI : CompleteSpace T.graph := hclosed.completeSpace_coe
  have hbound (p : T.graph) : ‖(p : H × H)‖ ≤ ‖F (p : H × H)‖ := by
    obtain ⟨x, hx, hTx⟩ :=
      (LinearPMap.mem_graph_iff T).mp p.property
    change max ‖(p : H × H).1‖ ‖(p : H × H).2‖ ≤
      ‖(p : H × H).2 + c • (p : H × H).1‖
    rw [← hx, ← hTx]
    have hn :=
      norm_sq_add_skew_smul_closedOperator
        (x : H) (T x) (hsymm x x) c hc hc2
    apply max_le
    · nlinarith only [hn, norm_nonneg (T x + c • (x : H)),
        norm_nonneg (x : H), sq_nonneg ‖T x‖]
    · nlinarith only [hn, norm_nonneg (T x + c • (x : H)),
        norm_nonneg (T x), sq_nonneg ‖(x : H)‖]
  have hanti :
      AntilipschitzWith 1 (fun p : T.graph => F (p : H × H)) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro p q
    simpa [dist_eq_norm] using hbound (p - q)
  have hrange :
      Set.range (fun p : T.graph => F (p : H × H)) =
        Set.range (fun x : T.domain => T x + c • (x : H)) := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨x, hx, hTx⟩ :=
        (LinearPMap.mem_graph_iff T).mp p.property
      refine ⟨x, ?_⟩
      change T x + c • (x : H) =
        (p : H × H).2 + c • (p : H × H).1
      rw [hx, hTx]
    · rintro ⟨x, rfl⟩
      exact ⟨⟨((x : H), T x), T.mem_graph x⟩, rfl⟩
  rw [← hrange]
  exact hanti.isClosed_range
    (F.uniformContinuous.comp uniformContinuous_subtype_val)

/-- A symmetric operator with dense domain and closed graph is self-adjoint if `T - i` and `T + i`
have dense range. -/
theorem isSelfAdjoint_of_dense_range (T : H →ₗ.[ℂ] H) (hdom : Dense (T.domain : Set H))
    (hclosed : IsClosed (T.graph : Set (H × H)))
    (hsymm : ∀ x y : T.domain, ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ)
    (hplus : Dense (Set.range fun x : T.domain => T x + Complex.I • (x : H)))
    (hminus : Dense (Set.range fun x : T.domain => T x - Complex.I • (x : H))) :
    IsSelfAdjoint T := by
  have hplus_closed :
      IsClosed (Set.range fun x : T.domain => T x + Complex.I • (x : H)) :=
    range_add_skew_smul_isClosed_closedOperator
      T hclosed hsymm Complex.I (by simp) (by simp)
  have hminus_closed :
      IsClosed (Set.range fun x : T.domain => T x - Complex.I • (x : H)) := by
    simpa only [neg_smul, sub_eq_add_neg] using
      range_add_skew_smul_isClosed_closedOperator
        T hclosed hsymm (-Complex.I) (by simp) (by simp)
  have hplus_surj :
      Function.Surjective (fun x : T.domain => T x + Complex.I • (x : H)) := by
    intro y
    change y ∈ Set.range (fun x : T.domain => T x + Complex.I • (x : H))
    rw [← hplus_closed.closure_eq, hplus.closure_eq]
    trivial
  have hminus_surj :
      Function.Surjective (fun x : T.domain => T x - Complex.I • (x : H)) := by
    intro y
    change y ∈ Set.range (fun x : T.domain => T x - Complex.I • (x : H))
    rw [← hminus_closed.closure_eq, hminus.closure_eq]
    trivial
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hdom]
  apply le_antisymm
  · intro p hp
    have hadj (u : T.domain) :
        ⟪T u, p.1⟫_ℂ = ⟪(u : H), p.2⟫_ℂ := by
      have h := (Submodule.mem_adjoint_iff T.graph p).mp hp
      exact sub_eq_zero.mp (h (u : H) (T u) (T.mem_graph u))
    obtain ⟨x, hx⟩ := hminus_surj (p.2 - Complex.I • p.1)
    change T x - Complex.I • (x : H) = p.2 - Complex.I • p.1 at hx
    have hdiff :
        p.2 - T x = Complex.I • (p.1 - (x : H)) := by
      rw [smul_sub]
      calc
        p.2 - T x =
            (p.2 - Complex.I • p.1) - (T x - Complex.I • (x : H)) +
              (Complex.I • p.1 - Complex.I • (x : H)) := by
                abel
        _ = Complex.I • p.1 - Complex.I • (x : H) := by
          rw [hx]
          abel
    have horth (u : T.domain) :
        ⟪T u + Complex.I • (u : H), p.1 - (x : H)⟫_ℂ = 0 := by
      calc
        ⟪T u + Complex.I • (u : H), p.1 - (x : H)⟫_ℂ =
            ⟪(u : H), p.2 - T x⟫_ℂ +
              (starRingEnd ℂ) Complex.I *
                ⟪(u : H), p.1 - (x : H)⟫_ℂ := by
                  simp only [inner_add_left, inner_sub_right, inner_smul_left,
                    hadj u, hsymm u x]
                  ring
        _ = 0 := by
          rw [hdiff, inner_smul_right]
          simp [inner_sub_right]
    have hp1 : p.1 = (x : H) := by
      obtain ⟨u, hu⟩ := hplus_surj (p.1 - (x : H))
      change T u + Complex.I • (u : H) = p.1 - (x : H) at hu
      have h := horth u
      rw [hu] at h
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h)
    have hp2 : T x = p.2 := by
      rw [hp1, sub_self, smul_zero] at hdiff
      exact (sub_eq_zero.mp hdiff).symm
    have hpair : p = ((x : H), T x) := Prod.ext hp1 hp2.symm
    rw [hpair]
    exact T.mem_graph x
  · intro p hp
    apply (Submodule.mem_adjoint_iff T.graph p).mpr
    intro a b hab
    obtain ⟨x, hx, hTx⟩ := (LinearPMap.mem_graph_iff T).mp hp
    obtain ⟨y, hy, hTy⟩ := (LinearPMap.mem_graph_iff T).mp hab
    change (y : H) = a at hy
    change T y = b at hTy
    change ⟪b, p.1⟫_ℂ - ⟪a, p.2⟫_ℂ = 0
    rw [← hx, ← hTx, ← hy, ← hTy, hsymm y x, sub_self]

/-- **Essential self-adjointness.** -/
theorem isSelfAdjoint_closedOperator (hdense : DenseRange ι)
    (hsymm : ∀ A B, ⟪ι (L A), ι B⟫_ℂ = ⟪ι A, ι (L B)⟫_ℂ)
    (hnonneg : ∀ A, 0 ≤ (⟪ι A, ι (L A)⟫_ℂ).re)
    (hgrowth : ∀ A, ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ n : ℕ,
      ‖ι ((L ^ n) A)‖ ≤ C ^ (n + 1) * (n + k).factorial) :
    IsSelfAdjoint (closedOperator ι L) := by
  let S : Submodule ℂ (H × H) :=
    Submodule.span ℂ (Set.range fun A : 𝓥 => (ι A, ι (L A)))
  have hgraph : (closedOperator ι L).graph = S.topologicalClosure :=
    closedOperator_graph hdense hsymm
  have hmem (A : 𝓥) : (ι A, ι (L A)) ∈ (closedOperator ι L).graph := by
    rw [hgraph]
    change (ι A, ι (L A)) ∈ (S.topologicalClosure : Set (H × H))
    rw [Submodule.topologicalClosure_coe]
    apply subset_closure
    exact Submodule.subset_span ⟨A, rfl⟩
  have hι : Dense (Set.range ι) := hdense
  have hdom : Dense ((closedOperator ι L).domain : Set H) := by
    apply hι.mono
    rintro _ ⟨A, rfl⟩
    obtain ⟨x, hx, _⟩ :=
      (LinearPMap.mem_graph_iff (closedOperator ι L)).mp (hmem A)
    have hx' : (x : H) = ι A := hx
    rw [← hx']
    exact x.property
  have hclosed : IsClosed ((closedOperator ι L).graph : Set (H × H)) := by
    rw [hgraph, Submodule.topologicalClosure_coe]
    exact isClosed_closure
  apply isSelfAdjoint_of_dense_range (closedOperator ι L) hdom hclosed
    (closedOperator_symmetric hdense hsymm)
  · apply hι.mono
    rintro _ ⟨A, rfl⟩
    obtain ⟨μ, hμ, _⟩ := exists_spectralMeasure hdense hsymm hnonneg hgrowth A
    obtain ⟨φ, hφ, _⟩ := hμ.2 (-Complex.I) (by simp)
    refine ⟨φ, ?_⟩
    simpa only [neg_smul, sub_neg_eq_add] using hφ
  · apply hι.mono
    rintro _ ⟨A, rfl⟩
    obtain ⟨μ, hμ, _⟩ := exists_spectralMeasure hdense hsymm hnonneg hgrowth A
    obtain ⟨φ, hφ, _⟩ := hμ.2 Complex.I (by simp)
    exact ⟨φ, hφ⟩

/-- The solution of the resolvent equation of a symmetric operator is unique. -/
theorem resolvent_unique (T : H →ₗ.[ℂ] H)
    (hsymm : ∀ x y : T.domain, ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ) {z : ℂ} (hz : z.im ≠ 0)
    {x y : T.domain} (hxy : T x - z • (x : H) = T y - z • (y : H)) : x = y := by
  have heq : T x - T y = z • ((x : H) - (y : H)) := by
    rw [smul_sub]
    calc
      T x - T y =
          (T x - z • (x : H)) - (T y - z • (y : H)) +
            (z • (x : H) - z • (y : H)) := by
              abel
      _ = z • (x : H) - z • (y : H) := by
            rw [hxy]
            abel
  have hs :
      ⟪T x - T y, (x : H) - (y : H)⟫_ℂ =
        ⟪(x : H) - (y : H), T x - T y⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right]
    rw [hsymm x x, hsymm x y, hsymm y x, hsymm y y] <;> abel
  have hself :
      ⟪(x : H) - (y : H), (x : H) - (y : H)⟫_ℂ =
        ((‖(x : H) - (y : H)‖ ^ 2 : ℝ) : ℂ) :=
    inner_self_real_sq_closedOperator _
  rw [heq, inner_smul_left, inner_smul_right, hself] at hs
  have him := congrArg Complex.im hs
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_im, mul_zero, zero_add] at him
  have hprod : z.im * ‖(x : H) - (y : H)‖ ^ 2 = 0 := by
    nlinarith only [him]
  have hnormsq : ‖(x : H) - (y : H)‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hz
  have hnorm : ‖(x : H) - (y : H)‖ = 0 := by
    nlinarith only [hnormsq, norm_nonneg ((x : H) - (y : H))]
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm))

/-- The spectral measure is unique. -/
theorem IsResolventMeasure.unique {T : H →ₗ.[ℂ] H}
    (hsymm : ∀ x y : T.domain, ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ) {ψ : H} {μ ν : Measure ℝ}
    (hμ : IsResolventMeasure T ψ μ) (hν : IsResolventMeasure T ψ ν) : μ = ν := by
  letI : IsFiniteMeasure μ := hμ.1
  letI : IsFiniteMeasure ν := hν.1
  apply measure_eq_of_resolvent
  intro z hz
  obtain ⟨x, hx, hμx⟩ := hμ.2 z hz
  obtain ⟨y, hy, hνy⟩ := hν.2 z hz
  have hxy : x = y := resolvent_unique T hsymm hz (hx.trans hy.symm)
  calc
    (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) = ⟪ψ, (x : H)⟫_ℂ := hμx.symm
    _ = ⟪ψ, (y : H)⟫_ℂ := by rw [hxy]
    _ = ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂ν := hνy

end HoneycombXXZ
