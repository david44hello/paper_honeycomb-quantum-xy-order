-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripDefs

/-!
# Sequentially prepared states of a strip

The functional `StripData.expect` is given by a positive semidefinite density matrix that depends
linearly on the state of the first virtual bond. Sites before and after the support of an operator
can be left out. The transfer maps contract the trace norm, and the state of the virtual bond stays
close to the reference state.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exists_factor {𝕜 : Type*} [RCLike 𝕜] {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    ∃ C : Matrix n n 𝕜, M = Cᴴ * C :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg

/-- The expectation of `Cᴴ C` in a positive semidefinite density matrix is nonnegative. -/
theorem trace_mul_star_mul_self_nonneg {R : Matrix n n ℂ} (hR : R.PosSemidef) (C : Matrix n n ℂ) :
    0 ≤ (R * (Cᴴ * C)).trace := by
  have h : (R * (Cᴴ * C)).trace = (C * R * Cᴴ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h]
  exact (hR.mul_mul_conjTranspose_same C).trace_nonneg

/-- A Hermitian matrix with square `1/16` has expectation values at most `1/4`. -/
theorem abs_trace_mul_le {R A : Matrix n n ℂ} (hR : R.PosSemidef) (hA : Aᴴ = A)
    (hA2 : A * A = (1 / 16 : ℂ) • 1) : |(R * A).trace.re| ≤ R.trace.re / 4 := by
  have key : ∀ c : ℝ, c = 1 ∨ c = -1 → 0 ≤ R.trace.re / 4 + c * (R * A).trace.re := by
    intro c hc
    let P : Matrix n n ℂ := (1 / 4 : ℂ) • 1 + (c : ℂ) • A
    have hPh : Pᴴ = P := by
      simp [P, hA]
    have hc2 : (c : ℂ) * c = 1 := by
      rcases hc with rfl | rfl <;> norm_num
    have hPP : Pᴴ * P = (1 / 2 : ℂ) • P := by
      rw [hPh]
      simp only [P, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
        smul_smul, hA2, smul_add]
      rw [← mul_assoc (c : ℂ) c, hc2]
      module
    have h := trace_mul_star_mul_self_nonneg hR P
    rw [hPP, Matrix.mul_smul, Matrix.trace_smul] at h
    have h1 := (Complex.nonneg_iff.mp h).1
    have h2 : (R * P).trace = (1 / 4 : ℂ) * R.trace + (c : ℂ) * (R * A).trace := by
      simp [P, mul_add, Matrix.trace_add, Matrix.trace_smul]
    rw [h2] at h1
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im] at h1
    norm_num at h1
    linarith
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith

/-- `M` is a difference of positive semidefinite matrices with total trace at most `t`. -/
def TraceClose {n : Type*} [Fintype n] (M : Matrix n n ℂ) (t : ℝ) : Prop :=
  ∃ P N : Matrix n n ℂ, P.PosSemidef ∧ N.PosSemidef ∧ M = P - N ∧ P.trace.re + N.trace.re ≤ t

omit [DecidableEq n] in
theorem TraceClose.zero : TraceClose (0 : Matrix n n ℂ) 0 :=
  ⟨0, 0, .zero, .zero, by simp, by simp⟩

omit [DecidableEq n] in
theorem TraceClose.add {M M' : Matrix n n ℂ} {t t' : ℝ} (h : TraceClose M t)
    (h' : TraceClose M' t') : TraceClose (M + M') (t + t') := by
  obtain ⟨P, N, hP, hN, rfl, ht⟩ := h
  obtain ⟨P', N', hP', hN', rfl, ht'⟩ := h'
  refine ⟨P + P', N + N', hP.add hP', hN.add hN', by abel, ?_⟩
  simp only [Matrix.trace_add, Complex.add_re]
  linarith

omit [DecidableEq n] in
/-- A difference of positive semidefinite matrices is close to zero up to its trace norm. -/
theorem traceClose_of_traceNorm {M P N : Matrix n n ℂ} (hP : P.PosSemidef) (hN : N.PosSemidef)
    (hM : M = P - N) {η : ℝ} (hη : 0 < η) : TraceClose M (traceNorm M + η) := by
  have hne : {t : ℝ | ∃ P N : Matrix n n ℂ, P.PosSemidef ∧ N.PosSemidef ∧ M = P - N ∧
      t = P.trace.re + N.trace.re}.Nonempty := ⟨_, P, N, hP, hN, hM, rfl⟩
  obtain ⟨t, ⟨P', N', hP', hN', hM', rfl⟩, ht⟩ :=
    exists_lt_of_csInf_lt hne (show sInf _ < traceNorm M + η by unfold traceNorm; linarith)
  exact ⟨P', N', hP', hN', hM', ht.le⟩

omit [DecidableEq n] in
theorem traceNorm_nonneg (M : Matrix n n ℂ) : 0 ≤ traceNorm M := by
  apply Real.sInf_nonneg
  rintro t ⟨P, N, hP, hN, -, rfl⟩
  exact add_nonneg (Complex.nonneg_iff.mp hP.trace_nonneg).1
    (Complex.nonneg_iff.mp hN.trace_nonneg).1

end Matrices

namespace StripData

variable {W : ℕ} (S : StripData W)

theorem referenceState_posSemidef (i : Fin (2 * W)) : (S.referenceState i).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun x => ?_
  exact Complex.zero_le_real.mpr (S.reference_nonneg i x)

theorem referenceState_trace (i : Fin (2 * W)) : (S.referenceState i).trace = 1 := by
  rw [referenceState, Matrix.trace_diagonal]
  exact_mod_cast S.reference_sum i

theorem transferDefect_nonneg : 0 ≤ S.transferDefect :=
  Finset.sum_nonneg fun _ _ => traceNorm_nonneg _

/-- The defect matrix `Dᵢ = 1 - aᵢ Vᵢᵀ Vᵢ` is positive semidefinite. -/
theorem defectMatrix_posSemidef (i : Fin (2 * W)) :
    (1 - (1 / (1 + S.defect i)) • ((S.tensor i)ᵀ * S.tensor i) :
      Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℝ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul]
  · have hb := S.defect_nonneg i
    have h := (abs_le.mp (S.gram_le i x)).2
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hpos : 0 < 1 + S.defect i := by linarith
    rw [one_div, sub_nonneg, inv_mul_le_iff₀ hpos]
    linarith

/-- The projection onto the reset vector. -/
def resetMatrix (i : Fin (2 * W)) :
    Matrix (Bool × Fin (S.dim (nextSite i))) (Bool × Fin (S.dim (nextSite i))) ℂ :=
  Matrix.of fun p q => if p.1 = false ∧ q.1 = false then
    ((S.reset i p.2 * S.reset i q.2 : ℝ) : ℂ) else 0

theorem resetMatrix_apply (i : Fin (2 * W)) (p q : Bool × Fin (S.dim (nextSite i))) :
    S.resetMatrix i p q = if p.1 = false ∧ q.1 = false then
      ((S.reset i p.2 * S.reset i q.2 : ℝ) : ℂ) else 0 := rfl

/-- The tensor as a complex matrix. -/
def tensorC (i : Fin (2 * W)) : Matrix (Bool × Fin (S.dim (nextSite i))) (Fin (S.dim i)) ℂ :=
  (S.tensor i).map Complex.ofReal

theorem prepare_eq (i : Fin (2 * W)) (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) :
    S.prepare i ρ = ((1 / (1 + S.defect i) : ℝ) : ℂ) • (S.tensorC i * ρ * (S.tensorC i)ᵀ) +
      ((1 - ((1 / (1 + S.defect i) : ℝ) : ℂ) • ((S.tensorC i)ᵀ * S.tensorC i)) * ρ).trace •
        S.resetMatrix i := rfl

/-- The preparation channel in Kraus form. -/
theorem exists_prepare_kraus (i : Fin (2 * W)) :
    ∃ K : Option (Fin (S.dim i)) → Matrix (Bool × Fin (S.dim (nextSite i))) (Fin (S.dim i)) ℂ,
      ∀ ρ, S.prepare i ρ = ∑ k, K k * ρ * (K k)ᴴ := by
  obtain ⟨C, hC⟩ := exists_factor (S.defectMatrix_posSemidef i)
  have hb := S.defect_nonneg i
  set a : ℝ := 1 / (1 + S.defect i) with ha
  have ha0 : 0 ≤ a := by positivity
  have hVapp : ∀ p x, S.tensorC i p x = (S.tensor i p x : ℂ) := fun _ _ => rfl
  set V := S.tensorC i with hV
  let K : Option (Fin (S.dim i)) → Matrix (Bool × Fin (S.dim (nextSite i))) (Fin (S.dim i)) ℂ :=
    fun k => k.elim ((Real.sqrt a : ℂ) • V)
      fun j => Matrix.of fun p x => if p.1 = false then ((S.reset i p.2 * C j x : ℝ) : ℂ) else 0
  have hKs : ∀ j p x, K (some j) p x =
      if p.1 = false then ((S.reset i p.2 * C j x : ℝ) : ℂ) else 0 := fun _ _ _ => rfl
  refine ⟨K, fun ρ => ?_⟩
  have hVh : Vᴴ = Vᵀ := by
    ext x p
    simp [hVapp, Matrix.conjTranspose_apply]
  have hD : (1 - (a : ℂ) • (Vᵀ * V) : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) =
      (C.map Complex.ofReal)ᴴ * C.map Complex.ofReal := by
    have h := congrArg (fun M : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℝ => M.map Complex.ofReal) hC
    have e1 : (1 - a • ((S.tensor i)ᵀ * S.tensor i)).map Complex.ofReal =
        (1 - (a : ℂ) • (Vᵀ * V) : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) := by
      ext x y
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, hVapp, smul_eq_mul, Matrix.one_apply]
      push_cast
      split_ifs <;> simp
    have e2 : (Cᴴ * C).map Complex.ofReal =
        (C.map Complex.ofReal)ᴴ * C.map Complex.ofReal := by
      ext x y
      simp [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← e1, ← e2]
    exact h
  rw [Fintype.sum_option]
  have h0 : K none * ρ * (K none)ᴴ = (a : ℂ) • (V * ρ * Vᵀ) := by
    simp only [K, Option.elim]
    rw [Matrix.conjTranspose_smul, hVh, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha0]
  have h1 : ∑ j, K (some j) * ρ * (K (some j))ᴴ =
      ((1 - (a : ℂ) • (Vᵀ * V)) * ρ).trace • S.resetMatrix i := by
    rw [hD]
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, resetMatrix_apply]
    by_cases hp : p.1 = false
    · by_cases hq : q.1 = false
      · rw [ite_eq_left ⟨hp, hq⟩]
        have e : ∀ j, (K (some j) * ρ * (K (some j))ᴴ) p q =
            (∑ y, ∑ x, (C j x : ℂ) * ρ x y * (C j y : ℂ)) *
              ((S.reset i p.2 * S.reset i q.2 : ℝ) : ℂ) := by
          intro j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hKs, hp, hq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          simp only [ite_true, Complex.star_def, Complex.conj_ofReal]
          push_cast
          ring
        rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_mul]
        congr 1
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      · have e : ∀ j, (K (some j) * ρ * (K (some j))ᴴ) p q = 0 := by
          intro j
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hKs, hq]
        rw [Finset.sum_congr rfl fun j _ => e j, ite_eq_right fun h => hq h.2,
          Finset.sum_const_zero, mul_zero]
    · have e : ∀ j, (K (some j) * ρ * (K (some j))ᴴ) p q = 0 := by
        intro j
        simp [Matrix.mul_apply, hKs, hp]
      rw [Finset.sum_congr rfl fun j _ => e j, ite_eq_right fun h => hp h.1,
        Finset.sum_const_zero, mul_zero]
  rw [h0, h1, prepare_eq]

/-- The preparation channel preserves the trace. -/
theorem prepare_trace (i : Fin (2 * W)) (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) :
    (S.prepare i ρ).trace = ρ.trace := by
  have hr : (S.resetMatrix i).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      resetMatrix_apply]
    simp only [Bool.true_eq_false, false_and, ite_false, Finset.sum_const_zero, zero_add, and_self,
      ite_true]
    have h := S.reset_unit i
    rw [dotProduct] at h
    exact_mod_cast h
  rw [prepare_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hr, Matrix.sub_mul,
    Matrix.one_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
    show (S.tensorC i * ρ * (S.tensorC i)ᵀ).trace = ((S.tensorC i)ᵀ * S.tensorC i * ρ).trace by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]]
  simp only [smul_eq_mul]
  ring

/-- The blocks of an operator with respect to the first spin. -/
def consBlock {n : ℕ} (A : Op (Fin (n + 1))) (s t : Bool) : Op (Fin n) :=
  Matrix.of fun u v => A (Fin.cons s u) (Fin.cons t v)

/-- The blocks of the prepared matrix with respect to the spin. -/
def spinBlock (i : Fin (2 * W)) (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) (s t : Bool) :
    Matrix (Fin (S.dim (nextSite i))) (Fin (S.dim (nextSite i))) ℂ :=
  Matrix.of fun x y => S.prepare i ρ (s, x) (t, y)

theorem expect_succ (n : ℕ) (i : Fin (2 * W)) (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ)
    (A : Op (Fin (n + 1))) : S.expect (n + 1) i ρ A =
      ∑ s : Bool, ∑ t : Bool, S.expect n (nextSite i) (S.spinBlock i ρ s t) (consBlock A t s) := rfl

theorem expect_zero_sites (i : Fin (2 * W)) (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ)
    (A : Op (Fin 0)) : S.expect 0 i ρ A = ρ.trace * A Fin.elim0 Fin.elim0 := rfl


theorem sum_cons {n : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin (n + 1) → Bool) → M) :
    ∑ w, f w = ∑ s : Bool, ∑ u : Fin n → Bool, f (Fin.cons s u) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp f, Fintype.sum_prod_type]
  rfl

/-- The functional `expect` in Kraus form. -/
theorem exists_expect_kraus (n : ℕ) : ∀ i : Fin (2 * W), ∃ (κ : Type) (_ : Fintype κ)
    (K : κ → Matrix (Fin n → Bool) (Fin (S.dim i)) ℂ), ∀ ρ A,
      S.expect n i ρ A = ∑ k, (K k * ρ * (K k)ᴴ * A).trace := by
  induction n with
  | zero =>
    intro i
    refine ⟨Fin (S.dim i), inferInstance, fun x => Matrix.of fun _ y => if x = y then 1 else 0,
      fun ρ A => ?_⟩
    have hA : ∀ u v : Fin 0 → Bool, A u v = A Fin.elim0 Fin.elim0 := fun u v => by
      rw [Subsingleton.elim u Fin.elim0, Subsingleton.elim v Fin.elim0]
    simp only [expect_zero_sites, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul, hA]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  | succ n ih =>
    intro i
    obtain ⟨κ, _, K', hK'⟩ := ih (nextSite i)
    obtain ⟨K, hK⟩ := S.exists_prepare_kraus i
    let B : Option (Fin (S.dim i)) → Bool → Matrix (Fin (S.dim (nextSite i))) (Fin (S.dim i)) ℂ :=
      fun k s y x => K k (s, y) x
    refine ⟨Option (Fin (S.dim i)) × κ, inferInstance,
      fun p => Matrix.of fun w x => (K' p.2 * B p.1 (w 0)) (Fin.tail w) x, fun ρ A => ?_⟩
    have hP : ∀ s t, S.spinBlock i ρ s t = ∑ k, B k s * ρ * (B k t)ᴴ := by
      intro s t
      ext x y
      rw [spinBlock, Matrix.of_apply, hK, Matrix.sum_apply, Matrix.sum_apply]
      rfl
    have hstep : ∀ (k : Option (Fin (S.dim i))) (l : κ),
        ((Matrix.of fun (w : Fin (n + 1) → Bool) x => (K' l * B k (w 0)) (Fin.tail w) x) * ρ *
          (Matrix.of fun (w : Fin (n + 1) → Bool) x => (K' l * B k (w 0)) (Fin.tail w) x)ᴴ * A).trace =
        ∑ s : Bool, ∑ t : Bool, (K' l * (B k s * ρ * (B k t)ᴴ) * (K' l)ᴴ *
          consBlock A t s).trace := by
      intro k l
      have hentry : ∀ (s t : Bool) (u v : Fin n → Bool),
          ((Matrix.of fun (w : Fin (n + 1) → Bool) x => (K' l * B k (w 0)) (Fin.tail w) x) * ρ *
          (Matrix.of fun (w : Fin (n + 1) → Bool) x => (K' l * B k (w 0)) (Fin.tail w) x)ᴴ)
            (Fin.cons s u) (Fin.cons t v) = (K' l * (B k s * ρ * (B k t)ᴴ) * (K' l)ᴴ) u v := by
        intro s t u v
        have e : K' l * (B k s * ρ * (B k t)ᴴ) * (K' l)ᴴ =
            K' l * B k s * ρ * (K' l * B k t)ᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        rw [e]
        rfl
      have htr : ∀ {m : ℕ} (M N : Op (Fin m)), (M * N).trace = ∑ u, ∑ v, M u v * N v u :=
        fun M N => rfl
      rw [htr, sum_cons]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [htr _ (consBlock A _ s)]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [sum_cons]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ => ?_
      exact congrArg (· * A (Fin.cons t v) (Fin.cons s u)) (hentry s t u v)
    simp only [expect_succ, hP, hK', Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    rw [Fintype.sum_prod_type]
    calc _ = ∑ s : Bool, ∑ t : Bool, ∑ k, ∑ l, (K' l * (B k s * ρ * (B k t)ᴴ) * (K' l)ᴴ *
          consBlock A t s).trace :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ s : Bool, ∑ t : Bool, (K' l * (B k s * ρ * (B k t)ᴴ) * (K' l)ᴴ *
          consBlock A t s).trace := by
          simp only [Fintype.sum_bool, ← Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => (hstep k l).symm

/-- The density matrix of `n` sequentially prepared spins, linear in the state of the first bond. -/
theorem exists_density (n : ℕ) (i : Fin (2 * W)) :
    ∃ R : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ →ₗ[ℂ] Op (Fin n),
      (∀ ρ, ρ.PosSemidef → (R ρ).PosSemidef) ∧ ∀ ρ A, S.expect n i ρ A = (R ρ * A).trace := by
  obtain ⟨κ, _, K, hK⟩ := S.exists_expect_kraus n i
  refine ⟨{ toFun := fun ρ => ∑ k, K k * ρ * (K k)ᴴ
            map_add' := fun ρ σ => by
              simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
            map_smul' := fun c ρ => by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply] },
    fun ρ hρ => ?_, fun ρ A => ?_⟩
  · exact Matrix.posSemidef_sum _ fun k _ => hρ.mul_mul_conjTranspose_same (K k)
  · rw [hK]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Matrix.trace_sum]

/-- The density matrix of `n` sequentially prepared spins. -/
def density (n : ℕ) (i : Fin (2 * W)) :
    Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ →ₗ[ℂ] Op (Fin n) := (S.exists_density n i).choose

theorem density_posSemidef (n : ℕ) (i : Fin (2 * W)) {ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ}
    (hρ : ρ.PosSemidef) : (S.density n i ρ).PosSemidef := (S.exists_density n i).choose_spec.1 ρ hρ

theorem expect_eq_trace (n : ℕ) (i : Fin (2 * W)) (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ)
    (A : Op (Fin n)) : S.expect n i ρ A = (S.density n i ρ * A).trace :=
  (S.exists_density n i).choose_spec.2 ρ A

theorem expect_add_left (n : ℕ) (i : Fin (2 * W))
    (ρ σ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) (A : Op (Fin n)) :
    S.expect n i (ρ + σ) A = S.expect n i ρ A + S.expect n i σ A := by
  simp only [expect_eq_trace, map_add, Matrix.add_mul, Matrix.trace_add]

theorem expect_zero_right (n : ℕ) (i : Fin (2 * W))
    (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) : S.expect n i ρ 0 = 0 := by
  simp only [expect_eq_trace, Matrix.mul_zero, Matrix.trace_zero]

/-- The total weight of the prepared spins is the trace of the first bond state. -/
theorem expect_one (n : ℕ) : ∀ (i : Fin (2 * W)) (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ),
    S.expect n i ρ 1 = ρ.trace := by
  induction n with
  | zero => intro i ρ; simp [expect]
  | succ n ih =>
    intro i ρ
    have hne : ∀ s t : Bool, s ≠ t → consBlock (1 : Op (Fin (n + 1))) t s = 0 := by
      intro s t hst
      ext u v
      exact Matrix.one_apply_ne fun h => hst ((congrFun h 0).symm)
    have heq : ∀ s : Bool, consBlock (1 : Op (Fin (n + 1))) s s = 1 := by
      intro s
      ext u v
      rw [consBlock, Matrix.of_apply]
      by_cases h : u = v
      · rw [h, Matrix.one_apply_eq, Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne fun h' => h (Fin.cons_right_injective _ h')]
    rw [expect_succ]
    simp only [Fintype.sum_bool]
    rw [hne true false (by decide), hne false true (by decide), heq, heq, expect_zero_right,
      expect_zero_right, ih, ih, ← S.prepare_trace i ρ]
    simp [Matrix.trace, Fintype.sum_prod_type, spinBlock]

theorem density_trace (n : ℕ) (i : Fin (2 * W)) (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) :
    (S.density n i ρ).trace = ρ.trace := by
  rw [← S.expect_one n i ρ, expect_eq_trace, Matrix.mul_one]

/-- The transfer map in blocks of the preparation channel. -/
theorem transfer_eq (i : Fin (2 * W)) (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) :
    S.transfer i ρ = S.spinBlock i ρ true true + S.spinBlock i ρ false false := by
  ext x y
  simp [transfer, spinBlock]

theorem transfer_trace (i : Fin (2 * W)) (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) :
    (S.transfer i ρ).trace = ρ.trace := by
  rw [← S.prepare_trace i ρ]
  simp [Matrix.trace, transfer, Fintype.sum_prod_type, Finset.sum_add_distrib]

/-- The transfer map preserves positivity and is linear. -/
theorem exists_transfer_linear (i : Fin (2 * W)) :
    ∃ T : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ →ₗ[ℂ]
      Matrix (Fin (S.dim (nextSite i))) (Fin (S.dim (nextSite i))) ℂ,
      (∀ ρ, ρ.PosSemidef → (T ρ).PosSemidef) ∧ ∀ ρ, S.transfer i ρ = T ρ := by
  obtain ⟨K, hK⟩ := S.exists_prepare_kraus i
  let B : Bool → Option (Fin (S.dim i)) → Matrix (Fin (S.dim (nextSite i))) (Fin (S.dim i)) ℂ :=
    fun s k y x => K k (s, y) x
  refine ⟨{ toFun := fun ρ => ∑ s, ∑ k, B s k * ρ * (B s k)ᴴ
            map_add' := fun ρ σ => by
              simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
            map_smul' := fun c ρ => by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply] },
    fun ρ hρ => ?_, fun ρ => ?_⟩
  · exact Matrix.posSemidef_sum _ fun s _ => Matrix.posSemidef_sum _ fun k _ =>
      hρ.mul_mul_conjTranspose_same (B s k)
  · ext x y
    simp only [transfer, hK, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
    rfl

/-- The state of the virtual bond after `k` more sites. -/
def iterTransfer : (k : ℕ) → (i : Fin (2 * W)) → Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ →
    Matrix (Fin (S.dim (nextSite^[k] i))) (Fin (S.dim (nextSite^[k] i))) ℂ
  | 0, _, ρ => ρ
  | k + 1, i, ρ => iterTransfer k (nextSite i) (S.transfer i ρ)

theorem exists_iterTransfer_linear (k : ℕ) : ∀ i : Fin (2 * W),
    ∃ T : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ →ₗ[ℂ]
      Matrix (Fin (S.dim (nextSite^[k] i))) (Fin (S.dim (nextSite^[k] i))) ℂ,
      (∀ ρ, ρ.PosSemidef → (T ρ).PosSemidef) ∧ ∀ ρ, S.iterTransfer k i ρ = T ρ := by
  induction k with
  | zero => exact fun i => ⟨LinearMap.id, fun _ h => h, fun _ => rfl⟩
  | succ k ih =>
    intro i
    obtain ⟨T, hT, hT'⟩ := ih (nextSite i)
    obtain ⟨T₁, hT₁, hT₁'⟩ := S.exists_transfer_linear i
    refine ⟨T ∘ₗ T₁, fun ρ hρ => hT _ (hT₁ _ hρ), fun ρ => ?_⟩
    show S.iterTransfer k (nextSite i) (S.transfer i ρ) = T (T₁ ρ)
    rw [← hT₁', ← hT']

theorem iterTransfer_trace (k : ℕ) : ∀ (i : Fin (2 * W))
    (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ), (S.iterTransfer k i ρ).trace = ρ.trace := by
  induction k with
  | zero => exact fun i ρ => rfl
  | succ k ih => exact fun i ρ => (ih _ _).trans (S.transfer_trace i ρ)

theorem iterTransfer_posSemidef (k : ℕ) (i : Fin (2 * W))
    {ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ} (hρ : ρ.PosSemidef) :
    (S.iterTransfer k i ρ).PosSemidef := by
  obtain ⟨T, hT, hT'⟩ := S.exists_iterTransfer_linear k i
  rw [hT']
  exact hT ρ hρ

/-- The transfer maps do not increase the distance of two bond states. -/
theorem traceClose_iterTransfer (k : ℕ) (i : Fin (2 * W))
    {ρ σ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ} {t : ℝ} (h : TraceClose (ρ - σ) t) :
    TraceClose (S.iterTransfer k i ρ - S.iterTransfer k i σ) t := by
  obtain ⟨T, hT, hT'⟩ := S.exists_iterTransfer_linear k i
  obtain ⟨P, N, hP, hN, hPN, ht⟩ := h
  refine ⟨T P, T N, hT P hP, hT N hN, ?_, ?_⟩
  · rw [hT', hT', ← map_sub, ← map_sub, hPN]
  · rwa [← hT', ← hT', S.iterTransfer_trace, S.iterTransfer_trace]

/-- The defect of one transfer step. -/
def stepDefect (i : Fin (2 * W)) : ℝ :=
  traceNorm (S.transfer i (S.referenceState i) - S.referenceState (nextSite i))

/-- **Telescoping.** After `k` steps the bond state differs from the reference state by at most the
sum of the defects of these steps. -/
theorem traceClose_iterTransfer_reference {η : ℝ} (hη : 0 < η) (k : ℕ) : ∀ i : Fin (2 * W),
    TraceClose (S.iterTransfer k i (S.referenceState i) - S.referenceState (nextSite^[k] i))
      (∑ l ∈ Finset.range k, (S.stepDefect (nextSite^[l] i) + η)) := by
  induction k with
  | zero =>
    intro i
    show TraceClose (S.referenceState i - S.referenceState i) _
    rw [sub_self, Finset.sum_range_zero]
    exact TraceClose.zero
  | succ k ih =>
    intro i
    obtain ⟨T, hT, hT'⟩ := S.exists_transfer_linear i
    have hstep : TraceClose (S.transfer i (S.referenceState i) - S.referenceState (nextSite i))
        (S.stepDefect i + η) := by
      refine traceClose_of_traceNorm ?_ (S.referenceState_posSemidef (nextSite i)) rfl hη
      rw [hT']
      exact hT _ (S.referenceState_posSemidef i)
    have h := (S.traceClose_iterTransfer k (nextSite i) hstep).add (ih (nextSite i))
    rw [sub_add_sub_cancel] at h
    rw [Finset.sum_range_succ' (fun l => S.stepDefect (nextSite^[l] i) + η) k,
      add_comm (Finset.sum _ _)]
    exact h

/-- The state after the sites of an operator is irrelevant. -/
theorem expect_embed_castLE (m : ℕ) : ∀ (N : ℕ) (h : m ≤ N) (i : Fin (2 * W))
    (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) (A : Op (Fin m)),
    S.expect N i ρ (embed (Fin.castLE h) A) = S.expect m i ρ A := by
  induction m with
  | zero =>
    intro N h i ρ A
    have hA : embed (Fin.castLE h) A = A Fin.elim0 Fin.elim0 • (1 : Op (Fin N)) := by
      have : A = A Fin.elim0 Fin.elim0 • (1 : Op (Fin 0)) := by
        ext u v
        rw [Subsingleton.elim u Fin.elim0, Subsingleton.elim v Fin.elim0]
        simp
      conv_lhs => rw [this, embed_smul, embed_one]
    rw [hA, expect_eq_trace, Matrix.mul_smul, Matrix.trace_smul, ← expect_eq_trace, expect_one]
    simp only [expect, smul_eq_mul]
    ring
  | succ m ih =>
    intro N h i ρ A
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h' : m ≤ N := by omega
    have key : ∀ s t : Bool, consBlock (embed (Fin.castLE h) A) t s =
        embed (Fin.castLE h') (consBlock A t s) := by
      intro s t
      ext u v
      rw [consBlock, Matrix.of_apply]
      have hcomp : ∀ (b : Bool) (w : Fin N → Bool),
          (Fin.cons b w : Fin (N + 1) → Bool) ∘ Fin.castLE h = Fin.cons b (w ∘ Fin.castLE h') := by
        intro b w
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · rfl
        · rfl
      by_cases hc : ∀ x, x ∉ Set.range (Fin.castLE h') → u x = v x
      · rw [embed_apply_of _ _ hc, embed_apply_of, hcomp, hcomp]
        · rfl
        intro x hx
        refine Fin.cases (fun hx => absurd ⟨0, rfl⟩ hx) (fun x hx => ?_) x hx
        exact hc x fun ⟨y, hy⟩ => hx ⟨y.succ, by rw [← hy]; rfl⟩
      · rw [embed_apply_of_not _ _ hc, embed_apply_of_not]
        intro hc'
        refine hc fun x hx => hc' x.succ ?_
        rintro ⟨y, hy⟩
        refine Fin.cases (fun hy => ?_) (fun y hy => ?_) y hy
        · exact absurd (congrArg Fin.val hy) (by simp)
        · exact hx ⟨y, Fin.succ_injective _ hy⟩
    simp only [expect_succ, key, ih N h']

/-- **Marginals.** The expectation of an operator on the sites `k, .., k + m - 1` starts with the
bond state before site `k`. -/
theorem expect_embed_shift (m k : ℕ) : ∀ (N : ℕ) (_ : k + m ≤ N) (i : Fin (2 * W))
    (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) (f : Fin m → Fin N)
    (_ : ∀ j, (f j : ℕ) = k + j) (A : Op (Fin m)),
    S.expect N i ρ (embed f A) = S.expect m (nextSite^[k] i) (S.iterTransfer k i ρ) A := by
  induction k with
  | zero =>
    intro N h i ρ f hf A
    have : f = Fin.castLE (by omega) := by
      funext j
      exact Fin.ext (by rw [hf j]; simp)
    rw [this, expect_embed_castLE]
    rfl
  | succ k ih =>
    intro N h i ρ f hf A
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    let g : Fin m → Fin N := fun j => ⟨k + j, by omega⟩
    have hfg : ∀ j, f j = (g j).succ := fun j => Fin.ext (by
      rw [hf j, Fin.val_succ]
      simp only [g]
      omega)
    have hne : ∀ s t : Bool, s ≠ t →
        consBlock (embed f A) t s = 0 := by
      intro s t hst
      ext u v
      refine embed_apply_of_not _ _ fun hc => ?_
      have := hc 0 (by rintro ⟨j, hj⟩; rw [hfg j] at hj; exact Fin.succ_ne_zero _ hj)
      exact hst this.symm
    have heq : ∀ s : Bool,
        consBlock (embed f A) s s = embed g A := by
      intro s
      ext u v
      rw [consBlock, Matrix.of_apply]
      have hcomp : ∀ w : Fin N → Bool, (Fin.cons s w : Fin (N + 1) → Bool) ∘ f = w ∘ g := by
        intro w
        funext j
        simp [hfg j]
      by_cases hc : ∀ x, x ∉ Set.range g → u x = v x
      · rw [embed_apply_of _ _ hc, embed_apply_of, hcomp, hcomp]
        intro x hx
        refine Fin.cases (fun _ => rfl) (fun x hx => ?_) x hx
        exact hc x fun ⟨y, hy⟩ => hx ⟨y, by rw [hfg y, hy]⟩
      · rw [embed_apply_of_not _ _ hc, embed_apply_of_not]
        intro hc'
        refine hc fun x hx => hc' x.succ ?_
        rintro ⟨y, hy⟩
        rw [hfg y] at hy
        exact hx ⟨y, Fin.succ_injective _ hy⟩
    rw [expect_succ]
    simp only [Fintype.sum_bool]
    rw [hne true false (by decide), hne false true (by decide), heq, heq, expect_zero_right,
      expect_zero_right, add_zero, zero_add, ← expect_add_left, ← S.transfer_eq,
      ih N (by omega) (nextSite i) _ g (fun j => rfl) A]
    rfl

end StripData

end HoneycombXXZ
