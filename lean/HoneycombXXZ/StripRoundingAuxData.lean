-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripRoundingAuxContract

/-!
# The exact strip data that belong to integer data: Gram bound, gate, transfer defect
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

namespace Rounding

variable {m n : Type*} [Fintype m] [Fintype n]

theorem frob_toR (M : Matrix m n ℤ) : frob (toR M) = Real.sqrt (squareSum M) / 2 ^ 58 := by
  have h : ∑ i, ∑ j, toR M i j ^ 2 = (squareSum M : ℝ) / (2 ^ 58) ^ 2 := by
    simp only [toR, squareSum, div_pow]
    push_cast
    simp only [Finset.sum_div]
  rw [frob, h, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]

/-! ### The gate -/

section Gate

variable [DecidableEq n] {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω)

include hΩ

theorem len_one_add_mulVec (x : n → ℝ) :
    len ((1 + Ω) *ᵥ x) ^ 2 = len x ^ 2 + len (Ω *ᵥ x) ^ 2 := by
  have h1 : x ⬝ᵥ Ω *ᵥ x = 0 := by
    have h2 : x ⬝ᵥ Ωᵀ *ᵥ x = x ⬝ᵥ Ω *ᵥ x := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    rw [hΩ, neg_mulVec, dotProduct_neg] at h2
    linarith
  rw [len_sq, len_sq, len_sq, add_mulVec, one_mulVec, add_dotProduct, dotProduct_add,
    dotProduct_add, h1, dotProduct_comm (Ω *ᵥ x) x, h1]
  ring

theorem isUnit_one_add : IsUnit (1 + Ω) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  have h1 : (1 + Ω) *ᵥ (x - y) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 hxy
  have h2 := len_one_add_mulVec hΩ (x - y)
  have h0 : len (0 : n → ℝ) = 0 := by simp [len]
  rw [h1, h0] at h2
  have h3 : (x - y) ⬝ᵥ (x - y) = 0 := by
    rw [← len_sq]; nlinarith [sq_nonneg (len (x - y)), sq_nonneg (len (Ω *ᵥ (x - y)))]
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)

/-- `‖(1 + Ω)⁻¹‖ ≤ 1` for a skew matrix `Ω`. -/
theorem opB_inv_one_add : OpB (1 + Ω)⁻¹ 1 := opB_of_len fun y => by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_add hΩ)
  have h1 := len_one_add_mulVec hΩ ((1 + Ω)⁻¹ *ᵥ y)
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec] at h1
  rw [one_mul]
  refine (abs_le_of_sq_le_sq' ?_ (len_nonneg y)).2
  nlinarith [sq_nonneg (len (Ω *ᵥ ((1 + Ω)⁻¹ *ᵥ y)))]

/-- The Cayley matrix of a skew matrix is orthogonal. -/
theorem cayley_orthogonal : ((1 + Ω)⁻¹ * (1 - Ω))ᵀ * ((1 + Ω)⁻¹ * (1 - Ω)) = 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_add hΩ)
  have h1 : (1 + Ω)ᵀ = 1 - Ω := by rw [transpose_add, transpose_one, hΩ]; abel
  have h2 : (1 - Ω)ᵀ = 1 + Ω := by rw [transpose_sub, transpose_one, hΩ]; abel
  have hu' : IsUnit (1 - Ω).det := by rw [← h1, det_transpose]; exact hu
  have h3 : (1 + Ω) * (1 - Ω) = (1 - Ω) * (1 + Ω) := by noncomm_ring
  have h4 : ((1 + Ω)⁻¹)ᵀ = (1 - Ω)⁻¹ := by rw [transpose_nonsing_inv, h1]
  rw [transpose_mul, h2, h4]
  calc (1 + Ω) * (1 - Ω)⁻¹ * ((1 + Ω)⁻¹ * (1 - Ω))
      = (1 + Ω) * ((1 - Ω)⁻¹ * (1 + Ω)⁻¹) * (1 - Ω) := by simp only [Matrix.mul_assoc]
    _ = (1 + Ω) * ((1 - Ω)⁻¹ * (1 + Ω)⁻¹) * (1 - Ω) := rfl
    _ = (1 + Ω) * ((1 + Ω) * (1 - Ω))⁻¹ * (1 - Ω) := by rw [Matrix.mul_inv_rev]
    _ = (1 + Ω) * ((1 - Ω) * (1 + Ω))⁻¹ * (1 - Ω) := by rw [h3]
    _ = (1 + Ω) * ((1 + Ω)⁻¹ * (1 - Ω)⁻¹) * (1 - Ω) := by rw [Matrix.mul_inv_rev]
    _ = ((1 + Ω) * (1 + Ω)⁻¹) * ((1 - Ω)⁻¹ * (1 - Ω)) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]

/-- The error of an approximate Cayley matrix is at most its residual. -/
theorem opB_sub_cayley (Q : Matrix n n ℝ) :
    OpB (Q - (1 + Ω)⁻¹ * (1 - Ω)) (frob ((1 + Ω) * Q - (1 - Ω))) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_add hΩ)
  have h1 : Q - (1 + Ω)⁻¹ * (1 - Ω) = (1 + Ω)⁻¹ * ((1 + Ω) * Q - (1 - Ω)) := by
    rw [Matrix.mul_sub (1 + Ω)⁻¹ ((1 + Ω) * Q) (1 - Ω), ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  rw [h1]
  simpa using (opB_inv_one_add hΩ).mul (opB_frob _) zero_le_one (frob_nonneg _)

end Gate

/-! ### The data of the sites -/

section Data

variable {W : ℕ} (D : StripInput W)

theorem dim_pos (i : Fin (2 * W)) : 0 < D.dim i := by
  by_contra h
  have h1 := D.weight_sum i
  have : IsEmpty (Fin (D.dim i)) := by rw [Nat.eq_zero_of_not_pos h]; exact Fin.isEmpty
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
  norm_num at h1

theorem gramBound_nonneg (i : Fin (2 * W)) : 0 ≤ D.gramBound i := by
  unfold StripInput.gramBound; positivity

/-- The Gram defect is at most `bᵢ`. -/
theorem opB_gram (i : Fin (2 * W)) :
    OpB (toR (D.tensor i false) * (toR (D.tensor i false))ᵀ
      + toR (D.tensor i true) * (toR (D.tensor i true))ᵀ - 1) (D.gramBound i) := by
  set R : Bool → Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℝ := fun s =>
    toR (roundMul (D.tensor i s) (D.tensor i s)ᵀ) - toR (D.tensor i s) * toR (D.tensor i s)ᵀ
    with hR
  have h1 : toR (D.tensor i false) * (toR (D.tensor i false))ᵀ
      + toR (D.tensor i true) * (toR (D.tensor i true))ᵀ - 1
      = toR (D.gramResidual i) - (R false + R true) := by
    have h2 : toR (D.gramResidual i) = toR (roundMul (D.tensor i false) (D.tensor i false)ᵀ)
        + toR (roundMul (D.tensor i true) (D.tensor i true)ᵀ) - 1 := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp only [StripInput.gramResidual, toR, Matrix.sub_apply, Matrix.add_apply,
          diagonal_apply_eq, one_apply_eq]
        push_cast; ring
      · simp only [StripInput.gramResidual, toR, Matrix.sub_apply, Matrix.add_apply,
          diagonal_apply_ne _ hxy, one_apply_ne hxy]
        push_cast; ring
    rw [h2, hR]
    simp only [toR_transpose]
    abel
  have h3 : frob (R false + R true) ≤ D.dim i * (1 / 2 ^ 58) := by
    refine frob_le_of_entry (by positivity) (fun x y => ?_) (by simp) (by simp)
    rw [Matrix.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add (toR_roundMul _ _ x y)
      (toR_roundMul _ _ x y)).trans (le_of_eq (by ring)))
  rw [h1]
  refine ((opB_frob (toR (D.gramResidual i))).sub ((opB_frob _).mono h3)).mono (le_of_eq ?_)
  rw [frob_toR, StripInput.gramBound]; ring

/-- The real data of site `i`. -/
def siteData (i : Fin (2 * W)) : SiteData (Fin (D.dim i)) (Fin (D.dim (nextSite i))) where
  T s := toR (D.tensor i s)
  b := D.gramBound i
  r := Pi.single ⟨0, dim_pos D _⟩ 1
  b_nonneg := gramBound_nonneg D i
  r_unit := by simp
  gram_le x := by
    have h := opB_gram D i x x
    rwa [← sq, len_sq] at h

/-- The skew generator of the gate. -/
def skewR : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ := fun s t => (D.skew s t : ℝ) / 2 ^ 25

theorem skewR_transpose : (skewR D)ᵀ = -skewR D := by
  ext s t
  have h := congrFun (congrFun D.skew_transpose s) t
  simp only [transpose_apply, Matrix.neg_apply] at h
  simp only [transpose_apply, Matrix.neg_apply, skewR, h]
  push_cast; ring

/-- The exact gate. -/
def gateR : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ := (1 + skewR D)⁻¹ * (1 - skewR D)

/-- The approximate gate. -/
def proxyR : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ := fun s t => (D.proxy s t : ℝ) / 2 ^ 25

theorem opB_proxy_sub : OpB (proxyR D - gateR D) (Real.sqrt (squareSum D.gateResidual) / 2 ^ 50) := by
  refine (opB_sub_cayley (skewR_transpose D) (proxyR D)).mono (le_of_eq ?_)
  have h1 : ∀ s t, ((1 + skewR D) * proxyR D - (1 - skewR D)) s t
      = (D.gateResidual s t : ℝ) / 2 ^ 50 := fun s t => by
    have h2 : (D.gateResidual s t : ℝ) = 2 ^ 25 * D.proxy s t + ∑ u, (D.skew s u : ℝ) * D.proxy u t
        - 2 ^ 25 * ((if s = t then 2 ^ 25 else 0) - D.skew s t) := by
      rw [StripInput.gateResidual, Matrix.add_mul, Matrix.sub_apply, Matrix.add_apply,
        diagonal_mul, Matrix.smul_apply, Matrix.sub_apply, mul_apply, diagonal_apply, smul_eq_mul]
      push_cast
      norm_num
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply,
      mul_apply, one_apply, h2]
    simp only [skewR, proxyR]
    have h3 : ∑ u, (D.skew s u : ℝ) / 2 ^ 25 * ((D.proxy u t : ℝ) / 2 ^ 25)
        = (∑ u, (D.skew s u : ℝ) * D.proxy u t) / 2 ^ 50 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [h3]
    split_ifs <;> ring
  have h4 : ∑ s, ∑ t, ((1 + skewR D) * proxyR D - (1 - skewR D)) s t ^ 2
      = (squareSum D.gateResidual : ℝ) / (2 ^ 50) ^ 2 := by
    simp only [h1, squareSum, div_pow]
    push_cast
    simp only [Finset.sum_div]
  rw [frob, h4, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]

/-- The tensor of site `i` as one matrix. -/
def bigV (i : Fin (2 * W)) : Matrix (Bool × Fin (D.dim (nextSite i))) (Fin (D.dim i)) ℝ :=
  fun p x => toR (D.tensor i p.1) x p.2

theorem bigV_gram (i : Fin (2 * W)) : (bigV D i)ᵀ * bigV D i = (siteData D i).G := by
  ext x y
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, SiteData.G, Matrix.add_apply,
    mul_apply, mul_apply, add_comm]
  rfl

/-- **The exact strip data.** -/
def stripData : StripData W where
  dim := D.dim
  tensor i := bigV D i
  defect := D.gramBound
  reset i := (siteData D i).r
  reference i x := (D.weight i x : ℝ) / 2 ^ 58
  gate := gateR D
  defect_nonneg := gramBound_nonneg D
  gram_le i x := by
    have h := (siteData D i).gram_le x
    rw [bigV_gram]
    exact h
  reset_unit i := (siteData D i).r_unit
  reference_nonneg i x := div_nonneg (by exact_mod_cast D.weight_nonneg i x) (by positivity)
  reference_sum i := by
    rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
    exact_mod_cast D.weight_sum i
  gate_orthogonal := cayley_orthogonal (skewR_transpose D)

/-- The formula of the preparation channel. -/
def rawPrepare {k k' : ℕ} (T : Matrix (Bool × Fin k') (Fin k) ℝ) (b : ℝ) (r : Fin k' → ℝ)
    (ρ : Matrix (Fin k) (Fin k) ℂ) : Matrix (Bool × Fin k') (Bool × Fin k') ℂ :=
  let V : Matrix (Bool × Fin k') (Fin k) ℂ := T.map Complex.ofReal
  let a : ℂ := ((1 / (1 + b) : ℝ) : ℂ)
  let E : Matrix (Bool × Fin k') (Bool × Fin k') ℂ :=
    fun p q => if p.1 = false ∧ q.1 = false then ((r p.2 * r q.2 : ℝ) : ℂ) else 0
  a • (V * ρ * Vᵀ) + ((1 - a • (Vᵀ * V)) * ρ).trace • E

theorem rawPrepare_map {k k' : ℕ} (T : Matrix (Bool × Fin k') (Fin k) ℝ) (b : ℝ) (r : Fin k' → ℝ)
    (ρ : Matrix (Fin k) (Fin k) ℝ) (p q : Bool × Fin k') :
    rawPrepare T b r (ρ.map Complex.ofReal) p q
      = ((1 / (1 + b) * (T * ρ * Tᵀ) p q + ((1 - (1 / (1 + b)) • (Tᵀ * T)) * ρ).trace *
          (if p.1 = false ∧ q.1 = false then r p.2 * r q.2 else 0) : ℝ) : ℂ) := by
  change ((1 / (1 + b) : ℝ) : ℂ) * (T.map Complex.ofReal * ρ.map Complex.ofReal
        * (T.map Complex.ofReal)ᵀ) p q
      + ((1 - ((1 / (1 + b) : ℝ) : ℂ) • ((T.map Complex.ofReal)ᵀ * T.map Complex.ofReal))
        * ρ.map Complex.ofReal).trace *
        (if p.1 = false ∧ q.1 = false then ((r p.2 * r q.2 : ℝ) : ℂ) else 0) = _
  rw [Complex.ofReal_add, Complex.ofReal_mul (1 / (1 + b)), Complex.ofReal_mul (Matrix.trace _)]
  congr 1
  · congr 1
    simp only [mul_apply, Matrix.map_apply, transpose_apply]
    push_cast
    rfl
  · refine congrArg₂ (· * ·) ?_ ?_
    · simp only [trace, diag, mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        transpose_apply, smul_eq_mul, one_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      push_cast
      split_ifs <;> simp
    · split_ifs <;> simp

/-- The preparation channel in terms of the real blocks. -/
theorem prepare_eq (i : Fin (2 * W)) (ρ : Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℝ) (s t : Bool)
    (x y : Fin (D.dim (nextSite i))) :
    (stripData D).prepare i (ρ.map Complex.ofReal) (s, x) (t, y)
      = (((siteData D i).blk s t ρ x y : ℝ) : ℂ) := by
  refine (rawPrepare_map (bigV D i) (D.gramBound i) (siteData D i).r ρ (s, x) (t, y)).trans ?_
  have h1 : ((1 - (1 / (1 + D.gramBound i)) • ((bigV D i)ᵀ * bigV D i)) * ρ).trace
      = ip (siteData D i).D ρ := by
    rw [ip_eq_trace, SiteData.D_transpose, SiteData.D, bigV_gram]; rfl
  rw [h1]
  congr 1
  rw [SiteData.blk, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, smul_eq_mul]
  congr 1
  split_ifs <;> simp

/-- The transfer map in terms of the real step. -/
theorem transfer_eq (i : Fin (2 * W)) (ρ : Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℝ) :
    (stripData D).transfer i (ρ.map Complex.ofReal)
      = ((siteData D i).fwd .skip ρ).map Complex.ofReal := by
  ext x y
  change ∑ s, (stripData D).prepare i (ρ.map Complex.ofReal) (s, x) (s, y) = _
  rw [Fintype.sum_bool, prepare_eq D i ρ true true x y, prepare_eq D i ρ false false x y]
  change _ = (((siteData D i).blk false false ρ x y + (siteData D i).blk true true ρ x y : ℝ) : ℂ)
  push_cast
  ring

theorem diagonal_map_ofReal {k : ℕ} (w : Fin k → ℝ) :
    Matrix.diagonal (fun x => (w x : ℂ)) = (Matrix.diagonal w).map Complex.ofReal := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

theorem referenceState_eq (i : Fin (2 * W)) :
    (stripData D).referenceState i = (refState D i).map Complex.ofReal :=
  diagonal_map_ofReal fun x => (D.weight i x : ℝ) / 2 ^ 58

/-! ### The transfer defect -/

theorem posSemidef_refState (i : Fin (2 * W)) : (refState D i).PosSemidef :=
  PosSemidef.diagonal fun x => show (0 : ℝ) ≤ _ from
    div_nonneg (by exact_mod_cast D.weight_nonneg i x) (by positivity)

theorem trace_vecMulVec_unit {r : n → ℝ} (hr : r ⬝ᵥ r = 1) : (vecMulVec r r).trace = 1 := by
  rw [← hr]; rfl

theorem transferDefect_le {χ : ℕ} (hdim : ∀ i, D.dim i ≤ χ) (hb : ∀ i, D.gramBound i ≤ 3) :
    (stripData D).transferDefect ≤ ∑ i, D.transferBound χ i := by
  refine Finset.sum_le_sum fun i _ => ?_
  set V := siteData D i with hV
  set σ := refState D i with hσ
  set σ' := refState D (nextSite i) with hσ'
  have hdim' : ∀ i, ((Fintype.card (Fin (D.dim i)) : ℕ) : ℝ) ≤ (χ : ℝ) := fun i => by
    rw [Fintype.card_fin]; exact_mod_cast hdim i
  have h0 : (stripData D).transfer i ((stripData D).referenceState i)
      - (stripData D).referenceState (nextSite i) = (V.fwd .skip σ - σ').map Complex.ofReal := by
    rw [referenceState_eq, referenceState_eq, transfer_eq]
    ext x y
    exact (Complex.ofReal_sub _ _).symm
  -- the computed difference and the rounding error
  set A := V.fwdT .skip σ - σ' with hA
  have hE := trB_pushMode_error V (t := D.tensor i) (fun _ => rfl) (hdim' i) (hdim' (nextSite i))
    (hb i) .skip (Matrix.diagonal (D.weight i))
  rw [toR_diagonal_weight] at hE
  have hN : toR (D.transferResidual i)
      = toR (pushMode (D.tensor i) .skip (Matrix.diagonal (D.weight i))) - σ' := by
    have h1 : D.transferResidual i = pushMode (D.tensor i) .skip (Matrix.diagonal (D.weight i))
        - Matrix.diagonal (D.weight (nextSite i)) := rfl
    rw [h1, hσ', ← toR_diagonal_weight]
    ext x y
    simp [toR, sub_div]
  have hAB : TrB A ((Real.sqrt (squareSum (D.transferResidual i)) + 3 * χ)
      * Real.sqrt (D.dim (nextSite i)) / 2 ^ 58) := by
    have h1 : A = toR (D.transferResidual i)
        + -(toR (pushMode (D.tensor i) .skip (Matrix.diagonal (D.weight i))) - V.fwdT .skip σ) := by
      rw [hN, hA]; abel
    have hneg : ∀ {L : Matrix (Fin (D.dim (nextSite i))) (Fin (D.dim (nextSite i))) ℝ} {c : ℝ},
        TrB L c → TrB (-L) c := fun h Y k hk hY => by rw [neg_ip, abs_neg]; exact h Y k hk hY
    rw [h1]
    refine ((trB_frob _).add (hneg hE)).mono (le_of_eq ?_)
    rw [frob_toR, Fintype.card_fin]; ring
  have hsymm : Aᵀ = A := by
    have h1 : σᵀ = σ := by rw [hσ, refState, diagonal_transpose]
    have h2 : σ'ᵀ = σ' := by rw [hσ', refState, diagonal_transpose]
    simp only [hA, SiteData.fwdT, transpose_sub, transpose_add, transpose_mul, transpose_transpose,
      h1, h2, Matrix.mul_assoc]
  obtain ⟨P, N, hP, hN', hPN, htr⟩ := exists_split hsymm hAB
  -- normalization and reset
  set c := ip V.D σ with hc
  have hc0 : 0 ≤ c := by
    obtain ⟨k, E, hk, -⟩ := V.exists_defect_root
    have h1 : c = (E * σ * Eᵀ).trace := by
      rw [hc, ip_eq_trace, SiteData.D_transpose, hk, Matrix.mul_assoc, trace_mul_comm]
    rw [h1]
    have := (posSemidef_refState D i).mul_mul_conjTranspose_same E
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.trace_nonneg
  have hc1 : c ≤ 2 * V.b := by
    rw [hc, ip_comm]
    have := trB_refState i V.D (2 * V.b) (by have := V.b_nonneg; positivity) V.opB_D
    rw [one_mul] at this
    exact (le_abs_self _).trans this
  have hT : (V.fwdT .skip σ).PosSemidef := by
    have h1 : ∀ s, ((V.T s)ᵀ * σ * V.T s).PosSemidef := fun s => by
      have := (posSemidef_refState D i).conjTranspose_mul_mul_same (V.T s)
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    exact (h1 false).add (h1 true)
  have hT1 : (V.fwdT .skip σ).trace ≤ 1 + V.b := by
    have h1 : (V.fwdT .skip σ).trace = ip (V.fwdT .skip σ) 1 := by simp [ip_comm _ 1, ip_eq_trace]
    rw [h1, SiteData.ip_fwdT]
    have := trB_refState i _ _ (by have := V.b_nonneg; positivity)
      (V.opB_bwdT zero_le_one opB_one .skip)
    rw [one_mul, mul_one] at this
    exact (le_abs_self _).trans this
  have ha : 0 ≤ 1 - V.a := by
    have := V.a_mul; have := V.a_pos; have := V.b_nonneg; nlinarith
  have hrr : (vecMulVec V.r V.r).PosSemidef := by
    have := posSemidef_vecMulVec_self_star (R := ℝ) V.r
    rwa [star_trivial] at this
  have hsplit : V.fwd .skip σ - σ' = (P + c • vecMulVec V.r V.r)
      - (N + (1 - V.a) • V.fwdT .skip σ) := by
    have h1 : V.fwd .skip σ = V.a • V.fwdT .skip σ + c • vecMulVec V.r V.r := by
      simp only [SiteData.fwd, SiteData.blk, SiteData.fwdT, and_self, ite_true, Bool.true_eq_false,
        ite_false, zero_smul, add_zero, smul_add, hc]
      abel
    have h2 : P + c • vecMulVec V.r V.r - (N + (1 - V.a) • V.fwdT .skip σ)
        = (P - N) + c • vecMulVec V.r V.r - (1 - V.a) • V.fwdT .skip σ := by abel
    rw [h1, h2, ← hPN, hA, sub_smul, one_smul]; abel
  rw [h0]
  refine (traceNorm_le (hP.add (hrr.smul hc0)) (hN'.add (hT.smul ha)) hsplit).trans ?_
  rw [trace_add, trace_add, trace_smul, trace_smul, trace_vecMulVec_unit V.r_unit, smul_eq_mul,
    smul_eq_mul, mul_one]
  have h1 : (1 - V.a) * (V.fwdT .skip σ).trace ≤ V.b := by
    have h2 := mul_le_mul_of_nonneg_left hT1 ha
    have h3 : (1 - V.a) * (1 + V.b) = V.b := by linear_combination -V.a_mul
    linarith
  have h4 : V.b = D.gramBound i := rfl
  rw [StripInput.transferBound]
  linarith

end Data

end Rounding

end HoneycombXXZ
