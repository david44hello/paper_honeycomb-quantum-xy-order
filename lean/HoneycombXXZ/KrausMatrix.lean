-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Matrix facts for the Kraus variational inequality

The normalization `N t = (1 + t² bᴴ b)^{-1/2}`, the two Kraus operators `(1 ± t b) N t / √2`, and the
second-order expansion of the energy change at `t = 0`; and the choice of many separated translates
in a finite abelian group.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix Filter Topology

noncomputable section

namespace HoneycombXXZ

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma tendsto_matrix_iff {α : Type*} {l : Filter α}
    {f : α → Matrix n n ℂ} {A : Matrix n n ℂ} :
    Tendsto f l (𝓝 A) ↔ ∀ i j, Tendsto (fun x => f x i j) l (𝓝 (A i j)) := by
  have h1 : Tendsto (fun x i j => f x i j) l (𝓝 (fun i j => A i j)) ↔
      ∀ i, Tendsto (fun x j => f x i j) l (𝓝 (fun j => A i j)) :=
    tendsto_pi_nhds
  have h2 (i : n) : Tendsto (fun x j => f x i j) l (𝓝 (fun j => A i j)) ↔
      ∀ j, Tendsto (fun x => f x i j) l (𝓝 (A i j)) :=
    tendsto_pi_nhds
  exact h1.trans ⟨fun h i => (h2 i).mp (h i), fun h i => (h2 i).mpr (h i)⟩

private lemma tendsto_matrix_mul {α : Type*} {l : Filter α}
    {f g : α → Matrix n n ℂ} {A B : Matrix n n ℂ}
    (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 B)) :
    Tendsto (fun x => f x * g x) l (𝓝 (A * B)) := by
  rw [tendsto_matrix_iff] at hf hg ⊢
  intro i j
  simp only [Matrix.mul_apply]
  exact tendsto_finset_sum _ fun k _ => (hf i k).mul (hg k j)

private lemma tendsto_diagonal {α : Type*} {l : Filter α}
    {f : α → n → ℂ} {v : n → ℂ}
    (hf : ∀ i, Tendsto (fun x => f x i) l (𝓝 (v i))) :
    Tendsto (fun x => diagonal (f x)) l (𝓝 (diagonal v)) := by
  rw [tendsto_matrix_iff]
  intro i j
  by_cases h : i = j
  · subst h
    simpa [diagonal_apply] using hf i
  · simpa [diagonal_apply, h] using (tendsto_const_nhds (x := (0 : ℂ)))

/-- The normalization `N t = (1 + t² bᴴ b)^{-1/2}` with its behaviour at `t = 0`. -/
theorem exists_krausRoot (b : Matrix n n ℂ) :
    ∃ N : ℝ → Matrix n n ℂ, (∀ t, (N t).IsHermitian) ∧
      (∀ t : ℝ, N t * (1 + ((t : ℂ) ^ 2) • (bᴴ * b)) * N t = 1) ∧
      Tendsto N (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t : ℝ => ((t : ℂ) ^ 2)⁻¹ • (N t - 1)) (𝓝[>] 0)
        (𝓝 ((-(1 / 2) : ℂ) • (bᴴ * b))) := by
  have hP : (bᴴ * b).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_mul]
  let U : Matrix n n ℂ := (hP.eigenvectorUnitary : Matrix n n ℂ)
  let lam : n → ℝ := hP.eigenvalues
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using hP.eigenvectorUnitary.2.2
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using hP.eigenvectorUnitary.2.1
  have hP_eq : bᴴ * b = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using hP.spectral_theorem
  have hlam_nonneg : ∀ i, 0 ≤ lam i := by
    intro i
    let M : Matrix n n ℂ := b * U
    have hdiag : Mᴴ * M = diagonal (fun j => (lam j : ℂ)) := by
      calc Mᴴ * M
          = Uᴴ * (bᴴ * b) * U := by simp only [M, conjTranspose_mul, mul_assoc]
        _ = Uᴴ * (U * diagonal (fun j => (lam j : ℂ)) * Uᴴ) * U := by rw [hP_eq]
        _ = (Uᴴ * U) * diagonal (fun j => (lam j : ℂ)) * (Uᴴ * U) := by simp only [mul_assoc]
        _ = diagonal (fun j => (lam j : ℂ)) := by rw [hU_mul', one_mul, mul_one]
    have hii : (∑ k, star (M k i) * M k i).re = lam i := by
      have h1 := congr_arg (fun A : Matrix n n ℂ => (A i i).re) hdiag
      simpa only [mul_apply, conjTranspose_apply, diagonal_apply_eq, Complex.ofReal_re] using h1
    have hre_sum_nonneg : ∀ (s : Finset n) (f : n → ℂ),
        (∀ k ∈ s, 0 ≤ (f k).re) → 0 ≤ (∑ k ∈ s, f k).re := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Complex.add_re]
        exact add_nonneg (hf a (Finset.mem_cons_self a s))
          (ih fun k hk => hf k (Finset.mem_cons_of_mem hk))
    rw [← hii]
    refine hre_sum_nonneg Finset.univ _ fun k _ => ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_self_nonneg (M k i).re, mul_self_nonneg (M k i).im]
  have h1_eq : (1 : Matrix n n ℂ) = U * diagonal (fun _ : n => (1 : ℂ)) * Uᴴ := by
    have hd1 : diagonal (fun _ : n => (1 : ℂ)) = (1 : Matrix n n ℂ) := by
      ext i j
      simp [diagonal_apply, one_apply]
    rw [hd1, mul_one, hU_mul]
  let d : ℝ → n → ℝ := fun t i => (Real.sqrt (1 + t ^ 2 * lam i))⁻¹
  let N : ℝ → Matrix n n ℂ := fun t => U * diagonal (fun i => (d t i : ℂ)) * Uᴴ
  have hsqrt_lim : ∀ i, Tendsto (fun t : ℝ => Real.sqrt (1 + t ^ 2 * lam i)) (𝓝[>] 0) (𝓝 1) := by
    intro i
    have h1 : Tendsto (fun t : ℝ => 1 + t ^ 2 * lam i) (𝓝[>] 0) (𝓝 1) := by
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add ((ht.pow 2).mul (tendsto_const_nhds (x := lam i)))
    have h2 : Tendsto (fun t : ℝ => Real.sqrt (1 + t ^ 2 * lam i)) (𝓝[>] 0) (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp h1
    rwa [Real.sqrt_one] at h2
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [N, Matrix.IsHermitian, conjTranspose_mul, diagonal_conjTranspose, mul_assoc,
      Pi.star_def, Complex.star_def, Complex.conj_ofReal]
  · intro t
    have hmid : (1 : Matrix n n ℂ) + ((t : ℂ) ^ 2) • (bᴴ * b) =
        U * diagonal (fun i => ((1 + t ^ 2 * lam i : ℝ) : ℂ)) * Uᴴ := by
      rw [h1_eq, hP_eq, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [diagonal_apply]
      · simp [diagonal_apply, hij]
    have hdiag_prod :
        diagonal (fun i => (d t i : ℂ)) *
        diagonal (fun i => ((1 + t ^ 2 * lam i : ℝ) : ℂ)) *
        diagonal (fun i => (d t i : ℂ)) = (1 : Matrix n n ℂ) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, one_apply_eq]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hpos : 0 < 1 + t ^ 2 * lam i := by
          have : 0 ≤ t ^ 2 * lam i := mul_nonneg (sq_nonneg t) (hlam_nonneg i)
          linarith
        have hw_ne : Real.sqrt (1 + t ^ 2 * lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        have hw_sq : Real.sqrt (1 + t ^ 2 * lam i) ^ 2 = 1 + t ^ 2 * lam i :=
          Real.sq_sqrt (le_of_lt hpos)
        have h1 : d t i * (1 + t ^ 2 * lam i) * d t i = 1 := by
          dsimp only [d]
          calc (Real.sqrt (1 + t ^ 2 * lam i))⁻¹ * (1 + t ^ 2 * lam i) *
                (Real.sqrt (1 + t ^ 2 * lam i))⁻¹
              = (Real.sqrt (1 + t ^ 2 * lam i))⁻¹ * Real.sqrt (1 + t ^ 2 * lam i) ^ 2 *
                  (Real.sqrt (1 + t ^ 2 * lam i))⁻¹ := by rw [hw_sq]
            _ = ((Real.sqrt (1 + t ^ 2 * lam i))⁻¹ * Real.sqrt (1 + t ^ 2 * lam i)) *
                  (Real.sqrt (1 + t ^ 2 * lam i) * (Real.sqrt (1 + t ^ 2 * lam i))⁻¹) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ hw_ne, mul_inv_cancel₀ hw_ne, mul_one]
        rw [h1, Complex.ofReal_one]
      · simp [diagonal_apply, one_apply, hij]
    rw [hmid]
    dsimp only [N]
    calc U * diagonal (fun i => (d t i : ℂ)) * Uᴴ *
          (U * diagonal (fun i => ((1 + t ^ 2 * lam i : ℝ) : ℂ)) * Uᴴ) *
          (U * diagonal (fun i => (d t i : ℂ)) * Uᴴ)
        = U * diagonal (fun i => (d t i : ℂ)) * (Uᴴ * U) *
          diagonal (fun i => ((1 + t ^ 2 * lam i : ℝ) : ℂ)) * (Uᴴ * U) *
          diagonal (fun i => (d t i : ℂ)) * Uᴴ := by simp only [mul_assoc]
      _ = U * (diagonal (fun i => (d t i : ℂ)) *
          diagonal (fun i => ((1 + t ^ 2 * lam i : ℝ) : ℂ)) *
          diagonal (fun i => (d t i : ℂ))) * Uᴴ := by simp only [hU_mul', mul_one, mul_assoc]
      _ = U * 1 * Uᴴ := by rw [hdiag_prod]
      _ = 1 := by rw [mul_one, hU_mul]
  · rw [h1_eq]
    refine tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds ?_) tendsto_const_nhds
    refine tendsto_diagonal fun i => ?_
    have hd : Tendsto (fun t : ℝ => d t i) (𝓝[>] 0) (𝓝 1) := by
      simpa [d] using (hsqrt_lim i).inv₀ one_ne_zero
    rw [← Complex.ofReal_one]
    exact (Complex.continuous_ofReal.tendsto 1).comp hd
  · have hdiff : ∀ t : ℝ, ((t : ℂ) ^ 2)⁻¹ • (N t - 1) =
        U * diagonal (fun i => (((t ^ 2)⁻¹ * (d t i - 1) : ℝ) : ℂ)) * Uᴴ := by
      intro t
      rw [h1_eq]
      dsimp only [N]
      rw [← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [diagonal_apply]
      · simp [diagonal_apply, hij]
    have htarget : (-(1 / 2) : ℂ) • (bᴴ * b) =
        U * diagonal (fun i => ((-(lam i / 2) : ℝ) : ℂ)) * Uᴴ := by
      rw [hP_eq, ← smul_mul_assoc, ← mul_smul_comm]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
        push_cast
        ring
      · simp [diagonal_apply, hij]
    simp_rw [hdiff]
    rw [htarget]
    refine tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds ?_) tendsto_const_nhds
    refine tendsto_diagonal fun i => ?_
    have hident : ∀ t : ℝ, t ≠ 0 →
        (t ^ 2)⁻¹ * (d t i - 1) =
          -lam i / (Real.sqrt (1 + t ^ 2 * lam i) * (1 + Real.sqrt (1 + t ^ 2 * lam i))) := by
      intro t ht
      have hpos : 0 < 1 + t ^ 2 * lam i := by
        have : 0 ≤ t ^ 2 * lam i := mul_nonneg (sq_nonneg t) (hlam_nonneg i)
        linarith
      set w : ℝ := Real.sqrt (1 + t ^ 2 * lam i)
      have hw_pos : 0 < w := Real.sqrt_pos.mpr hpos
      have hw_ne : w ≠ 0 := ne_of_gt hw_pos
      have hw1_ne : 1 + w ≠ 0 := by linarith
      have hw_sq : w ^ 2 = 1 + t ^ 2 * lam i := Real.sq_sqrt (le_of_lt hpos)
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      have h1 : (t ^ 2)⁻¹ * (w⁻¹ - 1) * (t ^ 2 * w * (1 + w)) = (1 - w) * (1 + w) := by
        calc (t ^ 2)⁻¹ * (w⁻¹ - 1) * (t ^ 2 * w * (1 + w))
            = ((t ^ 2)⁻¹ * t ^ 2) * (w⁻¹ * w - w) * (1 + w) := by ring
          _ = (1 - w) * (1 + w) := by rw [inv_mul_cancel₀ ht2, inv_mul_cancel₀ hw_ne, one_mul]
      have h2 : (1 - w) * (1 + w) = -(t ^ 2 * lam i) := by
        calc (1 - w) * (1 + w) = 1 - w ^ 2 := by ring
          _ = 1 - (1 + t ^ 2 * lam i) := by rw [hw_sq]
          _ = -(t ^ 2 * lam i) := by ring
      have h3 : -lam i / (w * (1 + w)) * (t ^ 2 * w * (1 + w)) = -(t ^ 2 * lam i) := by
        calc -lam i / (w * (1 + w)) * (t ^ 2 * w * (1 + w))
            = (-lam i * t ^ 2) * ((w * (1 + w)) / (w * (1 + w))) := by ring
          _ = -(t ^ 2 * lam i) := by rw [div_self (mul_ne_zero hw_ne hw1_ne)]; ring
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ht2 hw_ne) hw1_ne)
        (h1.trans (h2.trans h3.symm))
    have hreal : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ * (d t i - 1)) (𝓝[>] 0) (𝓝 (-(lam i / 2))) := by
      have hden : Tendsto
          (fun t : ℝ => Real.sqrt (1 + t ^ 2 * lam i) * (1 + Real.sqrt (1 + t ^ 2 * lam i)))
          (𝓝[>] 0) (𝓝 (1 * (1 + 1))) :=
        (hsqrt_lim i).mul (tendsto_const_nhds.add (hsqrt_lim i))
      have hfrac : Tendsto
          (fun t : ℝ => -lam i / (Real.sqrt (1 + t ^ 2 * lam i) *
            (1 + Real.sqrt (1 + t ^ 2 * lam i))))
          (𝓝[>] 0) (𝓝 (-(lam i / 2))) := by
        have hval : -lam i / (1 * (1 + 1)) = -(lam i / 2) := by ring
        rw [← hval]
        exact tendsto_const_nhds.div hden (by norm_num)
      refine hfrac.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hident t (ne_of_gt ht)).symm
    exact (Complex.continuous_ofReal.tendsto (-(lam i / 2))).comp hreal

/-- The Kraus operator `(1 + σ t b) N / √2` for the sign `σ` (`true` is `+1`). -/
def krausOperator (b N : Matrix n n ℂ) (t : ℝ) (σ : Bool) : Matrix n n ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • ((1 + ((if σ then t else -t : ℝ) : ℂ) • b) * N)

private lemma inv_sqrt_two_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rfl

private lemma krausOperator_conj_mul (b N Y : Matrix n n ℂ) (t : ℝ) (σ : Bool) :
    (krausOperator b N t σ)ᴴ * Y * krausOperator b N t σ =
      (1 / 2 : ℂ) • (((1 + ((if σ then t else -t : ℝ) : ℂ) • b) * N)ᴴ * Y *
        ((1 + ((if σ then t else -t : ℝ) : ℂ) • b) * N)) := by
  simp only [krausOperator, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_two_mul_self]

private lemma sum_krausOperator_mul {b N Y : Matrix n n ℂ} {t : ℝ} (hN : N.IsHermitian) :
    ∑ σ, (krausOperator b N t σ)ᴴ * Y * krausOperator b N t σ =
      N * (Y + ((t : ℂ) ^ 2) • (bᴴ * Y * b)) * N := by
  rw [Fintype.sum_bool, krausOperator_conj_mul, krausOperator_conj_mul]
  have ht : ((if true then t else -t : ℝ) : ℂ) = (t : ℂ) := by simp
  have hf : ((if false then t else -t : ℝ) : ℂ) = -(t : ℂ) := by simp
  have hst : star (t : ℂ) = (t : ℂ) := by simp
  have hsf : star (-(t : ℂ)) = -(t : ℂ) := by simp
  rw [ht, hf]
  simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    hN.eq, hst, hsf, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    one_mul, mul_one, mul_assoc]
  module

private lemma sum_krausOperator_signed_mul {b N F : Matrix n n ℂ} {t : ℝ} (hN : N.IsHermitian) :
    ∑ σ, (krausOperator b N t σ)ᴴ * (((if σ then t else -t : ℝ) : ℂ) • F) * krausOperator b N t σ =
      ((t : ℂ) ^ 2) • (N * (F * b + bᴴ * F) * N) := by
  rw [Fintype.sum_bool, krausOperator_conj_mul, krausOperator_conj_mul]
  have ht : ((if true then t else -t : ℝ) : ℂ) = (t : ℂ) := by simp
  have hf : ((if false then t else -t : ℝ) : ℂ) = -(t : ℂ) := by simp
  have hst : star (t : ℂ) = (t : ℂ) := by simp
  have hsf : star (-(t : ℂ)) = -(t : ℂ) := by simp
  rw [ht, hf]
  simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    hN.eq, hst, hsf, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    one_mul, mul_one, mul_assoc]
  module

theorem sum_krausOperator {b N : Matrix n n ℂ} {t : ℝ} (hN : N.IsHermitian)
    (h : N * (1 + ((t : ℂ) ^ 2) • (bᴴ * b)) * N = 1) :
    ∑ σ, (krausOperator b N t σ)ᴴ * krausOperator b N t σ = 1 := by
  have h1 := sum_krausOperator_mul (b := b) (N := N) (Y := (1 : Matrix n n ℂ)) (t := t) hN
  simpa [mul_one, h] using h1

/-- The change of the energy `H` under the two Kraus operators, with a field term `∓ g t F` and the
constant `(g/2) t² κ`. -/
def krausChange (b N H F : Matrix n n ℂ) (g κ t : ℝ) : Matrix n n ℂ :=
  (∑ σ, (krausOperator b N t σ)ᴴ * (H - ((g * (if σ then t else -t) : ℝ) : ℂ) • F
    + ((g / 2 * t ^ 2 * κ : ℝ) : ℂ) • 1) * krausOperator b N t σ) - H

private lemma krausChange_eq {b N H F : Matrix n n ℂ} {g κ t : ℝ} (hN : N.IsHermitian) :
    krausChange b N H F g κ t =
      (N * H * N - H)
      + ((t : ℂ) ^ 2) • (N * (bᴴ * H * b) * N)
      - ((t : ℂ) ^ 2) • ((g : ℂ) • (N * (F * b + bᴴ * F) * N))
      + ((t : ℂ) ^ 2) • (((g / 2 * κ : ℝ) : ℂ) • (N * (1 + ((t : ℂ) ^ 2) • (bᴴ * b)) * N)) := by
  unfold krausChange
  have hsum :
      (∑ σ, (krausOperator b N t σ)ᴴ * (H - ((g * (if σ then t else -t) : ℝ) : ℂ) • F
        + ((g / 2 * t ^ 2 * κ : ℝ) : ℂ) • 1) * krausOperator b N t σ) =
      (∑ σ, (krausOperator b N t σ)ᴴ * H * krausOperator b N t σ)
      - (g : ℂ) • (∑ σ, (krausOperator b N t σ)ᴴ * (((if σ then t else -t : ℝ) : ℂ) • F) *
          krausOperator b N t σ)
      + ((g / 2 * t ^ 2 * κ : ℝ) : ℂ) •
          (∑ σ, (krausOperator b N t σ)ᴴ * (1 : Matrix n n ℂ) * krausOperator b N t σ) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Complex.ofReal_mul, mul_smul, mul_add, mul_sub, add_mul, sub_mul,
      smul_mul_assoc, mul_smul_comm]
  have hcoeff : ((g / 2 * t ^ 2 * κ : ℝ) : ℂ) = (t : ℂ) ^ 2 * ((g / 2 * κ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsum, sum_krausOperator_mul hN, sum_krausOperator_signed_mul hN, sum_krausOperator_mul hN,
    hcoeff]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    one_mul, mul_one, mul_assoc]
  module

private lemma inv_sq_smul_krausChange {b N H F : Matrix n n ℂ} {g κ t : ℝ}
    (hN : N.IsHermitian) (ht : t ≠ 0) :
    ((t : ℂ) ^ 2)⁻¹ • krausChange b N H F g κ t =
      (((t : ℂ) ^ 2)⁻¹ • (N - 1)) * H * N
      + H * (((t : ℂ) ^ 2)⁻¹ • (N - 1))
      + N * (bᴴ * H * b) * N
      - (g : ℂ) • (N * (F * b + bᴴ * F) * N)
      + ((g / 2 * κ : ℝ) : ℂ) • (N * (1 + ((t : ℂ) ^ 2) • (bᴴ * b)) * N) := by
  have ht2 : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht)
  have hNHN : N * H * N - H = (N - 1) * H * N + H * (N - 1) := by noncomm_ring
  rw [krausChange_eq hN, hNHN]
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ ht2, inv_mul_cancel_left₀ ht2,
    one_smul]

/-- The second-order expansion of the energy change. -/
theorem tendsto_krausChange (b H F : Matrix n n ℂ) (g κ : ℝ) {N : ℝ → Matrix n n ℂ}
    (hN : ∀ t, (N t).IsHermitian) (h0 : Tendsto N (𝓝[>] 0) (𝓝 1))
    (h2 : Tendsto (fun t : ℝ => ((t : ℂ) ^ 2)⁻¹ • (N t - 1)) (𝓝[>] 0)
      (𝓝 ((-(1 / 2) : ℂ) • (bᴴ * b)))) :
    Tendsto (fun t : ℝ => ((t : ℂ) ^ 2)⁻¹ • krausChange b (N t) H F g κ t) (𝓝[>] 0)
      (𝓝 (bᴴ * H * b - (1 / 2 : ℂ) • (bᴴ * b * H + H * (bᴴ * b))
        - (g : ℂ) • (F * b + bᴴ * F) + ((g / 2 * κ : ℝ) : ℂ) • 1)) := by
  have ht0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1_lim : Tendsto (fun t : ℝ => (((t : ℂ) ^ 2)⁻¹ • (N t - 1)) * H * N t) (𝓝[>] 0)
      (𝓝 (((-(1 / 2) : ℂ) • (bᴴ * b)) * H * 1)) :=
    tendsto_matrix_mul (tendsto_matrix_mul h2 tendsto_const_nhds) h0
  have h2_lim : Tendsto (fun t : ℝ => H * (((t : ℂ) ^ 2)⁻¹ • (N t - 1))) (𝓝[>] 0)
      (𝓝 (H * ((-(1 / 2) : ℂ) • (bᴴ * b)))) :=
    tendsto_matrix_mul tendsto_const_nhds h2
  have h3_lim : Tendsto (fun t : ℝ => N t * (bᴴ * H * b) * N t) (𝓝[>] 0)
      (𝓝 (1 * (bᴴ * H * b) * 1)) :=
    tendsto_matrix_mul (tendsto_matrix_mul h0 tendsto_const_nhds) h0
  have h4_lim : Tendsto (fun t : ℝ => (g : ℂ) • (N t * (F * b + bᴴ * F) * N t)) (𝓝[>] 0)
      (𝓝 ((g : ℂ) • (1 * (F * b + bᴴ * F) * 1))) :=
    (tendsto_matrix_mul (tendsto_matrix_mul h0 tendsto_const_nhds) h0).const_smul (g : ℂ)
  have h5_mid : Tendsto (fun t : ℝ => (1 : Matrix n n ℂ) + ((t : ℂ) ^ 2) • (bᴴ * b)) (𝓝[>] 0)
      (𝓝 (1 + ((0 : ℂ) ^ 2) • (bᴴ * b))) :=
    tendsto_const_nhds.add ((ht0.pow 2).smul tendsto_const_nhds)
  have h5_lim : Tendsto
      (fun t : ℝ => ((g / 2 * κ : ℝ) : ℂ) • (N t * (1 + ((t : ℂ) ^ 2) • (bᴴ * b)) * N t))
      (𝓝[>] 0)
      (𝓝 (((g / 2 * κ : ℝ) : ℂ) • (1 * (1 + ((0 : ℂ) ^ 2) • (bᴴ * b)) * 1))) :=
    (tendsto_matrix_mul (tendsto_matrix_mul h0 h5_mid) h0).const_smul ((g / 2 * κ : ℝ) : ℂ)
  have hlim := (((h1_lim.add h2_lim).add h3_lim).sub h4_lim).add h5_lim
  have hL :
      (((-(1 / 2) : ℂ) • (bᴴ * b)) * H * 1 + H * ((-(1 / 2) : ℂ) • (bᴴ * b))
        + 1 * (bᴴ * H * b) * 1 - (g : ℂ) • (1 * (F * b + bᴴ * F) * 1)
        + ((g / 2 * κ : ℝ) : ℂ) • (1 * (1 + ((0 : ℂ) ^ 2) • (bᴴ * b)) * 1)) =
      (bᴴ * H * b - (1 / 2 : ℂ) • (bᴴ * b * H + H * (bᴴ * b))
        - (g : ℂ) • (F * b + bᴴ * F) + ((g / 2 * κ : ℝ) : ℂ) • 1) := by
    simp only [one_mul, mul_one, zero_pow (by norm_num : 2 ≠ 0), zero_smul, add_zero,
      smul_mul_assoc, mul_smul_comm, smul_add]
    module
  rw [hL] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (inv_sq_smul_krausChange (hN t) (ne_of_gt ht)).symm

/-- In a finite abelian group there are at least `|G| / |Z|` elements whose differences avoid the
symmetric set `Z`. -/
theorem exists_separated {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (Z : Finset G)
    (h0 : (0 : G) ∈ Z) (hneg : ∀ z ∈ Z, -z ∈ Z) :
    ∃ Γ : Finset G, (∀ r ∈ Γ, ∀ r' ∈ Γ, r ≠ r' → r - r' ∉ Z) ∧
      Fintype.card G ≤ Z.card * Γ.card := by
  let S : Finset (Finset G) :=
    Finset.univ.powerset.filter (fun Γ => ∀ r ∈ Γ, ∀ r' ∈ Γ, r ≠ r' → r - r' ∉ Z)
  have hS : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨Γ, hΓS, hΓmax⟩ := S.exists_max_image Finset.card hS
  have hΓ : ∀ r ∈ Γ, ∀ r' ∈ Γ, r ≠ r' → r - r' ∉ Z := (Finset.mem_filter.mp hΓS).2
  refine ⟨Γ, hΓ, ?_⟩
  have hsub : (Finset.univ : Finset G) ⊆ (Z ×ˢ Γ).image (fun p : G × G => p.1 + p.2) := by
    intro x _
    have hx : ∃ r ∈ Γ, x - r ∈ Z := by
      by_cases hxΓ : x ∈ Γ
      · exact ⟨x, hxΓ, by simpa using h0⟩
      · by_contra hnot
        push_neg at hnot
        have hmem : insert x Γ ∈ S := by
          dsimp only [S]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · exact hnot b hb'
          · intro hax
            have := hneg _ hax
            rw [neg_sub] at this
            exact hnot a ha' this
          · exact hΓ a ha' b hb' hab
        have hle : (insert x Γ).card ≤ Γ.card := hΓmax (insert x Γ) hmem
        have hlt : Γ.card < (insert x Γ).card :=
          Finset.card_lt_card (Finset.ssubset_insert hxΓ)
        omega
    obtain ⟨r, hr, hzr⟩ := hx
    exact Finset.mem_image.mpr ⟨(x - r, r), Finset.mem_product.mpr ⟨hzr, hr⟩, sub_add_cancel x r⟩
  calc Fintype.card G
      = (Finset.univ : Finset G).card := Finset.card_univ.symm
    _ ≤ ((Z ×ˢ Γ).image (fun p : G × G => p.1 + p.2)).card := Finset.card_le_card hsub
    _ ≤ (Z ×ˢ Γ).card := Finset.card_image_le
    _ = Z.card * Γ.card := Finset.card_product Z Γ

end HoneycombXXZ
