-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.KrausSum
public import HoneycombXXZ.MatrixEnergy

/-!
# Averaging the energy of the Kraus trial states over all signs
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

variable {n ι β : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι] [DecidableEq ι]
  [Fintype β] [DecidableEq β]

/-- The Hamiltonian for the signs `s`: a sum of local terms, where the term `b` belongs to at most
one copy `copy b` and then depends only on the sign of this copy. -/
def signedHamiltonian (copy : β → Option ι) (T₀ : β → Matrix n n ℂ) (T : β → Bool → Matrix n n ℂ)
    (s : ι → Bool) : Matrix n n ℂ :=
  ∑ b, match copy b with
    | none => T₀ b
    | some r => T b (s r)

private lemma conjTranspose_mul_mul_diag (U A : Matrix n n ℂ) (i : n) :
    (Uᴴ * A * U) i i = star (fun j => U j i) ⬝ᵥ A *ᵥ (fun j => U j i) := by
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

private lemma star_dotProduct_conjTranspose_mulVec (B : Matrix n n ℂ) (v w : n → ℂ) :
    star v ⬝ᵥ Bᴴ *ᵥ w = star (B *ᵥ v) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
    star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma energy_conj (B A : Matrix n n ℂ) (v : n → ℂ) :
    energy (star B * A * B) v = energy A (B *ᵥ v) := by
  unfold energy
  congr 1
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, star_dotProduct_conjTranspose_mulVec]

private lemma energy_star_mul_self (B : Matrix n n ℂ) (v : n → ℂ) :
    energy (star B * B) v = normSq (B *ᵥ v) := by
  unfold energy normSq
  congr 1
  rw [Matrix.star_eq_conjTranspose, ← Matrix.mulVec_mulVec,
    star_dotProduct_conjTranspose_mulVec]

private lemma eigenvalues_nonneg_of_posSemidef {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (i : n) :
    0 ≤ hρ.isHermitian.eigenvalues i := by
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let d : n → ℝ := hρ.isHermitian.eigenvalues
  have hspec : ρ = U * diagonal (fun j => (d j : ℂ)) * Uᴴ := by
    simpa [U, d, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hρ.isHermitian.spectral_theorem
  have hU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hρ.isHermitian.eigenvectorUnitary.2)
  have hdiag : Uᴴ * ρ * U = diagonal (fun j => (d j : ℂ)) := by
    rw [hspec]
    calc Uᴴ * (U * diagonal (fun j => (d j : ℂ)) * Uᴴ) * U
        = (Uᴴ * U) * diagonal (fun j => (d j : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
      _ = diagonal (fun j => (d j : ℂ)) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hdiag_psd : (diagonal (fun j => (d j : ℂ))).PosSemidef := by
    rw [← hdiag]
    exact hρ.conjTranspose_mul_mul_same U
  have hdi_c : (0 : ℂ) ≤ (d i : ℂ) := by
    simpa [Finsupp.sum_single_index, Finsupp.support_single_ne_zero] using
      hdiag_psd.2 (Finsupp.single i (1 : ℂ))
  simpa using (Complex.le_def.mp hdi_c).1

private lemma trace_re_eq_sum_eigenvalues {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (A : Matrix n n ℂ) :
    (ρ * A).trace.re =
      ∑ i, hρ.isHermitian.eigenvalues i *
        energy A (fun j => (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) j i) := by
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let d : n → ℝ := hρ.isHermitian.eigenvalues
  have hspec : ρ = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    simpa [U, d, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hρ.isHermitian.spectral_theorem
  have htr : (ρ * A).trace = ∑ i, (d i : ℂ) * (Uᴴ * A * U) i i := by
    rw [hspec]
    calc (U * diagonal (fun i => (d i : ℂ)) * Uᴴ * A).trace
        = (U * (diagonal (fun i => (d i : ℂ)) * (Uᴴ * A))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (diagonal (fun i => (d i : ℂ)) * (Uᴴ * A) * U).trace :=
            Matrix.trace_mul_comm _ _
      _ = (diagonal (fun i => (d i : ℂ)) * (Uᴴ * A * U)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ∑ i, (d i : ℂ) * (Uᴴ * A * U) i i := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_mul_mul_diag]
  dsimp only [U, d, energy]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma mul_trace_re_le_of_le_groundEnergy {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (B A : Matrix n n ℂ) {E : ℝ} (hE : E ≤ groundEnergy A) :
    E * (ρ * (star B * B)).trace.re ≤ (ρ * (star B * A * B)).trace.re := by
  rw [trace_re_eq_sum_eigenvalues hρ (star B * B),
    trace_re_eq_sum_eigenvalues hρ (star B * A * B), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  set v : n → ℂ := fun j => (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) j i
  have hdi : 0 ≤ hρ.isHermitian.eigenvalues i := eigenvalues_nonneg_of_posSemidef hρ i
  have hv : E * energy (star B * B) v ≤ energy (star B * A * B) v := by
    rw [energy_star_mul_self, energy_conj]
    exact le_trans (mul_le_mul_of_nonneg_right hE (normSq_nonneg (B *ᵥ v)))
      (groundEnergy_mul_le A (B *ᵥ v))
  calc E * (hρ.isHermitian.eigenvalues i * energy (star B * B) v)
      = hρ.isHermitian.eigenvalues i * (E * energy (star B * B) v) := by ring
    _ ≤ hρ.isHermitian.eigenvalues i * energy (star B * A * B) v :=
        mul_le_mul_of_nonneg_left hv hdi

private lemma sum_krausProduct_one {M : ι → Bool → Matrix n n ℂ} (hM : IsKrausFamily M) :
    ∑ s : ι → Bool, star (krausProduct hM s) * krausProduct hM s = 1 := by
  have h := sum_krausProduct_const hM (1 : Matrix n n ℂ)
    (fun r σ => ⟨Commute.one_left _, Commute.one_left _⟩)
  simpa only [mul_one] using h

private lemma sum_krausProduct_signedHamiltonian
    {M : ι → Bool → Matrix n n ℂ} (hM : IsKrausFamily M) (copy : β → Option ι)
    (T₀ : β → Matrix n n ℂ) (T : β → Bool → Matrix n n ℂ)
    (h₀ : ∀ b, copy b = none → ∀ r σ, Commute (T₀ b) (M r σ) ∧ Commute (T₀ b) (star (M r σ)))
    (h₁ : ∀ b r, copy b = some r → ∀ r', r' ≠ r → ∀ σ σ',
      Commute (T b σ) (M r' σ') ∧ Commute (T b σ) (star (M r' σ'))) :
    ∑ s : ι → Bool,
        star (krausProduct hM s) * signedHamiltonian copy T₀ T s * krausProduct hM s =
      (∑ b, T₀ b) +
        ∑ r, ∑ b with copy b = some r, (∑ σ, star (M r σ) * T b σ * M r σ - T₀ b) := by
  have h1 :
      ∑ s : ι → Bool,
          star (krausProduct hM s) * signedHamiltonian copy T₀ T s * krausProduct hM s =
        ∑ b : β, ∑ s : ι → Bool,
          star (krausProduct hM s) *
            (match copy b with | none => T₀ b | some r => T b (s r)) *
            krausProduct hM s := by
    simp only [signedHamiltonian, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have h2 : ∀ b : β,
      (∑ s : ι → Bool,
          star (krausProduct hM s) *
            (match copy b with | none => T₀ b | some r => T b (s r)) *
            krausProduct hM s) =
        T₀ b + ∑ r : ι, if copy b = some r then
          (∑ σ, star (M r σ) * T b σ * M r σ - T₀ b) else 0 := by
    intro b
    cases hcopy : copy b with
    | none =>
      have hzero : (∑ r : ι, if (none : Option ι) = some r then
          (∑ σ, star (M r σ) * T b σ * M r σ - T₀ b) else 0) = 0 := by
        simp
      rw [hzero, add_zero]
      exact sum_krausProduct_const hM (T₀ b) (h₀ b hcopy)
    | some r =>
      have hsum : (∑ r' : ι, if (some r : Option ι) = some r' then
          (∑ σ, star (M r' σ) * T b σ * M r' σ - T₀ b) else 0) =
          ∑ σ, star (M r σ) * T b σ * M r σ - T₀ b := by
        simp
      have hcancel : T₀ b + (∑ σ, star (M r σ) * T b σ * M r σ - T₀ b) =
          ∑ σ, star (M r σ) * T b σ * M r σ := by
        abel
      rw [hsum, hcancel]
      exact sum_krausProduct hM r (T b) (h₁ b r hcopy)
  rw [h1]
  trans (∑ b : β, (T₀ b +
      ∑ r : ι, if copy b = some r then (∑ σ, star (M r σ) * T b σ * M r σ - T₀ b) else 0))
  · exact Finset.sum_congr rfl fun b _ => h2 b
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_filter]

/-- If all signed Hamiltonians have ground-state energy at least `E`, then the total change of the
energy of the density matrix `ρ` under the Kraus operators of the copies is at least
`E - Tr (ρ ∑ T₀)`. -/
theorem le_sum_energyChange {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    {M : ι → Bool → Matrix n n ℂ} (hM : IsKrausFamily M) (copy : β → Option ι)
    (T₀ : β → Matrix n n ℂ) (T : β → Bool → Matrix n n ℂ)
    (h₀ : ∀ b, copy b = none → ∀ r σ, Commute (T₀ b) (M r σ) ∧ Commute (T₀ b) (star (M r σ)))
    (h₁ : ∀ b r, copy b = some r → ∀ r', r' ≠ r → ∀ σ σ',
      Commute (T b σ) (M r' σ') ∧ Commute (T b σ) (star (M r' σ')))
    (hherm₀ : ∀ b, (T₀ b).IsHermitian) (hherm : ∀ b σ, (T b σ).IsHermitian) {E : ℝ}
    (hE : ∀ s, E ≤ groundEnergy (signedHamiltonian copy T₀ T s)) :
    E - (ρ * ∑ b, T₀ b).trace.re ≤
      ∑ r, (ρ * ∑ b with copy b = some r,
        (∑ σ, star (M r σ) * T b σ * M r σ - T₀ b)).trace.re := by
  have hsum_le :
      ∑ s : ι → Bool, E * (ρ * (star (krausProduct hM s) * krausProduct hM s)).trace.re ≤
        ∑ s : ι → Bool,
          (ρ * (star (krausProduct hM s) * signedHamiltonian copy T₀ T s *
            krausProduct hM s)).trace.re :=
    Finset.sum_le_sum fun s _ =>
      mul_trace_re_le_of_le_groundEnergy hρ (krausProduct hM s) (signedHamiltonian copy T₀ T s)
        (hE s)
  have hlhs :
      (∑ s : ι → Bool, E * (ρ * (star (krausProduct hM s) * krausProduct hM s)).trace.re) = E := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum,
      sum_krausProduct_one hM, Matrix.mul_one, htr]
    simp
  have hrhs :
      (∑ s : ι → Bool,
          (ρ * (star (krausProduct hM s) * signedHamiltonian copy T₀ T s *
            krausProduct hM s)).trace.re) =
        (ρ * ∑ b, T₀ b).trace.re +
          ∑ r, (ρ * ∑ b with copy b = some r,
            (∑ σ, star (M r σ) * T b σ * M r σ - T₀ b)).trace.re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum,
      sum_krausProduct_signedHamiltonian hM copy T₀ T h₀ h₁,
      Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    congr 1
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [hlhs, hrhs] at hsum_le
  linarith

end HoneycombXXZ
