-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SymmetryBreakingAuxFlip
public import HoneycombXXZ.SymmetryBreakingAuxState
public import HoneycombXXZ.SymmetryBreakingAuxLimit

/-!
# The two states of the vectors `Ω ± ψ`

Here `ψ` is the limit of the vectors `M_R Ω`. The observables that are odd under the spin flip have
expectation zero, and what remains is `ω((1 ± M_R) τ_u (1 ± M_R)) → ± 2 m`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

variable {Δ : ℝ} {a : Comp} {ω : State}

theorem expect_ballMean (h : ∀ u, ω (staggeredAt a u) = 0) (R : ℕ) : ω (ballMean a R) = 0 := by
  rw [ballMean, map_smul, map_sum, Finset.sum_eq_zero fun u _ => h u, smul_zero]

theorem expect_ballMean_mul (h : ∀ u v w, ω (staggeredAt a u * staggeredAt a v * staggeredAt a w) = 0)
    (R : ℕ) (u : Site) : ω (ballMean a R * staggeredAt a u * ballMean a R) = 0 := by
  rw [ballMean, smul_mul_assoc, smul_mul_smul_comm, map_smul, Finset.sum_mul, Finset.sum_mul_sum,
    map_sum, Finset.sum_eq_zero, smul_zero]
  intro v _
  rw [map_sum]
  exact Finset.sum_eq_zero fun w _ => h v u w

theorem tendsto_ballMean_sq {m : ℝ} (hm : IsOrderParameter ω a m) :
    Tendsto (fun R => ω (ballMean a R * ballMean a R)) atTop (𝓝 (m : ℂ)) := by
  refine Tendsto.congr (fun R => ?_) hm
  rw [ballMean, smul_mul_smul_comm, map_smul, smul_eq_mul, ← mul_inv, ← sq, ← sq, div_eq_inv_mul]

/-- **The state of the vector `Ω + s ψ`** for a sign `s`. -/
theorem IsInfraredState.exists_broken_state (hω : IsInfraredState Δ a ω) (hg : 0 < a.coupling Δ)
    (hodd : ∀ u v w, ω (staggeredAt a u) = 0 ∧
      ω (staggeredAt a u * staggeredAt a v * staggeredAt a w) = 0)
    {m : ℝ} (hm : IsOrderParameter ω a m) (hpos : 0 < m) {s : ℝ} (hs : s * s = 1) :
    ∃ ω' : State, (∀ A, 0 ≤ ω' (star A * commutatorH Δ A)) ∧
      ∀ u, ω' (staggeredAt a u) = ((s * (2 * m / (1 + m)) : ℝ) : ℂ) := by
  obtain ⟨ν, D, hD⟩ := hω.exists_jointSpectralMeasure
  have hatom : (atomMass ν D : ℂ) = m := tendsto_nhds_unique (hω.isOrderParameter hg hD) hm
  have hs' : (s : ℂ) * s = 1 := by rw [← Complex.ofReal_mul, hs, Complex.ofReal_one]
  have hM0 := expect_ballMean fun u => (hodd u u u).1
  have hM2 := tendsto_ballMean_sq hm
  -- the vectors `M_R Ω` converge
  obtain ⟨ψ, hψ⟩ := cauchySeq_tendsto_of_complete (hω.cauchySeq_ballMean hD)
  let N : ℕ → LocalAlgebra := fun R => 1 + (s : ℂ) • ballMean a R
  have hstar : ∀ R, star (N R) = N R := fun R => by
    simp only [N, star_add, star_one, star_smul, star_ballMean, Complex.star_def,
      Complex.conj_ofReal]
  have hN : Tendsto (fun R => gnsVector ω (N R)) atTop (𝓝 (gnsVector ω 1 + (s : ℂ) • ψ)) := by
    refine (tendsto_const_nhds.add (hψ.const_smul (s : ℂ))).congr fun R => ?_
    simp only [N, map_add, map_smul]
  have hone : Tendsto (fun R => ω (star (N R) * N R)) atTop (𝓝 ((1 + m : ℝ) : ℂ)) := by
    rw [Complex.ofReal_add, Complex.ofReal_one]
    refine (tendsto_const_nhds.add hM2).congr fun R => ?_
    have h1 : N R * N R = 1 + (s : ℂ) • ballMean a R + (s : ℂ) • ballMean a R
        + ((s : ℂ) * s) • (ballMean a R * ballMean a R) := by
      simp only [N, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm]
      abel
    rw [hstar, h1, hs', one_smul, map_add, map_add, map_add, map_smul, hM0, ω.map_one, smul_zero,
      add_zero, add_zero]
  have hH : Tendsto (fun R => gnsVector ω (commutatorH Δ (N R))) atTop (𝓝 0) := by
    have h1 := (hω.tendsto_commutatorH_ballMean hg hD).const_smul (s : ℂ)
    rw [smul_zero] at h1
    refine h1.congr fun R => ?_
    have h2 : commutatorH Δ (1 : LocalAlgebra) = 0 := by
      have h3 := commutatorH_mul Δ 1 1
      simp only [one_mul, mul_one] at h3
      exact left_eq_add.mp h3
    simp only [N]
    rw [commutatorH_add, commutatorH_smul, h2, zero_add, map_smul]
  obtain ⟨ω', hground, hlim⟩ := hω.exists_state_of_tendsto (by positivity) hN hone hH
  refine ⟨ω', hground, fun u => ?_⟩
  -- the staggered magnetization
  have h1 := hω.tendsto_staggered_ballMean hg hD u
  rw [hatom] at h1
  have h2 : Tendsto (fun R => ω (ballMean a R * staggeredAt a u)) atTop (𝓝 (m : ℂ)) := by
    have h3 := (Complex.continuous_conj.tendsto _).comp h1
    rw [Complex.conj_ofReal] at h3
    refine h3.congr fun R => ?_
    have h4 := ω.conj_star_mul (staggeredAt a u) (ballMean a R)
    rw [star_staggeredAt, star_ballMean] at h4
    exact h4
  have h5 : Tendsto (fun R => ω (star (N R) * (staggeredAt a u * N R))) atTop
      (𝓝 ((s : ℂ) * m + (s : ℂ) * m)) := by
    refine ((h1.const_mul (s : ℂ)).add (h2.const_mul (s : ℂ))).congr fun R => ?_
    have h6 : N R * (staggeredAt a u * N R) = staggeredAt a u
        + (s : ℂ) • (staggeredAt a u * ballMean a R) + (s : ℂ) • (ballMean a R * staggeredAt a u)
        + ((s : ℂ) * s) • (ballMean a R * staggeredAt a u * ballMean a R) := by
      simp only [N, add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_smul,
        smul_add, mul_assoc]
      abel
    rw [hstar, h6, hs', one_smul, map_add, map_add, map_add, map_smul, map_smul, (hodd u u u).1,
      expect_ballMean_mul fun u v w => (hodd u v w).2, zero_add, add_zero, smul_eq_mul, smul_eq_mul]
  have h7 := tendsto_nhds_unique (hlim (staggeredAt a u)) h5
  have h8 : ((1 + m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine mul_left_cancel₀ h8 (h7.trans ?_)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  field_simp
  ring

end HoneycombXXZ
