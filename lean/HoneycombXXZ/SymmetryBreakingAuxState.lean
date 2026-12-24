-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.InfraredState

/-!
# States of vectors in the GNS space

Let `N_R` be local observables such that the vectors `N_R Ω` converge, with `‖N_R Ω‖² → c > 0`, and
`[H, N_R] Ω → 0`. Then `A ↦ lim ω(N_R* A N_R) / c` is a state, and it is a ground state.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Filter Topology

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- The left multiplication by a local observable is bounded on the GNS space. -/
theorem exists_left_bound (ω : State) (A : LocalAlgebra) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B, ‖gnsVector ω (A * B)‖ ≤ K * ‖gnsVector ω B‖ := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  refine ⟨‖M‖, norm_nonneg M, fun B => ?_⟩
  -- `‖M‖² - M* M` is a square
  obtain ⟨N, hN⟩ : ∃ N : Op X, algebraMap ℝ (Op X) (‖M‖ ^ 2) - star M * M = star N * N := by
    open scoped MatrixOrder in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (sub_nonneg.mpr (CStarAlgebra.star_mul_le_algebraMap_norm_sq M))
  have h1 : ofLocal X (algebraMap ℝ (Op X) (‖M‖ ^ 2)) = ((‖M‖ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (Op X), Algebra.algebraMap_eq_smul_one, map_smul,
      _root_.map_one]
    rfl
  have h2 : star (ofLocal X N * B) * (ofLocal X N * B) =
      ((‖M‖ ^ 2 : ℝ) : ℂ) • (star B * B) - star (ofLocal X M * B) * (ofLocal X M * B) := by
    have h3 : star (ofLocal X N) * ofLocal X N =
        ((‖M‖ ^ 2 : ℝ) : ℂ) • 1 - star (ofLocal X M) * ofLocal X M := by
      rw [← map_star, ← map_mul, ← hN, map_sub, h1, map_mul, map_star]
    calc star (ofLocal X N * B) * (ofLocal X N * B)
        = star B * (star (ofLocal X N) * ofLocal X N) * B := by rw [star_mul]; noncomm_ring
      _ = star B * (((‖M‖ ^ 2 : ℝ) : ℂ) • 1) * B
            - star B * (star (ofLocal X M) * ofLocal X M) * B := by rw [h3]; noncomm_ring
      _ = _ := by
        rw [mul_smul_comm, mul_one, smul_mul_assoc, star_mul]
        noncomm_ring
  have h4 := (Complex.nonneg_iff.mp (ω.nonneg (ofLocal X N * B))).1
  rw [h2, map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
    ← norm_gnsVector_sq, ← norm_gnsVector_sq] at h4
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  linarith

/-- **The state of a limit vector.** -/
theorem IsInfraredState.exists_state_of_tendsto {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsInfraredState Δ a ω) {N : ℕ → LocalAlgebra} {Ψ : GNS ω} {c : ℝ} (hc : 0 < c)
    (hN : Tendsto (fun R => gnsVector ω (N R)) atTop (𝓝 Ψ))
    (hone : Tendsto (fun R => ω (star (N R) * N R)) atTop (𝓝 (c : ℂ)))
    (hH : Tendsto (fun R => gnsVector ω (commutatorH Δ (N R))) atTop (𝓝 0)) :
    ∃ ω' : State, (∀ A, 0 ≤ ω' (star A * commutatorH Δ A)) ∧
      ∀ A, Tendsto (fun R => ω (star (N R) * (A * N R))) atTop (𝓝 ((c : ℂ) * ω' A)) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hcinv : (0 : ℂ) ≤ (c : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hc.le)
  -- the vectors `A N_R Ω` converge
  have hex : ∀ A, ∃ χ : GNS ω, Tendsto (fun R => gnsVector ω (A * N R)) atTop (𝓝 χ) := by
    intro A
    obtain ⟨K, -, hb⟩ := exists_left_bound ω A
    refine cauchySeq_tendsto_of_complete ?_
    have h1 := hN.cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at h1 ⊢
    have h2 := h1.const_mul K
    rw [mul_zero] at h2
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h2
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, ← mul_sub]
    exact hb _
  choose χ hχ using hex
  have hlim : ∀ A, Tendsto (fun R => ω (star (N R) * (A * N R))) atTop (𝓝 ⟪Ψ, χ A⟫_ℂ) := fun A => by
    simpa only [inner_gnsVector] using hN.inner (𝕜 := ℂ) (hχ A)
  -- the limit functional
  let F : LocalAlgebra →ₗ[ℂ] ℂ :=
    { toFun := fun A => (c : ℂ)⁻¹ * ⟪Ψ, χ A⟫_ℂ
      map_add' := fun A B => by
        have h1 : ⟪Ψ, χ (A + B)⟫_ℂ = ⟪Ψ, χ A⟫_ℂ + ⟪Ψ, χ B⟫_ℂ := by
          refine tendsto_nhds_unique (hlim (A + B)) (((hlim A).add (hlim B)).congr fun R => ?_)
          rw [← map_add, add_mul, mul_add]
        rw [h1, mul_add]
      map_smul' := fun z A => by
        have h1 : ⟪Ψ, χ (z • A)⟫_ℂ = z * ⟪Ψ, χ A⟫_ℂ := by
          refine tendsto_nhds_unique (hlim (z • A)) (((hlim A).const_mul z).congr fun R => ?_)
          rw [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
        rw [h1, RingHom.id_apply, smul_eq_mul]
        ring }
  have hF : ∀ A, (c : ℂ) * F A = ⟪Ψ, χ A⟫_ℂ := fun A => mul_inv_cancel_left₀ hc' _
  have hF1 : F 1 = 1 := by
    have h1 : ⟪Ψ, χ 1⟫_ℂ = c :=
      tendsto_nhds_unique (hlim 1) (hone.congr fun R => by rw [one_mul])
    change (c : ℂ)⁻¹ * ⟪Ψ, χ 1⟫_ℂ = 1
    rw [h1, inv_mul_cancel₀ hc']
  have hFpos : ∀ A, 0 ≤ F (star A * A) := fun A => by
    refine mul_nonneg hcinv (ge_of_tendsto' (hlim (star A * A)) fun R => ?_)
    have h1 : star (N R) * (star A * A * N R) = star (A * N R) * (A * N R) := by
      rw [star_mul]
      noncomm_ring
    rw [h1]
    exact ω.nonneg _
  refine ⟨⟨F, hF1, hFpos⟩, fun A => ?_, fun A => ?_⟩
  · -- the energy of a local change
    obtain ⟨K, -, hb⟩ := exists_left_bound ω A
    have h1 : Tendsto (fun R => gnsVector ω (A * commutatorH Δ (N R))) atTop (𝓝 0) := by
      have h2 := hH.norm.const_mul K
      rw [norm_zero, mul_zero] at h2
      exact squeeze_zero_norm (fun R => hb _) h2
    have h2 : Tendsto (fun R => ω (star (A * N R) * (A * commutatorH Δ (N R)))) atTop (𝓝 0) := by
      have h3 := (hχ A).inner (𝕜 := ℂ) h1
      rw [inner_zero_right] at h3
      simpa only [inner_gnsVector] using h3
    have h4 := (hlim (star A * commutatorH Δ A)).add h2
    rw [add_zero] at h4
    refine mul_nonneg hcinv (ge_of_tendsto' h4 fun R => ?_)
    have h5 : star (N R) * (star A * commutatorH Δ A * N R)
        + star (A * N R) * (A * commutatorH Δ (N R)) =
          star (A * N R) * commutatorH Δ (A * N R) := by
      rw [commutatorH_mul, star_mul]
      noncomm_ring
    rw [← map_add, h5]
    exact hω.nonneg _
  · change Tendsto _ _ (𝓝 ((c : ℂ) * F A))
    rw [hF]
    exact hlim A

end HoneycombXXZ
