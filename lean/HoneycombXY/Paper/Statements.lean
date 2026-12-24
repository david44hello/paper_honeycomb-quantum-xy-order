-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs
public import HoneycombXY.SSBAndTorus
public import HoneycombXY.GaussianDomination
public import HoneycombXY.KrausAndC6v
public import HoneycombXY.Stieltjes
public import HoneycombXY.BandDiagonalWeights
public import HoneycombXY.StaggeredAndGeometry
public import HoneycombXY.StripMPSEnergy
public import HoneycombXY.ContractionAndCayley
public import HoneycombXY.SchurAndOrderedGap
public import HoneycombXY.ContinuousIntervals
public import HoneycombXY.HalfLineTail
public import HoneycombXY.C6vSU2Marshall
public import HoneycombXY.HexagonExcitation
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-!
# Formal Paper Statements for `HoneycombXY`

States and exports the verified proofs of the numbered theorems, propositions,
lemmas, remarks, and key algebraic identities of *The Spin-1/2 Honeycomb Quantum
XY Model Has Zero-Temperature Magnetic Order, Shrinking the 1989 XXZ Gap*.
-/

namespace HoneycombXY.Paper

open scoped Matrix BigOperators ComplexOrder
open HoneycombXY

/-- **Section 1.1:** Passing from `m_a²(ω) > 0` to spontaneous symmetry breaking
in the GNS inner-product framework. The normalized vectors
`Ψ_± = (Ω ± ψ) / √(1 + m²)` have unit norm and opposite nonzero spontaneous
staggered magnetizations `± 2 m² / (1 + m²)`. -/
theorem sec_1_1_ssb_from_lro
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : GNSSSBData H) :
    let c : ℝ := 1 / Real.sqrt (1 + D.mSq)
    let Ψp : H := c • (D.Ω + D.ψ)
    let Ψm : H := c • (D.Ω - D.ψ)
    ‖Ψp‖ ^ 2 = 1 ∧
    ‖Ψm‖ ^ 2 = 1 ∧
    inner ℝ Ψp (D.D0 Ψp) = (2 * D.mSq) / (1 + D.mSq) ∧
    inner ℝ Ψm (D.D0 Ψm) = -((2 * D.mSq) / (1 + D.mSq)) ∧
    inner ℝ Ψp (D.D0 Ψp) > 0 ∧
    inner ℝ Ψm (D.D0 Ψm) < 0 :=
  sec_1_1_ssb_from_lro_proof D

/-- **Remark 2.1:** Finite-torus obstruction to simultaneous `C₃` symmetry and
zero-twist reflection positivity. In any `C₃`-invariant additive period lattice
`P ⊆ ℝ²` with a shortest positive normal period `(L, 0) ∈ P`, the `120°`-rotated
period `(-L/2, √3 L / 2)` lies in `P`, whereas the pure tangential vector
`(0, √3 L / 2)` cannot lie in `P`. -/
theorem rem_2_1_torus_obstruction
    (P : AddSubgroup (ℝ × ℝ))
    (hC3 : ∀ v ∈ P, rot120 v ∈ P)
    (L : ℝ) (hL_pos : 0 < L)
    (hL_mem : (L, (0 : ℝ)) ∈ P)
    (hL_min : ∀ x : ℝ, 0 < x → (x, (0 : ℝ)) ∈ P → L ≤ x) :
    (-L / 2, Real.sqrt 3 * L / 2) ∈ P ∧
    (0, Real.sqrt 3 * L / 2) ∉ P :=
  rem_2_1_torus_obstruction_proof P hC3 L hL_pos hL_mem hL_min

/-- **Theorem 2.2 (Step 1):** Pure combinatorial core of the finite cyclic strip
inequality. For any finite alphabet `Alph`, any `M ≥ 1`, and any functional
`p : (Fin (2M) → Alph) → ℝ` satisfying the antipodal reflection-positivity
inequality `p(w) ≤ (1/2)(p(w^(L)) + p(w^(R)))` across every antipodal cut,
`p(w) ≤ (1 / (2M)) ∑_j p(const (w j))`. -/
theorem thm_2_2_cyclic_strip_ineq
    {Alph : Type*} [Fintype Alph] [DecidableEq Alph]
    {M : ℕ} (hM : 0 < M)
    (p : (Fin (2 * M) → Alph) → ℝ)
    (hRP : ∀ (w : Fin (2 * M) → Alph) (k : Fin (2 * M)),
      p w ≤ (p (leftReflectAt hM k w) + p (rightReflectAt hM k w)) / 2)
    (w : Fin (2 * M) → Alph) :
    p w ≤ (∑ j : Fin (2 * M), p (fun _ => w j)) / ((2 * M : ℕ) : ℝ) :=
  thm_2_2_cyclic_strip_ineq_proof hM p hRP w

/-- **Theorem 2.2:** Bulk Gaussian Domination on the Honeycomb Lattice
(`e₀(h) ≥ e₀(0)` for every periodic real site field `h`), proved via the penalized
functional `M_ε = sup_h (p(h) - ε D_bond(h))` and `ε ↓ 0`. -/
theorem thm_2_2_bulk_gdom
    {Field : Type*} (S : BulkFieldSystem Field) (h : Field) :
    -S.p h ≥ -S.p S.zero :=
  thm_2_2_bulk_gdom_proof S h

/-- **Theorem 3.1:** Local Variational Inequality, Zero-Mode Elimination, and
Two-Band Momentum-Space Infrared Bound.
Proves exact Kraus trace-preservation algebra, the small-`t` variational inequality
and complex-scaling quadratic bound, zero-mode elimination `μ_F({0}) = 0` and the
inverse-moment bound `∫ E⁻¹ dμ_F ≤ κ / (2g)`, and the exact Bloch Laplacian
spectrum yielding `m_{-1}^{(s)}(k) ≤ χ̄_s(k) / 2` away from `y_s(k) = 1`. -/
theorem thm_3_1_kraus_ir_bound
    (K : KrausIRData) :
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
        ≤ chiBar K.g s k1 k2 / 2) :=
  thm_3_1_kraus_ir_bound_proof K

/-- **Lemma 3.2:** `C_{6v}`-Averaging Reduction. The `C_{6v}`-averaged state
preserves stationarity, perturbative positivity, uniform bond energy `(2/3) ε₀`,
the linear Kraus variational inequality, and the squared Néel order parameter. -/
theorem lem_3_2_c6v_averaging
    {Obs Field : Type*} (S : C6vStateData Obs Field) :
    let ωBar : Obs → ℂ := fun O => (∑ γ : DihedralGroup 6, S.ω γ O) / 12
    let ballBar : ℕ → ℝ := fun R => (∑ γ : DihedralGroup 6, S.ballSeq γ R) / 12
    (∀ O, ωBar (S.commH O) = 0) ∧
    (∀ O, 0 ≤ (ωBar (S.pertOp O)).re) ∧
    (∀ α : Fin 3, ωBar (S.bondOp α) = (((2 / 3 : ℝ) * S.ε0 : ℝ) : ℂ)) ∧
    (∀ h B, 0 ≤ (ωBar (S.pertOp B)).re - 2 * S.g * (ωBar (S.sourceOp h B)).re
      + (S.g / 2) * S.kappa h) ∧
    Filter.Tendsto ballBar Filter.atTop (nhds S.mSq) :=
  lem_3_2_c6v_averaging_proof S

/-- **Section 4 (Double Commutators):** Exact two-site spin-1/2 double commutator
identities and the isotropic `Δ = 1` reduction `D^{(s)}(k) = -(4/3) ε₀ (1 + y_s)`. -/
theorem eq_4_2_double_commutator (Δ y cX cZ ε0 : ℝ) :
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
    (doubleCommZ y ((2 / 9 : ℝ) * ε0) = -(4 / 3 : ℝ) * ε0 * (1 + y)) :=
  eq_4_2_double_commutator_proof Δ y cX cZ ε0

/-- **Theorem 4.1:** Exact `J = 3` Stieltjes Factorization, Moment Cap, Optimal
Two-Node Saturation, and Two-Band Sum Rule. -/
theorem thm_4_1_stieltjes_j3_and_sumrule :
    (∀ ξ₁ ξ₂ : ℝ, 0 < ξ₁ → 0 < ξ₂ →
      0 < stieltjesJ3Lambda ξ₁ ξ₂ ∧
      (∀ x : ℝ, stieltjesJ3Poly ξ₁ ξ₂ x
        = stieltjesJ3Lambda ξ₁ ξ₂ - x
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * x ^ 2
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * x ^ 4
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * x ^ 6) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ stieltjesJ3Poly ξ₁ ξ₂ x) ∧
      (∀ x : ℝ, 0 ≤ x →
        stieltjesJ3Lambda ξ₁ ξ₂ * (1 - x * stieltjesJ3Q ξ₁ ξ₂ x) ^ 2
          ≤ stieltjesJ3Poly ξ₁ ξ₂ x) ∧
      (∀ E : ℝ, 0 ≤ E →
        stieltjesJ3Lambda ξ₁ ξ₂ * (E * stieltjesJ3Q ξ₁ ξ₂ E ^ 2 - 2 * stieltjesJ3Q ξ₁ ξ₂ E)
          ≤ -1 + stieltjesJ3Alpha1 ξ₁ ξ₂ * E
            + stieltjesJ3Alpha3 ξ₁ ξ₂ * E ^ 3
            + stieltjesJ3Alpha5 ξ₁ ξ₂ * E ^ 5)) ∧
    (∀ (ξ₁ ξ₂ A : ℝ) (μ : MeasureTheory.Measure ℝ),
      0 < ξ₁ → 0 < ξ₂ →
      (∀ᵐ E ∂μ, 0 < E) →
      MeasureTheory.Integrable (fun E => E⁻¹) μ →
      MeasureTheory.Integrable (fun _ => (1 : ℝ)) μ →
      MeasureTheory.Integrable (fun E => E) μ →
      MeasureTheory.Integrable (fun E => E ^ 3) μ →
      MeasureTheory.Integrable (fun E => E ^ 5) μ →
      (∫ E, E⁻¹ ∂μ) ≤ A →
      (∫ _ : ℝ, (1 : ℝ) ∂μ)
        ≤ stieltjesJ3Lambda ξ₁ ξ₂ * A
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * (∫ E, E ∂μ)
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * (∫ E, E ^ 3 ∂μ)
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * (∫ E, E ^ 5 ∂μ)) ∧
    (∀ A m₁ m₃ m₅ : ℝ, 0 ≤ A → 0 ≤ m₁ → 0 ≤ m₃ → 0 ≤ m₅ →
      let D₁ := A * m₃ - m₁ ^ 2
      let D₂ := m₁ * m₅ - m₃ ^ 2
      0 < D₁ → 0 < D₂ →
      let p := Real.sqrt (D₂ / D₁)
      let σ := Real.sqrt ((A * m₅ - m₁ * m₃) / D₁ + 2 * p)
      4 * p < σ ^ 2 ∧
      ∃ ξ₁ ξ₂ : ℝ, 0 < ξ₁ ∧ ξ₁ < ξ₂ ∧ ξ₁ + ξ₂ = σ ∧ ξ₁ * ξ₂ = p ∧
        stieltjesJ3Lambda ξ₁ ξ₂ * A
          + stieltjesJ3Alpha1 ξ₁ ξ₂ * m₁
          + stieltjesJ3Alpha3 ξ₁ ξ₂ * m₃
          + stieltjesJ3Alpha5 ξ₁ ξ₂ * m₅
        = (m₁ + A * p) / σ) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (mSq L_W : ℝ) (w S cap : Bool → Ω → ℝ),
      (∀ s, MeasureTheory.Integrable (fun k => w s k * S s k) μ) →
      (∀ s, MeasureTheory.Integrable (fun k => max 0 (w s k) * cap s k) μ) →
      (∀ s k, 0 ≤ S s k) →
      (∀ s k, S s k ≤ cap s k) →
      L_W = mSq + (1 / 2 : ℝ) * ((∫ k, w true k * S true k ∂μ)
        + (∫ k, w false k * S false k ∂μ)) →
      mSq ≥ L_W - (1 / 2 : ℝ) * ((∫ k, max 0 (w true k) * cap true k ∂μ)
        + (∫ k, max 0 (w false k) * cap false k ∂μ))) :=
  thm_4_1_stieltjes_j3_and_sumrule_proof

/-- **Proposition 4.2:** `J = 2` Stieltjes No-Go and All-Order Even-`J` Parity Theorem. -/
theorem prop_4_2_stieltjes_nogo :
    (∀ (A B C lam α₁ α₃ : ℝ), 0 < A → 0 < B → B ^ 2 ≤ A * C →
      (∀ x : ℝ, 0 ≤ x → 0 ≤ lam - x + α₁ * x ^ 2 + α₃ * x ^ 4) →
      0 ≤ α₃ ∧ Real.sqrt (A * B) ≤ lam * A + α₁ * B + α₃ * C) ∧
    (∀ (k : ℕ) (Q : EvenJQuadratureData k) (lam : ℝ) (α : Fin (2 * k) → ℝ),
      (∀ x : ℝ, 0 ≤ x →
        0 ≤ lam - x + ∑ r : Fin (2 * k), α r * x ^ (2 * r.val + 2)) →
      (∀ rLast : Fin (2 * k), rLast.val + 1 = 2 * k → 0 ≤ α rLast) ∧
      (∑ j : Fin Q.m, Q.w j * Real.sqrt (Q.t j))
        ≤ lam * Q.A + ∑ r : Fin (2 * k), α r * Q.mom r) :=
  prop_4_2_stieltjes_nogo_proof

/-- **Proposition 4.3:** Characterization of Band-Diagonal 2D Honeycomb Weights
over `ℝ[z₁^{±1}, z₂^{±1}]`, together with real cosine-polynomial evaluation for
inversion-even coefficients. -/
theorem prop_4_3_band_diagonal_weights
    (W : Matrix (Fin 2) (Fin 2) Laurent2D)
    (h00 : laurentStar (W 0 0) = W 0 0)
    (h11 : laurentStar (W 1 1) = W 1 1)
    (h10 : W 1 0 = laurentStar (W 0 1)) :
    (W * laurentA = laurentA * W ↔
      ∃ φ₀ φ₁ : Laurent2D,
        laurentStar φ₀ = φ₀ ∧
        laurentStar φ₁ = φ₁ ∧
        W = φ₀ • (1 : Matrix (Fin 2) (Fin 2) Laurent2D) + φ₁ • laurentA) ∧
    (∀ φ : Laurent2D, laurentStar φ = φ →
      ∀ k1 k2 : ℝ, evalLaurent φ k1 k2 = (evalCosine φ k1 k2 : ℂ)) :=
  prop_4_3_band_diagonal_weights_proof W h00 h11 h10

/-- **Section 5.1:** Exact staggered-frame pullback, skew-symmetry of `J_y`,
global `π/2` spin-rotation Hamiltonian identity, single-bond XXZ spectral bounds
and width, and brick-wall strip-MPS seam-gate disjointness for even `W ≥ 4`. -/
theorem sec_5_1_staggered_frame_and_geometry (Δ : ℝ) :
    (bondOddY.conjTranspose * bondHam Δ * bondOddY
      = (-(1 / 4 : ℂ)) •
        (kron2 pauliX pauliX
          + kron2 skewJy skewJy
          + (Δ : ℂ) • kron2 pauliZ pauliZ)) ∧
    (skewJy.transpose = -skewJy) ∧
    (0 ≤ Δ →
      ((1 / 2 : ℂ) • (bondRotX.conjTranspose * bondHam Δ * bondRotX
        + bondRotY.conjTranspose * bondHam Δ * bondRotY))
      = (((1 + Δ) / 2 : ℝ) : ℂ) • bondHam (2 / (1 + Δ))) ∧
    (0 ≤ Δ →
      let lmin := -(2 + Δ) / 4
      let lmax := max (Δ / 4) ((2 - Δ) / 4)
      (∀ v : Fin 2 × Fin 2 → ℂ,
        (lmin : ℝ) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (bondHam Δ).mulVec v).re ∧
        (star v ⬝ᵥ (bondHam Δ).mulVec v).re ≤ (lmax : ℝ) * (star v ⬝ᵥ v).re) ∧
      max |lmin| |lmax| = (2 + Δ) / 4 ∧
      lmax - lmin = max (1 : ℝ) ((1 + Δ) / 2)) ∧
    (seamGateSupport.card = 8 ∧
      (∀ u ∈ seamGateSupport, -2 ≤ u.2 ∧ u.2 ≤ 1) ∧
      (∀ W : ℤ, 4 ≤ W →
        ∀ u ∈ seamGateSupport, ∀ v ∈ seamGateSupport,
          (u.1, u.2 + W) ≠ v)) :=
  sec_5_1_staggered_frame_and_geometry_proof Δ

/-- **Theorem 5.1:** Honeycomb Strip-MPS Thermodynamic Energy Certificate
(general `Δ ≥ 0` bound, isotropic specialization and optimal `L_patch*`, exact
affine ceilings on `[0, 1]` and `[1, ∞)`, and `π/2`-rotation energy inequality). -/
theorem thm_5_1_strip_mps_energy (S : StripMPSData) :
    let eRef (Δ : ℝ) := (S.eX + S.eY + Δ * S.eZ) + S.ρX + S.ρY + Δ * S.ρZ
    (∀ Δ : ℝ, 0 ≤ Δ →
      S.ε0 Δ ≤ eRef Δ
        + (3 * (2 + Δ) / 4) * ((S.Lpatch : ℝ) + 5) * S.δch
        + (12 * max (1 : ℝ) ((1 + Δ) / 2)) / (S.Lpatch : ℝ)) ∧
    (S.ε0 1 ≤ eRef 1
      + (9 / 4 : ℝ) * ((S.Lpatch : ℝ) + 5) * S.δch
      + 12 / (S.Lpatch : ℝ)) ∧
    (0 < S.δch →
      ∀ L : ℝ, 0 < L →
        (9 / 4 : ℝ) * Real.sqrt (16 / (3 * S.δch)) * S.δch
          + 12 / Real.sqrt (16 / (3 * S.δch))
        ≤ (9 / 4 : ℝ) * L * S.δch + 12 / L) ∧
    (∀ rIso : ℝ,
      S.ρX + S.ρY + S.ρZ
        + (9 / 4 : ℝ) * ((S.Lpatch : ℝ) + 5) * S.δch
        + 12 / (S.Lpatch : ℝ) ≤ rIso →
      (∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 →
        S.ε0 Δ ≤ (S.eX + S.eY + rIso) + Δ * S.eZ) ∧
      (∀ Δ : ℝ, 1 ≤ Δ →
        S.ε0 Δ ≤ (S.eX + S.eY) + Δ * (S.eZ + rIso))) ∧
    (∀ Δ : ℝ, 0 ≤ Δ → Δ < 1 →
      S.ε0 Δ ≤ ((1 + Δ) / 2) * S.ε0 (2 / (1 + Δ))) :=
  thm_5_1_strip_mps_energy_proof S

/-- **Lemma 5.2:** Exact Fixed-Point Contraction, Channel-Defect, and
Cayley-Inverse Bounds. -/
theorem lem_5_2_contraction_and_cayley
    {n : ℕ} (C : ContractionNormData n) :
    let bi := (C.normR_F + C.dIn) / C.U
    let Ecut := contractionErrRec C.bMax C.dVirt C.U (5 * C.W)
    let εEntry := 2 * Ecut + Ecut ^ 2 + C.dVirt ^ 2 / (2 * C.U)
    let ηPair := 8 * εEntry
    let ηSide := 32 * Real.sqrt 32 * εEntry
    let ηProd := 2 * ηSide + ηSide ^ 2
    let ηGate := (2 + C.εgate) * C.εgate
    let ρa := ((6 * (C.W : ℝ) - 16) / (16 * (C.W : ℝ))) * ηPair
      + (1 / (C.W : ℝ)) * (ηGate + (1 + C.εgate) ^ 2 * ηProd)
    (0 ≤ bi ∧ 2 * bi / (1 + bi) ≤ 2 * bi ∧
      1 + Real.sqrt (1 + bi) ≤ 3 ∧
      (C.normN_F / C.U + C.dVirt * (1 + Real.sqrt (1 + bi)) / C.U) * Real.sqrt C.dOut + 3 * bi
        ≤ ((C.normN_F + 3 * C.dVirt) * Real.sqrt C.dOut) / C.U + 3 * bi) ∧
    (0 ≤ Ecut ∧ 0 ≤ εEntry ∧
      (∀ t : ℕ, contractionErrRec C.bMax C.dVirt C.U (t + 1)
        = contractionErrRec C.bMax C.dVirt C.U t
          + 3 * C.bMax * (1 + contractionErrRec C.bMax C.dVirt C.U t)
          + 3 * C.dVirt * Real.sqrt C.dVirt / C.U)) ∧
    (∀ v : Fin n → ℝ,
      dotProduct v v ≤ dotProduct (((1 : Matrix (Fin n) (Fin n) ℝ) + C.Ωskew).mulVec v)
        (((1 : Matrix (Fin n) (Fin n) ℝ) + C.Ωskew).mulVec v)) ∧
    (((6 * (C.W : ℝ) - 16) / (4 * (C.W : ℝ))) * (ηPair / 4)
      + (16 / (4 * (C.W : ℝ))) * ((ηGate + (1 + C.εgate) ^ 2 * ηProd) / 4) = ρa) :=
  lem_5_2_contraction_and_cayley_proof C

/-- **Appendix B:** Exact Signed-Integer Lower Schur Complements, Ordered-Gap
Partial Derivatives and Monotonicity, Fourth-Shell Angular Identity, and Exact
Integer Dual Gram Floor Formula. -/
theorem app_B_schur_and_ordered_gap :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      A.IsSymm → AllLowerSchurPivotsPos A → (A.map (Int.cast : ℤ → ℝ)).PosDef) ∧
    (∀ r ξ : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ ξ → ξ ≤ 1 →
      let a := gapA r ξ
      let b := gapB r ξ
      0 ≤ b ∧ b ≤ a ∧ a ≤ 1 - a - b ∧ 2 * a + b = r ∧
      HasDerivAt (fun x => yPlusSqAB x b)
        (-(8 * Real.pi / 9) * Real.sin (Real.pi * r) * Real.cos (Real.pi * b)) a ∧
      HasDerivAt (fun t => yPlusSqAB (gapA r t) (gapB r t))
        (-(8 * Real.pi * r / 54) * Real.sin (Real.pi * b)
          * (Real.cos (Real.pi * r) + 2 * Real.cos (Real.pi * b))) ξ ∧
      -(8 * Real.pi / 9) * Real.sin (Real.pi * r) * Real.cos (Real.pi * b) ≤ 0 ∧
      -(8 * Real.pi * r / 54) * Real.sin (Real.pi * b)
        * (Real.cos (Real.pi * r) + 2 * Real.cos (Real.pi * b)) ≤ 0) ∧
    (∀ a b : ℝ,
      let k1 := 2 * Real.pi * a
      let k2 := -(2 * Real.pi * b)
      let Uc := Real.cos (Real.pi * (a + b))
      let Vc := Real.cos (Real.pi * (a - b))
      3 * (angularHL k1 k2 - angularHS k1 k2)
        = (2 * Vc ^ 2 - 1) * (4 * Uc ^ 2 - 3)
          + 8 * Uc ^ 4 - 8 * Uc ^ 2 + 1
          - 2 * Vc * (4 * Uc ^ 3 - 3 * Uc)) ∧
    (∀ {N : ℕ} (cAtom r0 pCl mZSq : ℝ) (r y : Fin N → ℝ),
      0 < cAtom → (∀ j, |y j| ≤ 1) →
      r0 ≤ 4 * cAtom * mZSq + (∑ j : Fin N, r j * y j) + pCl →
      (r0 - (∑ j : Fin N, |r j|) - pCl) / (4 * cAtom) ≤ mZSq) :=
  app_B_schur_and_ordered_gap_proof

/-- **Theorem 6.1:** Continuous-Interval Long-Range Order Across
`Δ ∈ [0, 47/100] ∪ [13399/10000, 2]`. -/
theorem thm_6_1_continuous_intervals (B : IntervalCertBundle) :
    ((1 / 100 : ℝ) < B.mXSq 0) ∧
    (∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 8 / 25 → (1 / 1000 : ℝ) < B.mXSq Δ) ∧
    (∀ Δ : ℝ, 8 / 25 ≤ Δ → Δ ≤ 2 / 5 → (1 / 20000 : ℝ) < B.mXSq Δ) ∧
    (∀ Δ : ℝ, 2 / 5 ≤ Δ → Δ ≤ 47 / 100 → (1 / 100000 : ℝ) < B.mXSq Δ) ∧
    ((1 / 25 : ℝ) < B.mZSq 2) ∧
    (∀ Δ : ℝ, 7 / 5 ≤ Δ → Δ ≤ 2 → (1 / 1000 : ℝ) < B.mZSq Δ) ∧
    (∀ Δ : ℝ, 1367 / 1000 ≤ Δ → Δ ≤ 7 / 5 → (1 / 10000 : ℝ) < B.mZSq Δ) ∧
    (∀ Δ : ℝ, 13399 / 10000 ≤ Δ → Δ ≤ 1367 / 1000 → (1 / 200000 : ℝ) < B.mZSq Δ) :=
  thm_6_1_continuous_intervals_proof B

/-- **Theorem 6.2:** Self-Contained Closure of the Half-Line `Δ ∈ [2, ∞)`,
including unconditional proofs of the 4-site star bound `H_star + (5/4) I ⪰ 0`
and classical Néel bond energy `-Δ/4`, and the combined continuous-domain LRO
corollary across `[0, 47/100] ∪ [13399/10000, ∞)`. -/
theorem thm_6_2_half_line_tail (T : TailCertData) :
    (∀ v : Fin 16 → ℝ, 0 ≤ dotProduct v ((starHam + (5 / 4 : ℝ) • 1).mulVec v)) ∧
    (∀ Δ : ℝ, ((bondHam Δ) (0, 1) (0, 1)).re = -Δ / 4) ∧
    (∀ Δ : ℝ, 2 ≤ Δ → Δ ≤ 11 / 4 →
      (1 / 1000 : ℝ) < (81 / 50000 : ℝ) ∧ (81 / 50000 : ℝ) < T.mZSq Δ) ∧
    (T.I_BZ < 31 / 20) ∧
    (∀ Δ : ℝ, 11 / 4 ≤ Δ →
      T.mZSq Δ ≥ (1 / 4 : ℝ) - T.I_BZ / Real.sqrt (24 * (Δ - 1)) ∧
      (1 / 4 : ℝ) - T.I_BZ / Real.sqrt (24 * (Δ - 1))
        ≥ (1 / 4 : ℝ) - T.I_BZ / Real.sqrt 42 ∧
      (1 / 4 : ℝ) - T.I_BZ / Real.sqrt 42 > (108 / 10000 : ℝ) ∧
      (108 / 10000 : ℝ) > (1 / 100 : ℝ)) ∧
    (∀ y : ℝ, -1 < y → y < 1 →
      (1 / 2 : ℝ) * (Real.sqrt ((1 + y) / (1 - y)) + Real.sqrt ((1 - y) / (1 + y)))
        = 1 / Real.sqrt (1 - y ^ 2)) ∧
    (∀ (B : IntervalCertBundle), B.mZSq = T.mZSq →
      (∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 47 / 100 → 0 < B.mXSq Δ) ∧
      (∀ Δ : ℝ, 13399 / 10000 ≤ Δ → 0 < T.mZSq Δ)) :=
  thm_6_2_half_line_tail_proof T

/-- **Proposition 7.1:** Exact Integer `C_{6v} × SU(2)` Character/Riordan Data
and Bipartite Marshall Gauge Transformation. -/
theorem prop_7_1_c6v_su2_marshall (Δ : ℝ) :
    (∀ g : DihedralGroup 6,
      charE1 g ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) ∧
      charE2 g ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) ∧
    (∀ k : ZMod 6, charE1 (DihedralGroup.sr k) = 0 ∧ charE2 (DihedralGroup.sr k) = 0) ∧
    ((∑ g : DihedralGroup 6, charE1 g ^ 2) = 12 ∧
      (∑ g : DihedralGroup 6, charE2 g ^ 2) = 12 ∧
      (∑ g : DihedralGroup 6, charE1 g * charE2 g) = 0) ∧
    (riordan 0 = 1 ∧ riordan 2 = 1 ∧ riordan 4 = 3 ∧ riordan 6 = 15 ∧ riordan 8 = 91) ∧
    (bondGaugeZ * bondHam Δ * bondGaugeZ.conjTranspose
      = -(kron2 spinX spinX + kron2 spinY spinY)
        + (Δ : ℂ) • kron2 spinZ spinZ) ∧
    (∀ p q : Fin 2 × Fin 2, p ≠ q →
      let Htilde := bondGaugeZ * bondHam Δ * bondGaugeZ.conjTranspose
      (Htilde p q).im = 0 ∧ (Htilde p q).re ≤ 0) ∧
    (pauliZ * pauliX * pauliZ = -pauliX) :=
  prop_7_1_c6v_su2_marshall_proof Δ

/-- **Proposition 7.2:** Certified Two-Sided Full Hexagon Excitation Bounds on
the `12`-Site Cluster (Table 5). -/
theorem prop_7_2_hexagon_excitation_brackets (H : HexagonBracketCertData) :
    (∀ s q : ℝ, (∀ t : ℝ, 0 ≤ t * s + t ^ 2 * q) → s = 0) ∧
    (∀ {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : Fin (m + 1) → ℝ)
      (r : Fin (m + 1)),
      B.IsSymm →
      B.mulVec v = 0 →
      v r ≠ 0 →
      (B.submatrix r.succAbove r.succAbove).PosDef →
      (∀ x : Fin (m + 1) → ℝ, 0 ≤ dotProduct x (B.mulVec x)) ∧
      (∀ x : Fin (m + 1) → ℝ, B.mulVec x = 0 ↔ ∃ c : ℝ, x = c • v)) ∧
    (H.F_exc 0 - H.S_stat 0 < (820 / 10000000000 : ℝ)) ∧
    (H.F_exc 1 - H.S_stat 1 < (533 / 10000000000 : ℝ)) ∧
    (H.F_exc 2 - H.S_stat 2 < (591 / 10000000000 : ℝ)) ∧
    (H.F_exc 3 - H.S_stat 3 < (495 / 10000000000 : ℝ)) :=
  prop_7_2_hexagon_excitation_brackets_proof H

end HoneycombXY.Paper
