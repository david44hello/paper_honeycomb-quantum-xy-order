-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.Bloch

/-!
# Exact statements of Theorems 2.2, 3.1 and 4.1 (proofs elsewhere)
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- **Theorem 2.2 (bulk Gaussian domination).** For `Δ ≥ 0`, an ordering component with coupling
`g > 0` and every periodic real site field `h`, the thermodynamic ground-state energies per site
`e₀(h)` and `e₀(0) = ε₀(Δ)` exist and `e₀(h) ≥ e₀(0)`. -/
def Statement22 : Prop :=
  ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ h : Site → ℝ, IsPeriodicField h →
    ∃ e₀ eh : ℝ, IsEnergyDensity Δ a (fun _ => 0) e₀ ∧ IsEnergyDensity Δ a h eh ∧ e₀ ≤ eh

/-- **Theorem 3.1(1) (Kraus variational inequality).** For `Δ ≥ 0`, an ordering component with coupling
`g > 0`, every periodic-limit ground state, every field of finite support and every local observable `B`. -/
def Statement31Part1 : Prop :=
  ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    ∀ h : Site → ℝ, h.support.Finite → ∀ B : LocalAlgebra,
      (ω (star B * commutatorH Δ B)).im = 0 ∧
      0 ≤ (ω (star B * commutatorH Δ B)).re
          - 2 * a.coupling Δ * (ω (fieldObservable a h * B)).re
          + a.coupling Δ / 2 * fieldEnergy h ∧
      ‖ω (fieldObservable a h * B)‖ ^ 2 ≤
        fieldEnergy h / (2 * a.coupling Δ) * (ω (star B * commutatorH Δ B)).re

/-- **Theorem 3.1(2) (no zero mode, inverse-moment bound).** For `Δ ≥ 0`, an ordering component with
coupling `g > 0`, every periodic-limit ground state and every field `h` of finite support: the GNS
Hamiltonian is self-adjoint,
its graph is the closure of the pairs `(A Ω, [H_Δ, A] Ω)`, the vector `F Ω` has exactly one
spectral measure `μ_F`, and `μ_F` lives on `[0, ∞)`, has no atom at `0`, and satisfies
`∫ E⁻¹ dμ_F(E) ≤ κ / (2 g)`. -/
def Statement31Part2 : Prop :=
  ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    IsSelfAdjoint (gnsHamiltonian ω Δ) ∧
    (gnsHamiltonian ω Δ).graph = (Submodule.span ℂ (Set.range fun A : LocalAlgebra =>
      (gnsVector ω A, gnsVector ω (commutatorH Δ A)))).topologicalClosure ∧
    ∀ h : Site → ℝ, h.support.Finite →
      ∃ μ : Measure ℝ, IsSpectralMeasure (gnsHamiltonian ω Δ)
          (gnsVector ω (fieldObservable a h)) μ ∧
        (∀ μ' : Measure ℝ, IsSpectralMeasure (gnsHamiltonian ω Δ)
          (gnsVector ω (fieldObservable a h)) μ' → μ' = μ) ∧
        μ (Set.Iio 0) = 0 ∧ μ {0} = 0 ∧
        ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ ≤ ENNReal.ofReal (fieldEnergy h / (2 * a.coupling Δ))

/-- **Theorem 3.1(3) (two-band infrared bound).** For `Δ ≥ 0`, an ordering component with coupling
`g > 0` and every periodic-limit ground state: the joint momentum-energy spectral measure
`dμ_τ = D dν` exists, and as an inequality of positive matrix-valued measures on the whole
Brillouin zone, `2 K(k) [∫ E⁻¹ dμ_τ(k, E)] K(k) ≤ K(k) / g dk`. Since `K(0)` vanishes exactly on
the uniform staggered vector `(1, 1)`, at `k = 0` this is a statement on the optical mode only. -/
def Statement31Part3 : Prop :=
  ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    (∃ ν D, IsJointSpectralMeasure ω Δ a ν D) ∧
    ∀ ν D, IsJointSpectralMeasure ω Δ a ν D →
      ∀ (c : Bool → ℂ) (S : Set (ℝ × ℝ)), MeasurableSet S → S ⊆ brillouin →
        2 * ∫⁻ p in S ×ˢ Set.univ,
            ENNReal.ofReal (star (blochK p.1 *ᵥ c) ⬝ᵥ D p *ᵥ (blochK p.1 *ᵥ c)).re
              / ENNReal.ofReal p.2 ∂ν
          ≤ ENNReal.ofReal
              (∫ k in S, (star c ⬝ᵥ blochK k *ᵥ c).re / a.coupling Δ ∂bzMeasure)

/-- **Theorem 4.1(1) (third-order Stieltjes factorization).** -/
def Statement41Part1 : Prop :=
  ∀ ξ₁ ξ₂ : ℝ, 0 < ξ₁ → 0 < ξ₂ →
    let σ := ξ₁ + ξ₂
    let p := ξ₁ * ξ₂
    let α₁ := (σ ^ 4 - p * σ ^ 2 + 3 * p ^ 2) / (2 * p * σ ^ 3)
    let α₃ := (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3)
    let α₅ := 1 / (2 * p * σ ^ 3)
    0 < j3Lambda ξ₁ ξ₂ ∧
    (∀ x : ℝ, j3Poly ξ₁ ξ₂ x = j3Lambda ξ₁ ξ₂ - x + α₁ * x ^ 2 + α₃ * x ^ 4 + α₅ * x ^ 6) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ j3Poly ξ₁ ξ₂ x ∧
      j3Lambda ξ₁ ξ₂ * (1 - x * ((σ - x) / p)) ^ 2 ≤ j3Poly ξ₁ ξ₂ x) ∧
    (∀ (μ : Measure ℝ) (A : ℝ), IsFiniteMeasure μ → μ (Set.Iio 0) = 0 →
      ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ ≤ ENNReal.ofReal A → 0 ≤ A →
      Integrable (fun E : ℝ => E ^ 5) μ →
      μ.real Set.univ ≤ j3Lambda ξ₁ ξ₂ * A + α₁ * ∫ E, E ∂μ + α₃ * ∫ E, E ^ 3 ∂μ
        + α₅ * ∫ E, E ^ 5 ∂μ)

/-- The saturation clause of Theorem 4.1(1): for `A > 0`, `m₁, m₃, m₅ ≥ 0`, `𝒟₁ = A m₃ - m₁² > 0` and `𝒟₂ = m₁ m₅ - m₃² > 0`
the stated choice of `p` and `σ` has two distinct positive roots `ξ₁, ξ₂`, the cap takes the value
`(m₁ + A p) / σ`, and a measure with two atoms at `ξ₁, ξ₂` and the moments `A, m₁, m₃, m₅` has
exactly this total mass. Here `w₁, w₂` are the weights of the measure `E⁻¹ dμ(E)`: the measure is
`μ = w₁ ξ₁ δ_{ξ₁} + w₂ ξ₂ δ_{ξ₂}`, with the inverse moment `w₁ + w₂ = A`. -/
def Statement41Saturation : Prop :=
  ∀ A m₁ m₃ m₅ : ℝ, 0 < A → 0 ≤ m₁ → 0 ≤ m₃ → 0 ≤ m₅ →
    0 < A * m₃ - m₁ ^ 2 → 0 < m₁ * m₅ - m₃ ^ 2 →
    let D₁ := A * m₃ - m₁ ^ 2
    let D₂ := m₁ * m₅ - m₃ ^ 2
    let p := Real.sqrt (D₂ / D₁)
    let σ := Real.sqrt ((A * m₅ - m₁ * m₃) / D₁ + 2 * p)
    ∃ ξ₁ ξ₂ w₁ w₂ : ℝ, 0 < ξ₁ ∧ ξ₁ < ξ₂ ∧ ξ₁ + ξ₂ = σ ∧ ξ₁ * ξ₂ = p ∧ 0 < w₁ ∧ 0 < w₂ ∧
      w₁ + w₂ = A ∧ w₁ * ξ₁ ^ 2 + w₂ * ξ₂ ^ 2 = m₁ ∧ w₁ * ξ₁ ^ 4 + w₂ * ξ₂ ^ 4 = m₃ ∧
      w₁ * ξ₁ ^ 6 + w₂ * ξ₂ ^ 6 = m₅ ∧
      w₁ * ξ₁ + w₂ * ξ₂ = (m₁ + A * p) / σ ∧
      j3Lambda ξ₁ ξ₂ * A + (σ ^ 4 - p * σ ^ 2 + 3 * p ^ 2) / (2 * p * σ ^ 3) * m₁
        + (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3) * m₃ + 1 / (2 * p * σ ^ 3) * m₅
        = (m₁ + A * p) / σ

/-- **Theorem 4.1(2) (two-band sum rule).** For `Δ ≥ 0`, an ordering component with coupling `g > 0` and
every periodic-limit ground state: the order parameter exists. The static structure factor
is an atom at `k = 0` on the acoustic band plus an absolutely continuous part. At almost every `k` its
bands obey the first-order (Kennedy-Lieb-Shastry) cap, all its tangents (`γ > 0`), and all
third-order caps with positive knots `ξ₁, ξ₂`. For every band-diagonal weight with `w₊(0) = 1` and all
bounds `c_s` of the two bands with integrable `{w_s}₊ c_s`,
`m_a² ≥ L_𝒲 - (1/2) ∑_s ∫ {w_s}₊ c_s dk`. -/
def Statement41Part2 : Prop :=
  ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    ∃ (m : ℝ) (S : ℝ × ℝ → Matrix Bool Bool ℂ),
      IsOrderParameter ω a m ∧ IsRegularStructureFactor ω a m S ∧
      (∀ s : Bool, ∀ᵐ k ∂bzMeasure,
        let χ := chiBar (a.coupling Δ) s k / 2
        let m₁ := bandValue s k (momentMatrix ω Δ a 1 k)
        let m₃ := bandValue s k (momentMatrix ω Δ a 3 k)
        let m₅ := bandValue s k (momentMatrix ω Δ a 5 k)
        bandValue s k (S k) ≤ Real.sqrt (m₁ * χ) ∧
        (∀ γ : ℝ, 0 < γ → bandValue s k (S k) ≤ (γ * m₁ + χ / γ) / 2) ∧
        ∀ ξ₁ ξ₂ : ℝ, 0 < ξ₁ → 0 < ξ₂ →
          let σ := ξ₁ + ξ₂
          let p := ξ₁ * ξ₂
          bandValue s k (S k) ≤ j3Lambda ξ₁ ξ₂ * χ
            + (σ ^ 4 - p * σ ^ 2 + 3 * p ^ 2) / (2 * p * σ ^ 3) * m₁
            + (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3) * m₃ + 1 / (2 * p * σ ^ 3) * m₅) ∧
      ∀ W : Weight, W.IsBandDiagonal → ∀ c : Bool → ℝ × ℝ → ℝ,
        (∀ s, ∀ᵐ k ∂bzMeasure, bandValue s k (S k) ≤ c s k) →
        (∀ s, Integrable (fun k => max 0 (bandValue s k (W.symbol k)) * c s k) bzMeasure) →
        W.correlation ω a
          - 1 / 2 * ∑ s, ∫ k, max 0 (bandValue s k (W.symbol k)) * c s k ∂bzMeasure ≤ m

end HoneycombXXZ
