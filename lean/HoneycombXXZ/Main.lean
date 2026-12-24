-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.GaussianDomination
public import HoneycombXXZ.Kraus
public import HoneycombXXZ.JointMeasureStatement
public import HoneycombXXZ.StieltjesCap
public import HoneycombXXZ.SumRuleStatement
public import HoneycombXXZ.StripState
public import HoneycombXXZ.IsotropicEnergy
public import HoneycombXXZ.IntervalOrder
public import HoneycombXXZ.PointInterval
public import HoneycombXXZ.HalfLine
public import HoneycombXXZ.SymmetryBreaking
public import HoneycombXXZ.LimitExists

/-!
# The main theorems of the paper
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

open scoped Matrix ComplexConjugate InnerProductSpace ComplexOrder
open Matrix Filter Topology MeasureTheory

open LocalAlgebra

/-- **Periodic-limit ground states exist** for every coupling, so the theorems about them are not empty. -/
theorem exists_periodicLimit (Δ : ℝ) : ∃ ω : State, IsPeriodicLimit Δ ω := exists_isPeriodicLimit Δ

/-- **Theorem 2.2 (bulk Gaussian domination).** For `Δ ≥ 0`, an ordering component with coupling `g > 0` and every periodic real site field `h`, the thermodynamic
ground-state energies per site `e₀(h)` and `e₀(0) = ε₀(Δ)` exist and `e₀(h) ≥ e₀(0)`. -/
theorem theorem_2_2 : ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ h : Site → ℝ, IsPeriodicField h →
    ∃ e₀ eh : ℝ, IsEnergyDensity Δ a (fun _ => 0) e₀ ∧ IsEnergyDensity Δ a h eh ∧ e₀ ≤ eh :=
  gaussianDomination

/-- **Theorem 3.1(1) (Kraus variational inequality).** For `Δ ≥ 0`, an ordering component with coupling `g > 0`, every periodic-limit ground state, every field of
finite support and every local observable `B`. -/
theorem theorem_3_1_1 : ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    ∀ h : Site → ℝ, h.support.Finite → ∀ B : LocalAlgebra, (ω (star B * commutatorH Δ B)).im = 0 ∧ 0 ≤ (ω (star B * commutatorH Δ B)).re
          - 2 * a.coupling Δ * (ω (fieldObservable a h * B)).re + a.coupling Δ / 2 * fieldEnergy h ∧ ‖ω (fieldObservable a h * B)‖ ^ 2 ≤
        fieldEnergy h / (2 * a.coupling Δ) * (ω (star B * commutatorH Δ B)).re :=
  statement31Part1

/-- **Theorem 3.1(2) (no zero mode, inverse-moment bound).** For `Δ ≥ 0`, an ordering component with coupling `g > 0`, every periodic-limit ground state and every
field `h` of finite support: the GNS Hamiltonian is self-adjoint, its graph is the closure of the pairs `(A Ω, [H_Δ, A] Ω)`, the vector `F Ω` has exactly one
spectral measure `μ_F`, and `μ_F` lives on `[0, ∞)`, has no atom at `0`, and satisfies `∫ E⁻¹ dμ_F(E) ≤ κ / (2 g)`. -/
theorem theorem_3_1_2 : ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω → IsSelfAdjoint (gnsHamiltonian ω Δ) ∧
    (gnsHamiltonian ω Δ).graph = (Submodule.span ℂ (Set.range fun A : LocalAlgebra =>
      (gnsVector ω A, gnsVector ω (commutatorH Δ A)))).topologicalClosure ∧ ∀ h : Site → ℝ, h.support.Finite →
      ∃ μ : Measure ℝ, IsSpectralMeasure (gnsHamiltonian ω Δ) (gnsVector ω (fieldObservable a h)) μ ∧
        (∀ μ' : Measure ℝ, IsSpectralMeasure (gnsHamiltonian ω Δ) (gnsVector ω (fieldObservable a h)) μ' → μ' = μ) ∧ μ (Set.Iio 0) = 0 ∧ μ {0} = 0 ∧
        ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ ≤ ENNReal.ofReal (fieldEnergy h / (2 * a.coupling Δ)) :=
  statement31Part2

/-- **Theorem 3.1(3) (two-band infrared bound).** For `Δ ≥ 0`, an ordering component with coupling `g > 0` and every periodic-limit ground state: the joint
momentum-energy spectral measure `dμ_τ = D dν` exists, and as an inequality of positive matrix-valued measures on the whole Brillouin zone, `2 K(k) [∫ E⁻¹ dμ_τ(k,
E)] K(k) ≤ K(k) / g dk`. Since `K(0)` vanishes exactly on the uniform staggered vector `(1, 1)`, at `k = 0` this is a statement on the optical mode only. -/
theorem theorem_3_1_3 : ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    (∃ ν D, IsJointSpectralMeasure ω Δ a ν D) ∧ ∀ ν D, IsJointSpectralMeasure ω Δ a ν D →
      ∀ (c : Bool → ℂ) (S : Set (ℝ × ℝ)), MeasurableSet S → S ⊆ brillouin → 2 * ∫⁻ p in S ×ˢ Set.univ,
            ENNReal.ofReal (star (blochK p.1 *ᵥ c) ⬝ᵥ D p *ᵥ (blochK p.1 *ᵥ c)).re / ENNReal.ofReal p.2 ∂ν ≤ ENNReal.ofReal
              (∫ k in S, (star c ⬝ᵥ blochK k *ᵥ c).re / a.coupling Δ ∂bzMeasure) :=
  statement31Part3

/-- **Theorem 4.1(1) (third-order Stieltjes factorization).** -/
theorem theorem_4_1_1 : ∀ ξ₁ ξ₂ : ℝ, 0 < ξ₁ → 0 < ξ₂ →
    let σ := ξ₁ + ξ₂
    let p := ξ₁ * ξ₂
    let α₁ := (σ ^ 4 - p * σ ^ 2 + 3 * p ^ 2) / (2 * p * σ ^ 3)
    let α₃ := (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3)
    let α₅ := 1 / (2 * p * σ ^ 3)
    0 < j3Lambda ξ₁ ξ₂ ∧
    (∀ x : ℝ, j3Poly ξ₁ ξ₂ x = j3Lambda ξ₁ ξ₂ - x + α₁ * x ^ 2 + α₃ * x ^ 4 + α₅ * x ^ 6) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ j3Poly ξ₁ ξ₂ x ∧ j3Lambda ξ₁ ξ₂ * (1 - x * ((σ - x) / p)) ^ 2 ≤ j3Poly ξ₁ ξ₂ x) ∧
    (∀ (μ : Measure ℝ) (A : ℝ), IsFiniteMeasure μ → μ (Set.Iio 0) = 0 → ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ ≤ ENNReal.ofReal A → 0 ≤ A →
      Integrable (fun E : ℝ => E ^ 5) μ → μ.real Set.univ ≤ j3Lambda ξ₁ ξ₂ * A + α₁ * ∫ E, E ∂μ + α₃ * ∫ E, E ^ 3 ∂μ + α₅ * ∫ E, E ^ 5 ∂μ) :=
  statement41Part1

/-- The saturation clause of Theorem 4.1(1): for `A > 0`, `m₁, m₃, m₅ ≥ 0`, `𝒟₁ = A m₃ - m₁² > 0` and `𝒟₂ = m₁ m₅ - m₃² > 0` the stated choice of `p` and `σ` has two distinct
positive roots `ξ₁, ξ₂`, the cap takes the value `(m₁ + A p) / σ`, and a measure with two atoms at `ξ₁, ξ₂` and the moments `A, m₁, m₃, m₅` has exactly this total mass. Here
`w₁, w₂` are the weights of the measure `E⁻¹ dμ(E)`: the measure is `μ = w₁ ξ₁ δ_{ξ₁} + w₂ ξ₂ δ_{ξ₂}`, with the inverse moment `w₁ + w₂ = A`. -/
theorem theorem_4_1_1_saturation : ∀ A m₁ m₃ m₅ : ℝ, 0 < A → 0 ≤ m₁ → 0 ≤ m₃ → 0 ≤ m₅ → 0 < A * m₃ - m₁ ^ 2 → 0 < m₁ * m₅ - m₃ ^ 2 →
    let D₁ := A * m₃ - m₁ ^ 2
    let D₂ := m₁ * m₅ - m₃ ^ 2
    let p := Real.sqrt (D₂ / D₁)
    let σ := Real.sqrt ((A * m₅ - m₁ * m₃) / D₁ + 2 * p)
    ∃ ξ₁ ξ₂ w₁ w₂ : ℝ, 0 < ξ₁ ∧ ξ₁ < ξ₂ ∧ ξ₁ + ξ₂ = σ ∧ ξ₁ * ξ₂ = p ∧ 0 < w₁ ∧ 0 < w₂ ∧
      w₁ + w₂ = A ∧ w₁ * ξ₁ ^ 2 + w₂ * ξ₂ ^ 2 = m₁ ∧ w₁ * ξ₁ ^ 4 + w₂ * ξ₂ ^ 4 = m₃ ∧ w₁ * ξ₁ ^ 6 + w₂ * ξ₂ ^ 6 = m₅ ∧
      w₁ * ξ₁ + w₂ * ξ₂ = (m₁ + A * p) / σ ∧ j3Lambda ξ₁ ξ₂ * A + (σ ^ 4 - p * σ ^ 2 + 3 * p ^ 2) / (2 * p * σ ^ 3) * m₁
        + (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3) * m₃ + 1 / (2 * p * σ ^ 3) * m₅ = (m₁ + A * p) / σ :=
  statement41Saturation

/-- **Theorem 4.1(2) (two-band sum rule).** For `Δ ≥ 0`, an ordering component with coupling `g > 0` and every periodic-limit ground state: the order parameter
exists. The static structure factor is an atom at `k = 0` on the acoustic band plus an absolutely continuous part. At almost every `k` its bands obey the
first-order (Kennedy-Lieb-Shastry) cap, all its tangents (`γ > 0`), and all third-order caps with positive knots `ξ₁, ξ₂`. For every band-diagonal weight with
`w₊(0) = 1` and all bounds `c_s` of the two bands with integrable `{w_s}₊ c_s`, `m_a² ≥ L_𝒲 - (1/2) ∑_s ∫ {w_s}₊ c_s dk`. -/
theorem theorem_4_1_2 : ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    ∃ (m : ℝ) (S : ℝ × ℝ → Matrix Bool Bool ℂ), IsOrderParameter ω a m ∧ IsRegularStructureFactor ω a m S ∧ (∀ s : Bool, ∀ᵐ k ∂bzMeasure,
        let χ := chiBar (a.coupling Δ) s k / 2
        let m₁ := bandValue s k (momentMatrix ω Δ a 1 k)
        let m₃ := bandValue s k (momentMatrix ω Δ a 3 k)
        let m₅ := bandValue s k (momentMatrix ω Δ a 5 k)
        bandValue s k (S k) ≤ Real.sqrt (m₁ * χ) ∧
        (∀ γ : ℝ, 0 < γ → bandValue s k (S k) ≤ (γ * m₁ + χ / γ) / 2) ∧
        ∀ ξ₁ ξ₂ : ℝ, 0 < ξ₁ → 0 < ξ₂ →
          let σ := ξ₁ + ξ₂
          let p := ξ₁ * ξ₂
          bandValue s k (S k) ≤ j3Lambda ξ₁ ξ₂ * χ + (σ ^ 4 - p * σ ^ 2 + 3 * p ^ 2) / (2 * p * σ ^ 3) * m₁
            + (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3) * m₃ + 1 / (2 * p * σ ^ 3) * m₅) ∧
      ∀ W : Weight, W.IsBandDiagonal → ∀ c : Bool → ℝ × ℝ → ℝ, (∀ s, ∀ᵐ k ∂bzMeasure, bandValue s k (S k) ≤ c s k) →
        (∀ s, Integrable (fun k => max 0 (bandValue s k (W.symbol k)) * c s k) bzMeasure) → W.correlation ω a
          - 1 / 2 * ∑ s, ∫ k, max 0 (bandValue s k (W.symbol k)) * c s k ∂bzMeasure ≤ m :=
  statement41Part2

/-- **Theorem 5.1 (thermodynamic energy certificate of a strip state).** For every even width `W ≥ 6`, all strip data, every bound `δ` of the transfer defect, all
nominal values `e a` with errors at most `ρ a`, and every permutation `π` of the spin axes: for `Δ ≥ 0` the bound for every even patch length `L ≥ 10`, the affine
ceilings for `0 ≤ Δ ≤ 1` and for `Δ ≥ 1`, the rotation inequality for `0 ≤ Δ < 1`, and the optimal length: for `δ > 0` the length `√(16 / (3 δ))` minimizes, among
all real lengths `L > 0`, the two terms of the isotropic bound that depend on `L`. -/
theorem theorem_5_1 : (∀ (W : ℕ) (hW : 0 < W), Even W → 6 ≤ W → ∀ (S : StripData W) (δ : ℝ) (e ρ : Axis → ℝ),
    S.transferDefect ≤ δ → (∀ a, |S.referenceEnergy hW a - e a| ≤ ρ a) → ∀ (π : Equiv.Perm Axis) (L : ℕ), Even L → 10 ≤ L →
      (∀ Δ ε₀ : ℝ, 0 ≤ Δ → IsGroundEnergyDensity Δ ε₀ → ε₀ ≤ (e (π .X) + e (π .Y) + Δ * e (π .Z)) + (ρ (π .X) + ρ (π .Y) + Δ * ρ (π .Z))
          + 3 * (2 + Δ) / 4 * (L + 5) * δ + 12 * max 1 ((1 + Δ) / 2) / L) ∧ ∀ r : ℝ, ρ .X + ρ .Y + ρ .Z + 9 / 4 * (L + 5) * δ + 12 / L ≤ r →
        (∀ Δ ε₀ : ℝ, 0 ≤ Δ → Δ ≤ 1 → IsGroundEnergyDensity Δ ε₀ → ε₀ ≤ (e (π .X) + e (π .Y) + r) + Δ * e (π .Z)) ∧
        ∀ Δ ε₀ : ℝ, 1 ≤ Δ → IsGroundEnergyDensity Δ ε₀ → ε₀ ≤ (e (π .X) + e (π .Y)) + Δ * (e (π .Z) + r)) ∧
  (∀ Δ ε₀ ε₁ : ℝ, 0 ≤ Δ → Δ < 1 → IsGroundEnergyDensity Δ ε₀ → IsGroundEnergyDensity (2 / (1 + Δ)) ε₁ → ε₀ ≤ (1 + Δ) / 2 * ε₁) ∧
  ∀ δ L : ℝ, 0 < δ → 0 < L → 9 / 4 * (Real.sqrt (16 / (3 * δ)) + 5) * δ + 12 / Real.sqrt (16 / (3 * δ)) ≤ 9 / 4 * (L + 5) * δ + 12 / L :=
  statement51

/-- **The energy at the isotropic point (abstract and Table 1).** Given the named computer check, the ground-state energy per site of the Heisenberg antiferromagnet
`Δ = 1` is at most `-0.543039`. -/
theorem isotropic_energy : IsotropicStripCheck → ∀ ε₀ : ℝ, IsGroundEnergyDensity 1 ε₀ → ε₀ ≤ -0.543039 :=
  isotropicEnergy

/-- **Theorem 6.1 (order on `[0, 47/100]` and `[13399/10000, 2]`).** Given the named computer checks, every periodic-limit ground state has long-range Néel order
with the stated bounds, for the component `X` in the easy-plane part and for the component `Z` in the easy-axis part. -/
theorem theorem_6_1 : IntervalChecks → (HasOrderAbove .X 0 (1 / 100) ∧ (∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 8 / 25 → HasOrderAbove .X Δ (1 / 1000)) ∧
      (∀ Δ : ℝ, 8 / 25 ≤ Δ → Δ ≤ 2 / 5 → HasOrderAbove .X Δ (1 / 20000)) ∧ ∀ Δ : ℝ, 2 / 5 ≤ Δ → Δ ≤ 47 / 100 → HasOrderAbove .X Δ (1 / 100000)) ∧
    (HasOrderAbove .Z 2 (1 / 25) ∧ (∀ Δ : ℝ, 7 / 5 ≤ Δ → Δ ≤ 2 → HasOrderAbove .Z Δ (1 / 1000)) ∧
      (∀ Δ : ℝ, 1367 / 1000 ≤ Δ → Δ ≤ 7 / 5 → HasOrderAbove .Z Δ (1 / 10000)) ∧
      ∀ Δ : ℝ, 13399 / 10000 ≤ Δ → Δ ≤ 1367 / 1000 → HasOrderAbove .Z Δ (1 / 200000)) :=
  statement61

/-- **Theorem 6.2(1).** For every `Δ ∈ [2, 11/4]` every periodic-limit ground state has the squared Néel order parameter `m_Z² > 1/25 - (1919/1000) (1/50) =
81/50000`. The two named checks are the exact energy of the three-layer circuit and the enclosures of two integrals. -/
theorem theorem_6_2_1 : CircuitCheck .Z pointCircuit (-2 * pointX) (-pointZ) → AxisPointCheck →
    ∀ Δ : ℝ, 2 ≤ Δ → Δ ≤ 11 / 4 → ∀ ω : State, IsPeriodicLimit Δ ω → ∃ m : ℝ, IsOrderParameter ω .Z m ∧ 1 / 25 - 1919 / 1000 * (1 / 50) < m :=
  statement62Part1

/-- **Theorem 6.2(2).** The integral `I_BZ` (its integrand grows only like `1/|k|` at `k = 0`) is below `31/20`, and for every `Δ ≥ 11/4` every periodic-limit
ground state has `m_Z² ≥ 1/4 - I_BZ / √(24 (Δ - 1)) ≥ 1/4 - I_BZ / √42 > 0.0108 > 1/100`. No computer check. -/
theorem theorem_6_2_2 : constantCapIntegral < 31 / 20 ∧ ∀ Δ : ℝ, 11 / 4 ≤ Δ → ∀ ω : State, IsPeriodicLimit Δ ω → ∃ m : ℝ, IsOrderParameter ω .Z m ∧
      1 / 4 - constantCapIntegral / Real.sqrt (24 * (Δ - 1)) ≤ m ∧ 1 / 4 - constantCapIntegral / Real.sqrt 42
        ≤ 1 / 4 - constantCapIntegral / Real.sqrt (24 * (Δ - 1)) ∧ 0.0108 < 1 / 4 - constantCapIntegral / Real.sqrt 42 :=
  statement62Part2

/-- **Spontaneous symmetry breaking (Section 1.1).** For `Δ ≥ 0` and an ordering component with coupling `g > 0`: if the squared order parameter `m` of a periodic-limit
ground state is positive, then there are two infinite-volume ground states with the opposite staggered magnetizations `± 2 m / (1 + m)` at every site. -/
theorem symmetry_breaking : ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    ∀ m : ℝ, IsOrderParameter ω a m → 0 < m → ∃ ω₁ ω₂ : State, IsGroundState Δ ω₁ ∧ IsGroundState Δ ω₂ ∧
        ∀ u : Site, ω₁ (staggeredAt a u) = ((2 * m / (1 + m) : ℝ) : ℂ) ∧ ω₂ (staggeredAt a u) = ((-(2 * m / (1 + m)) : ℝ) : ℂ) :=
  symmetryBreaking

end HoneycombXXZ
