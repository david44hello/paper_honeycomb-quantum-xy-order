-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Core Definitions and Typed Interfaces for `HoneycombXY`

Defines the algebraic, spectral, geometric, and variational objects for the
two-dimensional spin-1/2 honeycomb XXZ antiferromagnet, together with explicit
typed interfaces for the external thermodynamic-limit and numerical-certificate
inputs.
-/

namespace HoneycombXY

open scoped Matrix BigOperators ComplexOrder

/-! ## Section 1: Spin-1/2 Operators, XXZ Bond Hamiltonian, and GNS SSB Data -/

/-- Pauli matrix `σˣ` on `ℂ²`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σʸ` on `ℂ²`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli matrix `σᶻ` on `ℂ²`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Real skew-symmetric matrix `J_y = i σʸ = !![0, 1; -1, 0]`. -/
def skewJy : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Spin-1/2 operator `X = σˣ / 2`. -/
noncomputable def spinX : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • pauliX

/-- Spin-1/2 operator `Y = σʸ / 2`. -/
noncomputable def spinY : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • pauliY

/-- Spin-1/2 operator `Z = σᶻ / 2`. -/
noncomputable def spinZ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • pauliZ

/-- Two-site Kronecker product `(A ⊗ B)_{(i₁,i₂),(j₁,j₂)} = A_{i₁,j₁} B_{i₂,j₂}`. -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j => A i.1 j.1 * B i.2 j.2

/-- Two-site spin-1/2 antiferromagnetic XXZ bond Hamiltonian
`h_{uv}(Δ) = X_u X_v + Y_u Y_v + Δ Z_u Z_v`. -/
noncomputable def bondHam (Δ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kron2 spinX spinX + kron2 spinY spinY + (Δ : ℂ) • kron2 spinZ spinZ

/-- On-site odd-sublattice `π`-rotation `I ⊗ σʸ` acting on a single bipartite bond `(u, v)`. -/
def bondOddY : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kron2 (1 : Matrix (Fin 2) (Fin 2) ℂ) pauliY

/-- Bipartite Marshall gauge unitary `I ⊗ σᶻ` acting on a single bipartite bond `(u, v)`. -/
def bondGaugeZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kron2 (1 : Matrix (Fin 2) (Fin 2) ℂ) pauliZ

/-- Single-site `π/2` rotation `exp(-i (π/4) σˣ) = (1 / √2) (I - i σˣ)`. -/
noncomputable def rotXPiHalf : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • pauliX)

/-- Single-site `π/2` rotation `exp(-i (π/4) σʸ) = (1 / √2) (I - i σʸ)`. -/
noncomputable def rotYPiHalf : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • pauliY)

/-- Two-site tensor product of `rotXPiHalf`. -/
noncomputable def bondRotX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kron2 rotXPiHalf rotXPiHalf

/-- Two-site tensor product of `rotYPiHalf`. -/
noncomputable def bondRotY : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kron2 rotYPiHalf rotYPiHalf

/-- Real 4-site star Hamiltonian `H_star = ∑_{j=1}^3 S_0 · S_j` in the computational `Z`-basis
of `Fin 16` (bit 0 = center site `0`, bits 1, 2, 3 = leaves `1, 2, 3`). -/
noncomputable def starHam : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun r c =>
    let b (x : Fin 16) (k : Fin 4) : Bool := Nat.testBit x.val k.val
    let diagVal : ℝ :=
      if r = c then
        (Finset.univ.sum fun j : Fin 3 =>
          if b r 0 = b r j.succ then (1 / 4 : ℝ) else -(1 / 4 : ℝ))
      else 0
    let flipVal : ℝ :=
      Finset.univ.sum fun j : Fin 3 =>
        if (b r 0 ≠ b r j.succ) ∧ (c.val = (r.val ^^^ (1 ||| (1 <<< j.succ.val)))) then
          (1 / 2 : ℝ)
        else 0
    diagVal + flipVal

/-- GNS inner-product data for passing from `m_a²(ω) > 0` to symmetry-breaking
states `Ψ_± = (Ω ± ψ) / √(1 + m²)` with opposite nonzero magnetizations. -/
structure GNSSSBData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  Ω : H
  ψ : H
  D0 : H →ₗ[ℝ] H
  mSq : ℝ
  hmSq_pos : 0 < mSq
  hΩ_norm : ‖Ω‖ ^ 2 = 1
  hψ_norm : ‖ψ‖ ^ 2 = mSq
  horth : inner ℝ Ω ψ = 0
  hD0_ΩΩ : inner ℝ Ω (D0 Ω) = 0
  hD0_ψψ : inner ℝ ψ (D0 ψ) = 0
  hD0_Ωψ : inner ℝ Ω (D0 ψ) = mSq
  hD0_ψΩ : inner ℝ ψ (D0 Ω) = mSq

/-! ## Section 2: Lattice Rotation, Cyclic Strip Reflections, and Bulk Field System -/

/-- Counterclockwise `120°` rotation on `ℝ²`. -/
noncomputable def rot120 (v : ℝ × ℝ) : ℝ × ℝ :=
  (-(1 / 2 : ℝ) * v.1 - (Real.sqrt 3 / 2) * v.2,
    (Real.sqrt 3 / 2) * v.1 - (1 / 2 : ℝ) * v.2)

/-- Cyclic shift of a word of length `2M` by offset `k`. -/
def cyclicShift {Alph : Type*} {M : ℕ} (hM : 0 < M) (k : Fin (2 * M))
    (w : Fin (2 * M) → Alph) : Fin (2 * M) → Alph :=
  fun i => w ⟨(i.val + k.val) % (2 * M), Nat.mod_lt _ (by omega)⟩

/-- Inverse cyclic shift of a word of length `2M` by offset `k`. -/
def cyclicUnshift {Alph : Type*} {M : ℕ} (hM : 0 < M) (k : Fin (2 * M))
    (w : Fin (2 * M) → Alph) : Fin (2 * M) → Alph :=
  fun i => w ⟨(i.val + (2 * M - k.val)) % (2 * M), Nat.mod_lt _ (by omega)⟩

/-- Left-half antipodal reflection across seam `(2M - 1, 0)` and seam `(M - 1, M)`. -/
def leftReflect {Alph : Type*} {M : ℕ} (w : Fin (2 * M) → Alph) : Fin (2 * M) → Alph :=
  fun i =>
    if h : i.val < M then
      w i
    else
      w ⟨2 * M - 1 - i.val, by omega⟩

/-- Right-half antipodal reflection across seam `(2M - 1, 0)` and seam `(M - 1, M)`. -/
def rightReflect {Alph : Type*} {M : ℕ} (w : Fin (2 * M) → Alph) : Fin (2 * M) → Alph :=
  fun i =>
    if h : i.val < M then
      w ⟨2 * M - 1 - i.val, by omega⟩
    else
      w i

/-- Left-half reflection across antipodal seam cut `k : Fin (2 * M)`, returned in
the original unshifted coordinates (fixing the `k`-half and reflecting it onto its complement). -/
def leftReflectAt {Alph : Type*} {M : ℕ} (hM : 0 < M) (k : Fin (2 * M))
    (w : Fin (2 * M) → Alph) : Fin (2 * M) → Alph :=
  cyclicUnshift hM k (leftReflect (cyclicShift hM k w))

/-- Right-half reflection across antipodal seam cut `k : Fin (2 * M)`, returned in
the original unshifted coordinates. -/
def rightReflectAt {Alph : Type*} {M : ℕ} (hM : 0 < M) (k : Fin (2 * M))
    (w : Fin (2 * M) → Alph) : Fin (2 * M) → Alph :=
  cyclicUnshift hM k (rightReflect (cyclicShift hM k w))

/-- Number of unequal cyclic neighbors `|{j ∈ ℤ_{2M} : w_j ≠ w_{j+1}}|`. -/
def cyclicDisagree {Alph : Type*} [DecidableEq Alph] {M : ℕ} (hM : 0 < M)
    (w : Fin (2 * M) → Alph) : ℕ :=
  (Finset.univ.filter fun j : Fin (2 * M) =>
    w j ≠ w ⟨(j.val + 1) % (2 * M), Nat.mod_lt _ (by omega)⟩).card

/-- Thermodynamic bulk periodic-field system for the penalized-functional step of
Theorem 2.2. Captures the pressure `p(h) = -e₀(h)`, directional mean squared bond
differences `D_α(h)`, the edge Cauchy-Schwarz upper bound, and the per-direction
thermodynamic strip inequality preserving the sum of the two non-cut bond orientations. -/
structure BulkFieldSystem (Field : Type*) where
  zero : Field
  g : ℝ
  hg_pos : 0 < g
  p : Field → ℝ
  D : Fin 3 → Field → ℝ
  hD_nonneg : ∀ α h, 0 ≤ D α h
  hD_zero : ∀ α, D α zero = 0
  /-- Edge Cauchy-Schwarz upper bound `p(h) ≤ p(0) + g √(3/2 D_bond(h)) - (g/2) D_bond(h)`. -/
  hCS : ∀ h,
    let Dtot := D 0 h + D 1 h + D 2 h
    p h ≤ p zero + g * Real.sqrt ((3 / 2 : ℝ) * Dtot) - (g / 2) * Dtot
  /-- Per-direction thermodynamic strip inequality: reflecting across mirror walls
  normal to orientation `α` eliminates `D_α` and preserves the average sum of the
  other two bond-difference energies `D_tot(h) - D_α(h)`. -/
  hStrip : ∀ (α : Fin 3) (h : Field),
    let Dtot : Field → ℝ := fun f => D 0 f + D 1 f + D 2 f
    ∃ (n : ℕ) (_ : 0 < n) (refls : Fin n → Field),
      p h ≤ ((∑ j : Fin n, p (refls j)) / (n : ℝ)) ∧
      (∀ j : Fin n, D α (refls j) = 0) ∧
      ((∑ j : Fin n, Dtot (refls j)) / (n : ℝ)) = Dtot h - D α h

/-! ## Section 3: Bloch Matrices, Kraus IR Bound, and `C_{6v}` Averaging -/

/-- Honeycomb Bloch structure factor `f(k₁, k₂) = 1 + e^{-ik₁} + e^{-ik₂}`. -/
noncomputable def blochF (k1 k2 : ℝ) : ℂ :=
  1 + Complex.exp (-(Complex.I * (k1 : ℂ))) + Complex.exp (-(Complex.I * (k2 : ℂ)))

/-- Honeycomb `2 × 2` Bloch adjacency matrix `A(k)`. -/
noncomputable def blochA (k1 k2 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, blochF k1 k2; star (blochF k1 k2), 0]

/-- Honeycomb `2 × 2` Bloch graph Laplacian `K(k) = 3 I₂ - A(k)`. -/
noncomputable def blochK (k1 k2 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - blochA k1 k2

/-- Band-projected normalized adjacency eigenvalue `y_s(k) = s |f(k)| / 3 ∈ [-1, 1]`. -/
noncomputable def blochY (s : Bool) (k1 k2 : ℝ) : ℝ :=
  (if s then (1 : ℝ) else -1) * ‖blochF k1 k2‖ / 3

/-- Orthonormal band eigenvector `v_s(k)` of `A(k)` and `K(k)`. -/
noncomputable def blochVec (s : Bool) (k1 k2 : ℝ) : Fin 2 → ℂ :=
  let sgn : ℂ := if s then 1 else -1
  let phase : ℂ :=
    if blochF k1 k2 = 0 then 1
    else star (blochF k1 k2) / (‖blochF k1 k2‖ : ℂ)
  fun i =>
    if i = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else ((1 / Real.sqrt 2 : ℝ) : ℂ) * (sgn * phase)

/-- Infrared susceptibility envelope `χ̄_s(k) = 1 / (3 g (1 - y_s(k)))`. -/
noncomputable def chiBar (g : ℝ) (s : Bool) (k1 k2 : ℝ) : ℝ :=
  1 / (3 * g * (1 - blochY s k1 k2))

/-- Double commutator expression `D_X^{(s)}(k)`. -/
def doubleCommX (Δ y cX cZ : ℝ) : ℝ :=
  -3 * ((1 + Δ * y) * cX + (Δ + y) * cZ)

/-- Double commutator expression `D_Z^{(s)}(k)`. -/
def doubleCommZ (y cX : ℝ) : ℝ :=
  -6 * cX * (1 + y)

/-- Input data for Theorem 3.1 (Local Variational Inequality and Two-Band IR Bound).
Captures the small-`t` dilute-packing channel inequality, the Riesz density
representation `dμ_F = ρ E dμ_F`, and the `2 × 2` momentum-space matrix IR
density representative `M_ir(k)`. -/
structure KrausIRData where
  g : ℝ
  hg_pos : 0 < g
  κ : ℝ
  hκ_nonneg : 0 ≤ κ
  commExp : ℝ
  hcomm_nonneg : 0 ≤ commExp
  crossExp : ℂ
  rem : ℂ → ℝ → ℝ
  hrem_bound : ∀ ζ : ℂ, ∃ C0 : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → |rem ζ t| ≤ C0 * t ^ 4
  hchannel : ∀ (ζ : ℂ) (t : ℝ), 0 < t →
    t ^ 2 * (Complex.normSq ζ * commExp - 2 * g * (ζ * crossExp).re + (g / 2) * κ)
      + rem ζ t ≥ 0
  μF : MeasureTheory.Measure ℝ
  hμF_support : ∀ᵐ E ∂μF, 0 ≤ E
  ρ : ℝ → ℝ
  hρ_meas : Measurable ρ
  hρ_nonneg : ∀ᵐ E ∂μF, 0 ≤ ρ E
  hρ_int : MeasureTheory.Integrable (fun E => ρ E ^ 2 * E) μF
  hρ_norm : ∫ E, ρ E ^ 2 * E ∂μF ≤ κ / (2 * g)
  hμF_radon : μF = μF.withDensity (fun E => ENNReal.ofReal (ρ E * E))
  hμF_finite : μF Set.univ < ⊤
  /-- Chosen `2 × 2` inverse-moment matrix density representative on the Brillouin zone
  (excluding the singular acoustic atom at `k = 0`). -/
  M_ir : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  hM_ir_bound : ∀ (k1 k2 : ℝ) (v : Fin 2 → ℂ),
    let Kv := (blochK k1 k2).mulVec v
    (2 : ℝ) * (star Kv ⬝ᵥ (M_ir k1 k2).mulVec Kv).re
      ≤ (1 / g) * (star v ⬝ᵥ (blochK k1 k2).mulVec v).re

/-- Input data for Lemma 3.2 (`C_{6v}`-Averaging Reduction). -/
structure C6vStateData (Obs : Type*) (Field : Type*) where
  ω : DihedralGroup 6 → Obs → ℂ
  g : ℝ
  hg_pos : 0 < g
  ε0 : ℝ
  bondOp : Fin 3 → Obs
  hbond_avg : ∀ α : Fin 3,
    ((∑ γ : DihedralGroup 6, ω γ (bondOp α)) / 12) = (((2 / 3 : ℝ) * ε0 : ℝ) : ℂ)
  commH : Obs → Obs
  hstat : ∀ (γ : DihedralGroup 6) (O : Obs), ω γ (commH O) = 0
  pertOp : Obs → Obs
  hpert : ∀ (γ : DihedralGroup 6) (O : Obs), 0 ≤ (ω γ (pertOp O)).re
  sourceOp : Field → Obs → Obs
  kappa : Field → ℝ
  hkraus : ∀ (γ : DihedralGroup 6) (h : Field) (B : Obs),
    0 ≤ (ω γ (pertOp B)).re - 2 * g * (ω γ (sourceOp h B)).re + (g / 2) * kappa h
  ballSeq : DihedralGroup 6 → ℕ → ℝ
  mSq : ℝ
  hball_tendsto : Filter.Tendsto (ballSeq 1) Filter.atTop (nhds mSq)
  hball_diff : ∃ C : ℝ, ∀ (γ : DihedralGroup 6) (R : ℕ),
    |ballSeq γ R - ballSeq 1 R| ≤ C / ((R : ℝ) + 1)

/-! ## Section 4: `J = 3` Stieltjes Factorization, Even-`J` No-Go, and Band-Diagonal Weights -/

/-- Exact `J = 3` Stieltjes polynomial `P_{ξ₁, ξ₂}(x)`. -/
noncomputable def stieltjesJ3Poly (ξ₁ ξ₂ x : ℝ) : ℝ :=
  let σ := ξ₁ + ξ₂
  let p := ξ₁ * ξ₂
  ((x - ξ₁) ^ 2 * (x - ξ₂) ^ 2 * (x ^ 2 + 2 * σ * x + σ ^ 2 + p)) / (2 * p * σ ^ 3)

/-- Constant coefficient `λ = p (σ² + p) / (2 σ³)` of `P_{ξ₁, ξ₂}`. -/
noncomputable def stieltjesJ3Lambda (ξ₁ ξ₂ : ℝ) : ℝ :=
  let σ := ξ₁ + ξ₂
  let p := ξ₁ * ξ₂
  p * (σ ^ 2 + p) / (2 * σ ^ 3)

/-- `x²` coefficient `α₁ = (σ⁴ - σ² p + 3 p²) / (2 p σ³)` of `P_{ξ₁, ξ₂}`. -/
noncomputable def stieltjesJ3Alpha1 (ξ₁ ξ₂ : ℝ) : ℝ :=
  let σ := ξ₁ + ξ₂
  let p := ξ₁ * ξ₂
  (σ ^ 4 - σ ^ 2 * p + 3 * p ^ 2) / (2 * p * σ ^ 3)

/-- `x⁴` coefficient `α₃ = (3 p - 2 σ²) / (2 p σ³)` of `P_{ξ₁, ξ₂}`. -/
noncomputable def stieltjesJ3Alpha3 (ξ₁ ξ₂ : ℝ) : ℝ :=
  let σ := ξ₁ + ξ₂
  let p := ξ₁ * ξ₂
  (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3)

/-- `x⁶` coefficient `α₅ = 1 / (2 p σ³)` of `P_{ξ₁, ξ₂}`. -/
noncomputable def stieltjesJ3Alpha5 (ξ₁ ξ₂ : ℝ) : ℝ :=
  let σ := ξ₁ + ξ₂
  let p := ξ₁ * ξ₂
  1 / (2 * p * σ ^ 3)

/-- Kraus polynomial `q(x) = (σ - x) / p`. -/
noncomputable def stieltjesJ3Q (ξ₁ ξ₂ x : ℝ) : ℝ :=
  ((ξ₁ + ξ₂) - x) / (ξ₁ * ξ₂)

/-- Ring of real-coefficient two-variable Laurent polynomials `ℝ[z₁^{±1}, z₂^{±1}]`. -/
abbrev Laurent2D := AddMonoidAlgebra ℝ (ℤ × ℤ)

/-- Inversion involution `z₁^a z₂^b ↦ z₁^{-a} z₂^{-b}` on `ℝ[z₁^{±1}, z₂^{±1}]`. -/
noncomputable def laurentStar : Laurent2D →+* Laurent2D :=
  AddMonoidAlgebra.mapDomainRingHom ℝ
    (AddMonoidHom.mk' (fun p : ℤ × ℤ => -p) (fun a b => neg_add a b))

/-- Honeycomb Laurent structure factor `f = 1 + z₁⁻¹ + z₂⁻¹ ∈ ℝ[z₁^{±1}, z₂^{±1}]`. -/
noncomputable def laurentF : Laurent2D :=
  AddMonoidAlgebra.single (0, 0) 1
    + AddMonoidAlgebra.single (-1, 0) 1
    + AddMonoidAlgebra.single (0, -1) 1

/-- Conjugate structure factor `f* = 1 + z₁ + z₂ ∈ ℝ[z₁^{±1}, z₂^{±1}]`. -/
noncomputable def laurentFStar : Laurent2D :=
  laurentStar laurentF

/-- Honeycomb `2 × 2` Bloch adjacency matrix over `ℝ[z₁^{±1}, z₂^{±1}]`. -/
noncomputable def laurentA : Matrix (Fin 2) (Fin 2) Laurent2D :=
  !![0, laurentF; laurentFStar, 0]

/-- Evaluation of a Laurent polynomial `φ ∈ ℝ[z₁^{±1}, z₂^{±1}]` at `(k₁, k₂) ∈ ℝ²`. -/
noncomputable def evalLaurent (φ : Laurent2D) (k1 k2 : ℝ) : ℂ :=
  ∑ R ∈ φ.coeff.support,
    (φ.coeff R : ℂ) * Complex.exp (Complex.I * ((R.1 : ℝ) * k1 + (R.2 : ℝ) * k2))

/-- Real cosine-polynomial evaluation `∑_R c_R cos(R₁ k₁ + R₂ k₂)`. -/
noncomputable def evalCosine (φ : Laurent2D) (k1 k2 : ℝ) : ℝ :=
  ∑ R ∈ φ.coeff.support, φ.coeff R * Real.cos ((R.1 : ℝ) * k1 + (R.2 : ℝ) * k2)

/-- Data for a `k`-node Gaussian quadrature measure `ν_opt = ∑_{j=1}^m w_j δ_{t_j}`
matching moments `0, ..., 2k - 1` of a positive measure on `[0, ∞)`. -/
structure EvenJQuadratureData (k : ℕ) where
  hk_pos : 0 < k
  A : ℝ
  mom : Fin (2 * k) → ℝ
  m : ℕ
  hm_pos : 0 < m
  hm_le : m ≤ k
  w : Fin m → ℝ
  t : Fin m → ℝ
  hw_pos : ∀ j, 0 < w j
  ht_nonneg : ∀ j, 0 ≤ t j
  hmatch0 : ∑ j : Fin m, w j = A
  hmatch : ∀ r : Fin (2 * k), r.val + 1 < 2 * k →
    ∑ j : Fin m, w j * t j ^ (r.val + 1) = mom r
  hpos_top : ∀ rLast : Fin (2 * k), rLast.val + 1 = 2 * k →
    0 ≤ mom rLast - ∑ j : Fin m, w j * t j ^ (2 * k)

/-! ## Section 5: Brick-Wall Strip-MPS Energy and Contraction Bounds -/

/-- Exact `8`-site support of the canonical seam gate `Q_{s,0}`. -/
def seamGateSupport : Finset (ℤ × ℤ) :=
  {(1, -1), (3, -1), (2, -2), (2, -1), (1, 0), (3, 0), (2, 0), (2, 1)}

/-- Brick-wall honeycomb adjacency predicate in `(x, y) ∈ ℤ × ℤ`. -/
def brickAdj (u v : ℤ × ℤ) : Prop :=
  (u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨
  (u.1 = v.1 ∧
    ((v.2 = u.2 + 1 ∧ (u.1 + u.2) % 2 = 0) ∨
     (u.2 = v.2 + 1 ∧ (v.1 + v.2) % 2 = 0)))

instance : DecidableRel brickAdj := by
  intro u v
  unfold brickAdj
  infer_instance

/-- Input data for Theorem 5.1 (Honeycomb Strip-MPS Thermodynamic Energy Certificate). -/
structure StripMPSData where
  W : ℕ
  hW_ge : 4 ≤ W
  Lpatch : ℕ
  hL_ge : 10 ≤ Lpatch
  δch : ℝ
  hδ_nonneg : 0 ≤ δch
  eX : ℝ
  eY : ℝ
  eZ : ℝ
  eX_exact : ℝ
  eY_exact : ℝ
  eZ_exact : ℝ
  ρX : ℝ
  ρY : ℝ
  ρZ : ℝ
  hρX_nonneg : 0 ≤ ρX
  hρY_nonneg : 0 ≤ ρY
  hρZ_nonneg : 0 ≤ ρZ
  herrX : |eX_exact - eX| ≤ ρX
  herrY : |eY_exact - eY| ≤ ρY
  herrZ : |eZ_exact - eZ| ≤ ρZ
  ε0 : ℝ → ℝ
  /-- Variational energy inequality for the aligned strip-patch state. -/
  hvar_patch : ∀ Δ : ℝ, 0 ≤ Δ →
    ε0 Δ ≤ (eX_exact + eY_exact + Δ * eZ_exact)
      + (3 / 2 : ℝ) * ((2 + Δ) / 4) * (2 * ((Lpatch : ℝ) + 5) * δch)
      + (8 / (Lpatch : ℝ)) * (3 / 2 : ℝ) * max (1 : ℝ) ((1 + Δ) / 2)
  /-- Variational expectations `eRotX Δ`, `eRotY Δ` of `H_Δ` in the `π/2`-rotated
  ground states of `H_{2/(1+Δ)}`, whose average equals `((1 + Δ)/2) ε₀(2/(1+Δ))`. -/
  eRotX : ℝ → ℝ
  eRotY : ℝ → ℝ
  hrot_varX : ∀ Δ : ℝ, 0 ≤ Δ → Δ < 1 → ε0 Δ ≤ eRotX Δ
  hrot_varY : ∀ Δ : ℝ, 0 ≤ Δ → Δ < 1 → ε0 Δ ≤ eRotY Δ
  hrot_avg : ∀ Δ : ℝ, 0 ≤ Δ → Δ < 1 →
    (eRotX Δ + eRotY Δ) / 2 = ((1 + Δ) / 2) * ε0 (2 / (1 + Δ))

/-- Recurrence `e_{t+1} = e_t + 3 b_max (1 + e_t) + 3 d_virt √d_virt / U`. -/
noncomputable def contractionErrRec (bmax dVirt U : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    let e := contractionErrRec bmax dVirt U t
    e + 3 * bmax * (1 + e) + 3 * dVirt * Real.sqrt dVirt / U

/-- Input data for Lemma 5.2 (Exact Fixed-Point Contraction, Channel-Defect, and
Cayley-Inverse Bounds). -/
structure ContractionNormData (n : ℕ) where
  W : ℕ
  hW_ge : 4 ≤ W
  U : ℝ
  hU_pos : 0 < U
  dIn : ℝ
  dOut : ℝ
  dVirt : ℝ
  hdIn_nonneg : 0 ≤ dIn
  hdOut_nonneg : 0 ≤ dOut
  hdVirt_pos : 0 < dVirt
  normR_F : ℝ
  normN_F : ℝ
  hR_nonneg : 0 ≤ normR_F
  hN_nonneg : 0 ≤ normN_F
  bMax : ℝ
  hb_i_le : (normR_F + dIn) / U ≤ bMax
  hb_i_small : (normR_F + dIn) / U ≤ 3
  Ωskew : Matrix (Fin n) (Fin n) ℝ
  hΩ_skew : Ωskew.transpose = -Ωskew
  εgate : ℝ
  hεgate_nonneg : 0 ≤ εgate

/-! ## Section 6 & Appendix B: Integer Lower Schur Complements, Ordered-Gap, and LRO -/

/-- Exact signed-integer lower Schur complement trailing update:
`A'_{ij} = C_{ij} - ⌈b_i b_j / p⌉ - d_tr δ_{ij}`. -/
def integerLowerSchurStep {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  let p : ℤ := A 0 0
  Matrix.of fun i j =>
    let bi : ℤ := A i.succ 0
    let bj : ℤ := A j.succ 0
    let ceilDiv : ℤ := -((- (bi * bj)) / p)
    A i.succ j.succ - ceilDiv - (if i = j then (n : ℤ) else 0)

/-- Inductive certificate that all integer lower Schur pivots are strictly positive. -/
def AllLowerSchurPivotsPos : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℤ → Prop
  | 0, _ => True
  | _ + 1, A => 0 < A 0 0 ∧ AllLowerSchurPivotsPos (integerLowerSchurStep A)

/-- Ordered-gap coordinates `a(r, ξ) = r(3 - ξ)/6`, `b(r, ξ) = r ξ / 3`, and `y_+²(a, b)`. -/
noncomputable def gapA (r ξ : ℝ) : ℝ := r * (3 - ξ) / 6
noncomputable def gapB (r ξ : ℝ) : ℝ := r * ξ / 3
noncomputable def yPlusSqAB (a b : ℝ) : ℝ :=
  1 - (4 / 9 : ℝ) * (Real.sin (Real.pi * a) ^ 2
    + Real.sin (Real.pi * b) ^ 2
    + Real.sin (Real.pi * (a + b)) ^ 2)

/-- Fourth-shell angular harmonic observables `H_L` and `H_S`. -/
noncomputable def angularHL (k1 k2 : ℝ) : ℝ :=
  (Real.cos (2 * k1) + Real.cos (2 * k2) + Real.cos (2 * (k1 - k2))) / 3

noncomputable def angularHS (k1 k2 : ℝ) : ℝ :=
  (Real.cos (k1 + k2) + Real.cos (2 * k1 - k2) + Real.cos (k1 - 2 * k2)) / 3

/-- Six-site point witness at a fixed anisotropy (`Δ = 0` or `Δ = 2`):
separates matrix positive definiteness, strict positivity of the state expectation,
nonnegative variational energy gain, and the analytical comparison with `m² - b`. -/
structure PointWitness6 (N : ℕ) where
  b : ℝ
  μ : ℝ
  hμ_nonneg : 0 ≤ μ
  energyGain : ℝ
  henergy_nonneg : 0 ≤ energyGain
  M : Matrix (Fin N) (Fin N) ℝ
  hPos : M.PosDef
  evalM : ℝ
  heval_pos : M.PosDef → 0 < evalM
  mSqVal : ℝ
  heval_upper : evalM ≤ mSqVal - b - μ * energyGain

/-- Easy-plane affine segment witness on `[ΔL, ΔR]`:
separates endpoint matrix positivity, state positivity `0 < evalM Δ`, and
the analytical witness comparison `evalM Δ ≤ mXSq Δ - b`. -/
structure EasyPlaneSegmentWitness (N : ℕ) where
  ΔL : ℝ
  ΔR : ℝ
  hΔ_le : ΔL ≤ ΔR
  b : ℝ
  M0 : Matrix (Fin N) (Fin N) ℝ
  M1 : Matrix (Fin N) (Fin N) ℝ
  hPosL : (M0 + ΔL • M1).PosDef
  hPosR : (M0 + ΔR • M1).PosDef
  evalM : ℝ → ℝ
  heval_pos : ∀ Δ : ℝ, ΔL ≤ Δ → Δ ≤ ΔR → (M0 + Δ • M1).PosDef → 0 < evalM Δ
  mXSq : ℝ → ℝ
  heval_upper : ∀ Δ : ℝ, ΔL ≤ Δ → Δ ≤ ΔR → evalM Δ ≤ mXSq Δ - b

/-- Easy-axis secant segment witness on `[ΔL, ΔR]` (`0 < ΔL < ΔR`):
separates endpoint matrix positivity, state positivity `0 < evalM Δ`, and the
secant comparison `evalM Δ ≤ mZSq Δ - b - (sSec Δ - √(2/Δ)) * (α₀ + α_X c̄_X(Δ))`. -/
structure EasyAxisSegmentWitness (N : ℕ) where
  ΔL : ℝ
  ΔR : ℝ
  hΔL_pos : 0 < ΔL
  hΔ_lt : ΔL < ΔR
  b : ℝ
  yL : ℝ
  yR : ℝ
  hyL : Real.sqrt (2 / ΔL) ≤ yL
  hyR : Real.sqrt (2 / ΔR) ≤ yR
  M0 : Matrix (Fin N) (Fin N) ℝ
  M1 : Matrix (Fin N) (Fin N) ℝ
  hPosL : (M0 + ΔL • M1).PosDef
  hPosR : (M0 + ΔR • M1).PosDef
  α0 : ℝ
  αX : ℝ
  hα0_nonneg : 0 ≤ α0
  hαX_nonneg : 0 ≤ αX
  cBarX : ℝ → ℝ
  hcBarX_nonneg : ∀ Δ : ℝ, ΔL ≤ Δ → Δ ≤ ΔR → 0 ≤ cBarX Δ
  evalM : ℝ → ℝ
  heval_pos : ∀ Δ : ℝ, ΔL ≤ Δ → Δ ≤ ΔR → (M0 + Δ • M1).PosDef → 0 < evalM Δ
  mZSq : ℝ → ℝ
  heval_upper : ∀ Δ : ℝ, ΔL ≤ Δ → Δ ≤ ΔR →
    let sSec := yL + (yR - yL) * (Δ - ΔL) / (ΔR - ΔL)
    evalM Δ ≤ mZSq Δ - b - (sSec - Real.sqrt (2 / Δ)) * (α0 + αX * cBarX Δ)

/-- Certificate bundle for Theorem 6.1 covering the two point witnesses (`Δ = 0, 2`)
and ten continuous anisotropy segments on `[0, 47/100] ∪ [13399/10000, 2]`. -/
structure IntervalCertBundle where
  mXSq : ℝ → ℝ
  mZSq : ℝ → ℝ
  pt0 : Σ N, PointWitness6 N
  hpt0 : pt0.2.b = 1 / 100 ∧ pt0.2.μ = 1522 / 1000 ∧ pt0.2.mSqVal = mXSq 0
  pt2 : Σ N, PointWitness6 N
  hpt2 : pt2.2.b = 1 / 25 ∧ pt2.2.μ = 1919 / 1000 ∧ pt2.2.mSqVal = mZSq 2
  ep1 : Σ N, EasyPlaneSegmentWitness N
  hep1_range : ep1.2.ΔL = 0 ∧ ep1.2.ΔR = 8 / 25 ∧ ep1.2.b = 1 / 1000 ∧ ep1.2.mXSq = mXSq
  ep2 : Σ N, EasyPlaneSegmentWitness N
  hep2_range : ep2.2.ΔL = 8 / 25 ∧ ep2.2.ΔR = 2 / 5 ∧ ep2.2.b = 1 / 20000 ∧ ep2.2.mXSq = mXSq
  ep3 : Σ N, EasyPlaneSegmentWitness N
  hep3_range : ep3.2.ΔL = 2 / 5 ∧ ep3.2.ΔR = 203 / 500 ∧ ep3.2.b = 1 / 100000 ∧ ep3.2.mXSq = mXSq
  ep4 : Σ N, EasyPlaneSegmentWitness N
  hep4_range : ep4.2.ΔL = 203 / 500 ∧ ep4.2.ΔR = 821 / 2000 ∧ ep4.2.b = 1 / 100000 ∧ ep4.2.mXSq = mXSq
  ep5 : Σ N, EasyPlaneSegmentWitness N
  hep5_range : ep5.2.ΔL = 821 / 2000 ∧ ep5.2.ΔR = 47 / 100 ∧ ep5.2.b = 1 / 100000 ∧ ep5.2.mXSq = mXSq
  ea1 : Σ N, EasyAxisSegmentWitness N
  hea1_range : ea1.2.ΔL = 13399 / 10000 ∧ ea1.2.ΔR = 2731 / 2000 ∧ ea1.2.b = 1 / 200000 ∧ ea1.2.mZSq = mZSq
  ea2 : Σ N, EasyAxisSegmentWitness N
  hea2_range : ea2.2.ΔL = 2731 / 2000 ∧ ea2.2.ΔR = 1367 / 1000 ∧ ea2.2.b = 1 / 200000 ∧ ea2.2.mZSq = mZSq
  ea3 : Σ N, EasyAxisSegmentWitness N
  hea3_range : ea3.2.ΔL = 1367 / 1000 ∧ ea3.2.ΔR = 11 / 8 ∧ ea3.2.b = 1 / 10000 ∧ ea3.2.mZSq = mZSq
  ea4 : Σ N, EasyAxisSegmentWitness N
  hea4_range : ea4.2.ΔL = 11 / 8 ∧ ea4.2.ΔR = 7 / 5 ∧ ea4.2.b = 1 / 10000 ∧ ea4.2.mZSq = mZSq
  ea5 : Σ N, EasyAxisSegmentWitness N
  hea5_range : ea5.2.ΔL = 7 / 5 ∧ ea5.2.ΔR = 2 ∧ ea5.2.b = 1 / 1000 ∧ ea5.2.mZSq = mZSq

/-- Input data for Theorem 6.2 (Self-Contained Closure of `[2, ∞)`). -/
structure TailCertData where
  mZSq : ℝ → ℝ
  ε0 : ℝ → ℝ
  cBarX : ℝ → ℝ
  cBarZ : ℝ → ℝ
  henergy : ∀ Δ : ℝ, 2 ≤ Δ → 2 * cBarX Δ + Δ * cBarZ Δ = -(2 / 3 : ℝ) * ε0 Δ
  hcBarX_nonneg : ∀ Δ : ℝ, 2 ≤ Δ → 0 ≤ cBarX Δ
  hcBarZ_le : ∀ Δ : ℝ, 2 ≤ Δ → cBarZ Δ ≤ 1 / 4
  hcircuit3 : ∀ Δ : ℝ, 2 ≤ Δ →
    ε0 Δ ≤ -2 * (778494904164 / 9294114390625 : ℝ)
      - Δ * (232160277450015465924778563 / 691044498448181720703125000 : ℝ)
  evalM2 : ℝ → ℝ
  hevalM2_pos : ∀ Δ : ℝ, 2 ≤ Δ → 0 < evalM2 Δ
  hevalM2_upper : ∀ Δ : ℝ, 2 ≤ Δ →
    evalM2 Δ ≤ mZSq Δ - (1 / 25 : ℝ)
      - (1919 / 1000 : ℝ) * (2 * cBarX Δ + 2 * cBarZ Δ - 839 / 1500)
  handerson : (∀ v : Fin 16 → ℝ, 0 ≤ dotProduct v ((starHam + (5 / 4 : ℝ) • 1).mulVec v)) →
    ∀ Δ : ℝ, 2 ≤ Δ → 2 * cBarX Δ + cBarZ Δ ≤ 5 / 12
  hneel : (∀ Δ : ℝ, ((bondHam Δ) (0, 1) (0, 1)).re = -Δ / 4) →
    ∀ Δ : ℝ, 2 ≤ Δ → ε0 Δ ≤ -(3 / 8 : ℝ) * Δ
  I_BZ : ℝ
  hIBZ_nonneg : 0 ≤ I_BZ
  hIBZ_upper : I_BZ ≤ 223797137744248682319 / 147573952589676412928
  hsumrule_const : ∀ Δ : ℝ, 2 ≤ Δ →
    mZSq Δ ≥ (1 / 4 : ℝ) - Real.sqrt (cBarX Δ / (2 * Δ)) * I_BZ

/-! ## Section 7: `C_{6v} × SU(2)` Characters, Riordan Numbers, and Hexagon Excitation Brackets -/

/-- Exact character values of the `2`D irreps `E₁` and `E₂` of `C_{6v} ≅ D_6`. -/
def charE1 : DihedralGroup 6 → ℤ
  | DihedralGroup.r k =>
      match k.val with
      | 0 => 2
      | 1 => 1
      | 2 => -1
      | 3 => -2
      | 4 => -1
      | _ => 1
  | DihedralGroup.sr _ => 0

def charE2 : DihedralGroup 6 → ℤ
  | DihedralGroup.r k =>
      match k.val with
      | 0 => 2
      | 1 => -1
      | 2 => -1
      | 3 => 2
      | 4 => -1
      | _ => -1
  | DihedralGroup.sr _ => 0

/-- Riordan numbers `R(n)` (`R(0)=1, R(2)=1, R(4)=3, R(6)=15, R(8)=91`). -/
def riordan : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n + 1) * (2 * riordan (n + 1) + 3 * riordan n)) / (n + 3)

/-- Certified `192`-bit Arb two-sided bracket data for Proposition 7.2 (Table 5). -/
structure HexagonBracketCertData where
  L_stat : Fin 4 → ℝ
  S_stat : Fin 4 → ℝ
  F_exc : Fin 4 → ℝ
  hchain : ∀ i : Fin 4, L_stat i ≤ S_stat i ∧ S_stat i ≤ F_exc i
  hL_bounds :
    (0.04149738206 ≤ L_stat 0 ∧ L_stat 0 ≤ 0.04149745488) ∧
    (0.02668903859 ≤ L_stat 1 ∧ L_stat 1 ≤ 0.02668909697) ∧
    (0.00404854492 ≤ L_stat 2 ∧ L_stat 2 ≤ 0.00404861689) ∧
    (0.07795646931 ≤ L_stat 3 ∧ L_stat 3 ≤ 0.07795654075)
  hSF_bounds :
    (0.04442676202 ≤ S_stat 0 ∧ F_exc 0 ≤ 0.04442684398) ∧
    (0.02823608897 ≤ S_stat 1 ∧ F_exc 1 ≤ 0.02823614218) ∧
    (0.00551631462 ≤ S_stat 2 ∧ F_exc 2 ≤ 0.00551637366) ∧
    (0.08244735042 ≤ S_stat 3 ∧ F_exc 3 ≤ 0.08244739991)

end HoneycombXY
