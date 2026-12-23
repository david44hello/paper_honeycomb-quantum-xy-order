-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-! # Zero-temperature Néel order of the spin-1/2 honeycomb XXZ model
The statements of all six main theorems of the paper, 2.2, 3.1, 4.1, 5.1, 6.1 and 6.2, of Proposition 4.2 and of the symmetry breaking in Section
1.1, with all their definitions. Theorems 2.2, 3.1, 4.1, 5.1, 6.2(2), Proposition 4.2 and the symmetry breaking have no hypothesis beyond their own
conditions. Theorems 6.1 and 6.2(1) and the energy bound at `Δ = 1` have named computer checks as hypotheses: the exact energy of a circuit
(`CircuitCheck`), rational enclosures of integrals (`PlaneCheck`, `AxisCheck`), positive pivots of explicit integer matrices
(`SegmentRecord.PivotCheck`), and the output of an exact integer program for three strip states (`StripCheck`). At the points `Δ = 0` and `Δ = 2`
these are statements about given numbers. For the segments and the strip states they say that data with the stated results exist, and these data are
public. Public programs have checked them, and Lean does not repeat these computations. Programs and data: doi 10.5281/zenodo.25349143. The short
lemmas between the definitions are used inside definitions. -/

noncomputable section
namespace HoneycombXXZ

open scoped Matrix ComplexConjugate InnerProductSpace ComplexOrder
open Matrix Filter Topology MeasureTheory

/-! ## Spin operators of a spin-1/2 system -/
/-- Operators of the spin-1/2 system with sites `V`, as matrices in the `Z`-basis. -/ abbrev Op (V : Type*) := Matrix (V → Bool) (V → Bool) ℂ
/-- The three spin axes. -/ inductive Axis
  | X | Y | Z
  deriving DecidableEq
/-- The spin matrices `σˣ/2`, `σʸ/2`, `σᶻ/2` on `ℂ²`, with `false = |0⟩` and `true = |1⟩`. -/ def spinMatrix : Axis → Matrix Bool Bool ℂ
  | .X => fun s t => if s = t then 0 else 1 / 2 | .Y => fun s t => if s = t then 0 else if s then Complex.I / 2 else -Complex.I / 2
  | .Z => fun s t => if s = t then (if s then -1 / 2 else 1 / 2) else 0
open Classical in
/-- `embed f A` lets the operator `A` of the system `W` act on the sites `f w` of the system `V`, and as the identity on all other sites of `V` (for an injective map `f`). -/
def embed {W V : Type*} (f : W → V) (A : Op W) : Op V := fun s t => if ∀ v, v ∉ Set.range f → s v = t v then A (s ∘ f) (t ∘ f) else 0
/-- The spin operator `Sᵃ` at the site `u`. -/
def spin {V : Type*} (a : Axis) (u : V) : Op V := embed (fun _ : Unit => u) fun s t => spinMatrix a (s ()) (t ())
/-- The smallest real part of `⟨v, M v⟩` over unit vectors `v`, for a nonempty index set. For a Hermitian matrix this is the ground-state energy, that is, the
smallest eigenvalue. -/
def groundEnergy {n : Type*} [Fintype n] (M : Matrix n n ℂ) : ℝ := sInf {E : ℝ | ∃ v : n → ℂ, star v ⬝ᵥ v = 1 ∧ E = (star v ⬝ᵥ M *ᵥ v).re}
/-- `P` is the orthogonal projection onto the eigenspace of the smallest eigenvalue of `M`. -/
structure IsGroundProjection {n : Type*} [Fintype n] [DecidableEq n] (M P : Matrix n n ℂ) : Prop where
  isHermitian : P.IsHermitian
  idempotent : P * P = P
  range_eq : ∀ v : n → ℂ, P *ᵥ v = v ↔ M *ᵥ v = (groundEnergy M : ℂ) • v
/-! ## Embeddings of spin systems -/
variable {U V W : Type*}
section Basic
theorem embed_add (f : W → V) (A B : Op W) : embed f (A + B) = embed f A + embed f B := by sorry
theorem embed_zero (f : W → V) : embed f (0 : Op W) = 0 := by sorry
theorem embed_conjTranspose (f : W → V) (A : Op W) : embed f Aᴴ = (embed f A)ᴴ := by sorry
theorem embed_one [DecidableEq W] [DecidableEq V] [Fintype W] [Fintype V] (f : W → V) : embed f (1 : Op W) = 1 := by sorry
/-- Embedding along `f` and then along `g` is embedding along the composition. -/
theorem embed_embed {g : V → U} (hg : Function.Injective g) (f : W → V) (A : Op W) : embed g (embed f A) = embed (g ∘ f) A := by sorry
theorem embed_id (A : Op V) : embed id A = A := by sorry
end Basic
section Mul
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
theorem embed_mul {f : W → V} (hf : Function.Injective f) (A B : Op W) : embed f (A * B) = embed f A * embed f B := by sorry
theorem embed_algebraMap (f : W → V) (c : ℂ) : embed f (algebraMap ℂ (Op W) c) = algebraMap ℂ (Op V) c := by sorry
/-- The embedding along an injective map of sites, as a homomorphism of star algebras. -/ def embedHom (f : W ↪ V) : Op W →⋆ₐ[ℂ] Op V where
  toFun := embed f
  map_one' := embed_one f
  map_mul' := embed_mul f.injective
  map_zero' := embed_zero f
  map_add' := embed_add f
  commutes' := embed_algebraMap f
  map_star' := embed_conjTranspose f
end Mul
/-! ## The honeycomb lattice and the XXZ Hamiltonian -/
/-- Unit cells `(i, j)` of the infinite honeycomb lattice. -/ abbrev Cell := ℤ × ℤ
/-- Sites over a set `G` of cells: `(c, false)` is `A(c)` and `(c, true)` is `B(c)`. -/ abbrev SiteOf (G : Type*) := G × Bool
/-- Sites of the infinite honeycomb lattice. -/ abbrev Site := SiteOf Cell
/-- `A(c)` is bonded to `B(c + step α)` for the three bond directions `α = 0, 1, 2`. -/ def step : Fin 3 → Cell := ![(0, 0), (-1, 0), (0, -1)]
/-- The ordering component: `X` (easy plane) or `Z` (easy axis). -/ inductive Comp
  | X | Z
  deriving DecidableEq
/-- The spin axis of an ordering component. -/ def Comp.axis : Comp → Axis
  | .X => .X | .Z => .Z
/-- The coupling `g` of the ordering component: `1` for `X` and `Δ` for `Z`. -/ def Comp.coupling (Δ : ℝ) : Comp → ℝ
  | .X => 1 | .Z => Δ
/-- The sublattice sign `η`: `+1` on `A` and `-1` on `B`. -/ def sublatticeSign (s : Bool) : ℝ := if s then -1 else 1
/-- The staggered spin `τ_u = η_u O_u` of the ordering component. -/
def staggered {G : Type*} (a : Comp) (u : SiteOf G) : Op (SiteOf G) := (sublatticeSign u.2 : ℂ) • spin a.axis u
section Bonds
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- The bond term `h_{uv}(Δ) = X_u X_v + Y_u Y_v + Δ Z_u Z_v`. -/
def bondTerm (Δ : ℝ) (u v : V) : Op V := spin .X u * spin .X v + spin .Y u * spin .Y v + (Δ : ℂ) • (spin .Z u * spin .Z v)
end Bonds
/-- The bond term with a real site field `h`: `h_{uv}(Δ) - g (h_u - h_v) (τ_u - τ_v) + (g/2) (h_u - h_v)²`. Summed over all bonds this is `H_Δ - g (τ, K h) + (g/2)
(h, K h)` with the graph Laplacian `K`. -/
def fieldBondTerm {G : Type*} [Fintype G] [DecidableEq G] (Δ : ℝ) (a : Comp) (h : SiteOf G → ℝ) (u v : SiteOf G) : Op (SiteOf G) := bondTerm Δ u v
    - ((a.coupling Δ * (h u - h v) : ℝ) : ℂ) • (staggered a u - staggered a v) + ((a.coupling Δ / 2 * (h u - h v) ^ 2 : ℝ) : ℂ) • 1
open Classical in
/-- The Hamiltonian `H_Δ(h)` on a finite set `C` of cells with open boundary: the sum over all bonds with both ends in `C`. -/
def openHamiltonian (Δ : ℝ) (a : Comp) (C : Finset Cell) (h : Site → ℝ) : Op (SiteOf C) := ∑ c : C, ∑ α : Fin 3, if hc : (c : Cell) + step α ∈ C then
      fieldBondTerm Δ a (fun u : SiteOf C => h (u.1, u.2)) (c, false) (⟨c + step α, hc⟩, true) else 0
/-- The cells of `C` that have a neighbouring cell outside `C`. -/
def boundaryCells (C : Finset Cell) : Finset Cell := C.filter fun c => c + (1, 0) ∉ C ∨ c + (-1, 0) ∉ C ∨ c + (0, 1) ∉ C ∨ c + (0, -1) ∉ C
/-- A Følner sequence of nonempty finite sets of cells: the boundary is a vanishing fraction. -/
def IsFolner (C : ℕ → Finset Cell) : Prop := (∀ n, (C n).Nonempty) ∧ Tendsto (fun n => ((boundaryCells (C n)).card : ℝ) / (C n).card) atTop (𝓝 0)
/-- A real site field that is periodic in both lattice directions. -/
def IsPeriodicField (h : Site → ℝ) : Prop := ∃ P : ℕ, 0 < P ∧ ∀ (c d : Cell) (s : Bool), h (c + (P : ℤ) • d, s) = h (c, s)
/-- `e` is the ground-state energy per site of `H_Δ(h)` in the thermodynamic limit: the energies per site of finite pieces with open boundary converge to `e` along
every Følner sequence, in particular along all boxes whose two side lengths tend to infinity. -/
def IsEnergyDensity (Δ : ℝ) (a : Comp) (h : Site → ℝ) (e : ℝ) : Prop := ∀ C : ℕ → Finset Cell, IsFolner C →
    Tendsto (fun n => groundEnergy (openHamiltonian Δ a (C n) h) / (2 * (C n).card)) atTop (𝓝 e)
/-- A periodic domain: a lattice `Γ` of periods together with a finite fundamental cell. -/ structure PeriodicDomain where
  /-- the lattice of periods -/ periods : AddSubgroup Cell
  /-- the fundamental cell -/ cells : Finset Cell
  /-- each cell of the lattice is a translate by a period of exactly one cell in `cells` -/
  existsUnique : ∀ x : Cell, ∃! c, c ∈ cells ∧ x - c ∈ periods
namespace PeriodicDomain
variable (D : PeriodicDomain)
/-- The finite group of cells of the periodic domain. -/ abbrev Torus : Type := Cell ⧸ D.periods
theorem finite_torus : Finite D.Torus := by sorry
instance : Finite D.Torus := D.finite_torus
instance : Fintype D.Torus := Fintype.ofFinite _
instance : DecidableEq D.Torus := Classical.decEq _
/-- The projection of the infinite lattice onto the periodic domain. -/ def proj (u : Site) : SiteOf D.Torus := (QuotientAddGroup.mk u.1, u.2)
/-- The XXZ Hamiltonian `H_Δ` of the periodic domain. -/
def hamiltonian (Δ : ℝ) : Op (SiteOf D.Torus) := ∑ c : D.Torus, ∑ α : Fin 3, bondTerm Δ (c, false) (c + QuotientAddGroup.mk (step α), true)
end PeriodicDomain
/-! ## Local observables, states, and periodic-limit ground states -/
/-- The inclusion of a finite set `X` of sites into a larger one. -/ def includeSites {X Y : Finset Site} (h : X ≤ Y) : X ↪ Y where
  toFun x := ⟨x.1, h x.2⟩
  inj' _ _ hxy := Subtype.ext (congrArg (fun z : Y => (z : Site)) hxy)
/-- The inclusion of the observables of a finite set `X` of sites into those of a larger one. -/
def inclusion {X Y : Finset Site} (h : X ≤ Y) : Op X →⋆ₐ[ℂ] Op Y := embedHom (includeSites h)
instance inclusion_directedSystem : DirectedSystem (fun X : Finset Site => Op X) (fun _ _ h => ⇑(inclusion h)) where
  map_self _ A := embed_id A
  map_map _ _ _ hXY hYZ A := embed_embed (includeSites hYZ).injective (includeSites hXY) A
/-- The star algebra of local observables of the infinite honeycomb lattice. -/
def LocalAlgebra : Type := DirectLimit (fun X : Finset Site => Op X) (fun _ _ h => inclusion h)
namespace LocalAlgebra
instance : Ring LocalAlgebra := inferInstanceAs <| Ring (DirectLimit (fun X : Finset Site => Op X) (fun _ _ h => inclusion h))
instance : Algebra ℂ LocalAlgebra := inferInstanceAs <| Algebra ℂ (DirectLimit (fun X : Finset Site => Op X) (fun _ _ h => inclusion h))
instance : StarRing LocalAlgebra := inferInstanceAs <| StarRing (DirectLimit (fun X : Finset Site => Op X) (fun _ _ h => inclusion h))
instance : StarModule ℂ LocalAlgebra := inferInstanceAs <| StarModule ℂ (DirectLimit (fun X : Finset Site => Op X) (fun _ _ h => inclusion h))
/-- An operator on a finite set `X` of sites as a local observable. -/ def ofLocal (X : Finset Site) : Op X →⋆ₐ[ℂ] LocalAlgebra where
  __ := DirectLimit.Algebra.of (fun Y : Finset Site => Op Y) (fun _ _ h => inclusion h) X
  map_star' _ := rfl
/-- The spin operator `Sᵃ` at the site `u`. -/
def spinAt (a : Axis) (u : Site) : LocalAlgebra := ofLocal {u} (spin a ⟨u, Finset.mem_singleton_self u⟩)
/-- The staggered spin `τ_u`. -/ def staggeredAt (a : Comp) (u : Site) : LocalAlgebra := (sublatticeSign u.2 : ℂ) • spinAt a.axis u
/-- The bond term `h_b(Δ)` of the bond `b = (c, α)` that joins `A(c)` and `B(c + step α)`. -/
def bondAt (Δ : ℝ) (b : Cell × Fin 3) : LocalAlgebra := spinAt .X (b.1, false) * spinAt .X (b.1 + step b.2, true)
    + spinAt .Y (b.1, false) * spinAt .Y (b.1 + step b.2, true) + (Δ : ℂ) • (spinAt .Z (b.1, false) * spinAt .Z (b.1 + step b.2, true))
/-- The commutator `[H_Δ, A]` of the infinite Hamiltonian with a local observable: the sum of `h_b A - A h_b` over all bonds. Only the finitely many bonds that meet
the support contribute. -/
def commutatorH (Δ : ℝ) (A : LocalAlgebra) : LocalAlgebra := ∑ᶠ b : Cell × Fin 3, (bondAt Δ b * A - A * bondAt Δ b)
end LocalAlgebra
open LocalAlgebra
/-- A state: a positive normalized linear functional on the local observables. -/ structure State where
  /-- the expectation value -/ toLinearMap : LocalAlgebra →ₗ[ℂ] ℂ
  map_one : toLinearMap 1 = 1
  nonneg : ∀ A : LocalAlgebra, 0 ≤ toLinearMap (star A * A)
instance : CoeFun State fun _ => LocalAlgebra → ℂ := ⟨fun ω => ω.toLinearMap⟩
theorem State.conj_star_mul (ω : State) (A B : LocalAlgebra) : (starRingEnd ℂ) (ω (star A * B)) = ω (star B * A) := by sorry
/-- `ω` is a periodic-limit thermodynamic ground state of `H_Δ`: there are periodic domains whose fundamental cells form a Følner sequence, such that `ω` is the
weak-* limit of the normalized projections `P_n / Tr P_n` onto the ground-state spaces of these periodic domains. These normalized projections have all symmetries
of the domain: translations, spin rotations and reality. -/
def IsPeriodicLimit (Δ : ℝ) (ω : State) : Prop := ∃ (D : ℕ → PeriodicDomain) (P : ∀ n, Op (SiteOf (D n).Torus)), IsFolner (fun n => (D n).cells) ∧
    (∀ n, IsGroundProjection ((D n).hamiltonian Δ) (P n)) ∧ ∀ (X : Finset Site) (A : Op X),
      Tendsto (fun n => (P n * embed (fun x : X => (D n).proj x) A).trace / (P n).trace) atTop (𝓝 (ω (ofLocal X A)))
/-- The graph ball of radius `R` around `A(0,0)`. -/ def graphBall : ℕ → Finset Site
  | 0 => {((0, 0), false)} | R + 1 => graphBall R ∪ (graphBall R).biUnion fun u => Finset.univ.image fun α : Fin 3 =>
        if u.2 then (u.1 - step α, false) else (u.1 + step α, true)
/-- `m` is the squared Néel order parameter of `ω`: the limit of `|B_R|⁻² ω((∑_{u ∈ B_R} τ_u)²)` over the graph balls `B_R` around `A(0,0)`. -/
def IsOrderParameter (ω : State) (a : Comp) (m : ℝ) : Prop :=
  Tendsto (fun R => ω ((∑ u ∈ graphBall R, staggeredAt a u) ^ 2) / ((graphBall R).card : ℂ) ^ 2) atTop (𝓝 (m : ℂ))
/-! ## The GNS Hamiltonian and spectral measures -/
/-- The local observables with the semi-inner product `⟨A, B⟩ = ω(A* B)`. -/ def PreGNS (_ω : State) : Type := LocalAlgebra
namespace PreGNS
variable (ω : State)
instance : AddCommGroup (PreGNS ω) := inferInstanceAs (AddCommGroup LocalAlgebra)
instance : Module ℂ (PreGNS ω) := inferInstanceAs (Module ℂ LocalAlgebra)
/-- A local observable as an element of the pre-Hilbert space. -/ def of : LocalAlgebra ≃ₗ[ℂ] PreGNS ω := LinearEquiv.refl ℂ _
theorem inner_add_left (A B C : LocalAlgebra) : ω (star (A + B) * C) = ω (star A * C) + ω (star B * C) := by sorry
theorem inner_smul_left (A B : LocalAlgebra) (c : ℂ) : ω (star (c • A) * B) = (starRingEnd ℂ) c * ω (star A * B) := by sorry
/-- The semi-inner product `ω(A* B)`. -/ abbrev core : PreInnerProductSpace.Core ℂ (PreGNS ω) where
  inner A B := ω (star ((of ω).symm A) * (of ω).symm B)
  conj_inner_symm A B := ω.conj_star_mul _ _
  re_inner_nonneg A := (RCLike.nonneg_iff.mp (ω.nonneg _)).1
  add_left A B C := inner_add_left ω ((of ω).symm A) ((of ω).symm B) ((of ω).symm C)
  smul_left A B c := inner_smul_left ω ((of ω).symm A) ((of ω).symm B) c
instance : SeminormedAddCommGroup (PreGNS ω) := InnerProductSpace.Core.toSeminormedAddCommGroup (c := core ω)
instance : InnerProductSpace ℂ (PreGNS ω) := InnerProductSpace.ofCore (core ω)
end PreGNS
/-- The GNS Hilbert space of the state `ω`. -/ abbrev GNS (ω : State) : Type := UniformSpace.Completion (PreGNS ω)
/-- The vector `A Ω` of the GNS space, for a local observable `A`. -/ def gnsVector (ω : State) : LocalAlgebra →ₗ[ℂ] GNS ω where
  toFun A := ((PreGNS.of ω A : PreGNS ω) : GNS ω)
  map_add' A B := UniformSpace.Completion.coe_add (PreGNS.of ω A) (PreGNS.of ω B)
  map_smul' c A := UniformSpace.Completion.coe_smul c (PreGNS.of ω A)
/-- The Hamiltonian of the GNS representation: the operator whose graph is the closure of the set of all pairs `(A Ω, [H_Δ, A] Ω)` with local observables `A`. For
periodic-limit ground states Theorem 3.1(2) proves that this closure is the graph of an operator. -/
def gnsHamiltonian (ω : State) (Δ : ℝ) : GNS ω →ₗ.[ℂ] GNS ω := (Submodule.span ℂ (Set.range fun A : LocalAlgebra =>
    (gnsVector ω A, gnsVector ω (commutatorH Δ A)))).topologicalClosure.toLinearPMap
/-- `μ` is the spectral measure of `T` at `ψ`: a finite measure such that for every non-real `z` the equation `(T - z) φ = ψ` has a solution `φ` in the domain of
`T`, and `⟨ψ, φ⟩ = ∫ (E - z)⁻¹ dμ(E)`. -/
def IsSpectralMeasure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) (ψ : H) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ z : ℂ, z.im ≠ 0 → ∃ φ : T.domain, T φ - z • (φ : H) = ψ ∧ ⟪ψ, (φ : H)⟫_ℂ = ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ
/-! ## Momentum space -/
/-- The Brillouin zone `(-π, π]²`. -/ def brillouin : Set (ℝ × ℝ) := Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi
/-- The normalized measure `dk₁ dk₂ / (2π)²` on the Brillouin zone. -/
def bzMeasure : Measure (ℝ × ℝ) := ENNReal.ofReal (1 / (2 * Real.pi) ^ 2) • volume.restrict brillouin
/-- The phase `e^{-i k·R}`. -/ def phase (k : ℝ × ℝ) (R : Cell) : ℂ := Complex.exp (-Complex.I * (k.1 * R.1 + k.2 * R.2 : ℝ))
/-- The structure factor `f(k) = 1 + e^{-i k₁} + e^{-i k₂}`. -/ def blochF (k : ℝ × ℝ) : ℂ := 1 + phase k (1, 0) + phase k (0, 1)
/-- The Bloch adjacency matrix `A(k)`, with rows and columns indexed by the sublattices. -/
def blochA (k : ℝ × ℝ) : Matrix Bool Bool ℂ := fun α β => if α = β then 0 else if β then blochF k else star (blochF k)
/-- The Bloch Laplacian `K(k) = 3 - A(k)`. -/ def blochK (k : ℝ × ℝ) : Matrix Bool Bool ℂ := 3 - blochA k
/-- The band sign: `+1` for the acoustic band (`true`), `-1` for the optical band (`false`). -/ def bandSign (s : Bool) : ℝ := if s then 1 else -1
/-- The normalized band energy `y_s(k) = s |f(k)| / 3`. -/ def bandY (s : Bool) (k : ℝ × ℝ) : ℝ := bandSign s * ‖blochF k‖ / 3
/-- The band eigenvector `v_s(k) = (1, s f(k)* / |f(k)|) / √2`; at the Dirac points `f(k) = 0` the phase is replaced by `1`. -/
def bandVector (s : Bool) (k : ℝ × ℝ) : Bool → ℂ := fun α => ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    if α then (bandSign s : ℂ) * (if blochF k = 0 then 1 else star (blochF k) / ‖blochF k‖) else 1
/-- The band projection `v_s(k)† M v_s(k)` of a matrix `M`. -/
def bandValue (s : Bool) (k : ℝ × ℝ) (M : Matrix Bool Bool ℂ) : ℝ := (star (bandVector s k) ⬝ᵥ M *ᵥ bandVector s k).re
/-- The susceptibility bound `χ̄_s(k) = 1 / (3 g (1 - y_s(k)))`. -/ def chiBar (g : ℝ) (s : Bool) (k : ℝ × ℝ) : ℝ := 1 / (3 * g * (1 - bandY s k))
/-- `(ν, D)` is the joint momentum-energy spectral measure `dμ_τ(k, E) = D(k, E) dν(k, E)` of the staggered spins in the GNS representation of `ω`. It lives on the
Brillouin zone times `[0, ∞)`, its density is positive semidefinite, and `∫ e^{-i k·R} φ(E) dμ_{αβ}(k, E) = ⟨τ_α(0) Ω, φ(H_GNS) τ_β(R) Ω⟩` for all cells `R`,
sublattices `α, β` and all resolvent functions `φ(E) = (E - z)⁻¹`. -/
structure IsJointSpectralMeasure (ω : State) (Δ : ℝ) (a : Comp) (ν : Measure ((ℝ × ℝ) × ℝ)) (D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ) : Prop where
  finite : IsFiniteMeasure ν
  support : ν (brillouin ×ˢ Set.Ici 0)ᶜ = 0
  integrable : ∀ α β, Integrable (fun p => D p α β) ν
  posSemidef : ∀ p, (D p).PosSemidef
  resolvent : ∀ z : ℂ, z.im ≠ 0 → ∀ (R : Cell) (α β : Bool), ∃ φ : (gnsHamiltonian ω Δ).domain,
    gnsHamiltonian ω Δ φ - z • (φ : GNS ω) = gnsVector ω (staggeredAt a (R, β)) ∧ ⟪gnsVector ω (staggeredAt a ((0, 0), α)), (φ : GNS ω)⟫_ℂ =
      ∫ p, phase p.1 R * ((p.2 : ℂ) - z)⁻¹ * D p α β ∂ν
/-- The graph Laplacian `(K h)_u = 3 h_u - ∑_{v ~ u} h_v` on site fields. -/
def laplacian (h : Site → ℝ) (u : Site) : ℝ := 3 * h u - ∑ α : Fin 3, if u.2 then h (u.1 - step α, false) else h (u.1 + step α, true)
/-- The quadratic form `(h, K h) = ∑_{⟨u,v⟩} (h_u - h_v)²` of a field of finite support. -/
def fieldEnergy (h : Site → ℝ) : ℝ := ∑ᶠ b : Cell × Fin 3, (h (b.1, false) - h (b.1 + step b.2, true)) ^ 2
/-- The observable `F = (τ, K h)` of a field of finite support. -/
def fieldObservable (a : Comp) (h : Site → ℝ) : LocalAlgebra := ∑ᶠ u : Site, (laplacian h u : ℂ) • staggeredAt a u
/-- The matrix of odd frequency moments: `M_n(k)_{αβ} = ∑_R e^{i k·R} ω([τ_α(0), ad_H^n τ_β(R)]) / 2`, a finite sum. For odd `n` this is the density of `∫ Eⁿ dμ_τ(k, E)`. -/
def momentMatrix (ω : State) (Δ : ℝ) (a : Comp) (n : ℕ) (k : ℝ × ℝ) : Matrix Bool Bool ℂ := fun α β => ∑ᶠ R : Cell, star (phase k R) *
    (ω (staggeredAt a ((0, 0), α) * (commutatorH Δ)^[n] (staggeredAt a (R, β))
      - (commutatorH Δ)^[n] (staggeredAt a (R, β)) * staggeredAt a ((0, 0), α)) / 2)
/-- A real spatial weight kernel `W_R α β` with absolutely summable entries. This contains all kernels of finite range. -/ structure Weight where
  /-- the matrix `W_R` for the cell difference `R` -/ kernel : Cell → Matrix Bool Bool ℝ
  summable : ∀ α β, Summable fun R => |kernel R α β|
/-- The momentum-space weight `𝒲(k)_{βα} = ∑_R e^{-i k·R} W_R α β`. -/
def Weight.symbol (W : Weight) (k : ℝ × ℝ) : Matrix Bool Bool ℂ := fun β α => ∑' R, phase k R * (W.kernel R α β : ℂ)
/-- The static correlation `L_𝒲 = (1/2) ∑_{R, α, β} W_R α β ω(τ_α(0) τ_β(R))` per site. -/
def Weight.correlation (W : Weight) (ω : State) (a : Comp) : ℝ := 1 / 2 * ∑' R, ∑ α, ∑ β, W.kernel R α β *
    (ω (staggeredAt a ((0, 0), α) * staggeredAt a (R, β))).re
/-- A band-diagonal weight with `w₊(0) = 1`: its symbol is Hermitian and commutes with `A(k)`. -/
structure Weight.IsBandDiagonal (W : Weight) : Prop where
  isHermitian : ∀ k, (W.symbol k).IsHermitian
  commute : ∀ k, W.symbol k * blochA k = blochA k * W.symbol k
  normalized : bandValue true (0, 0) (W.symbol (0, 0)) = 1
/-- The coefficients of the sixth-degree Stieltjes polynomial with double zeros `ξ₁, ξ₂`. -/
def j3Lambda (ξ₁ ξ₂ : ℝ) : ℝ := ξ₁ * ξ₂ * ((ξ₁ + ξ₂) ^ 2 + ξ₁ * ξ₂) / (2 * (ξ₁ + ξ₂) ^ 3)
/-- The polynomial `P_{ξ₁,ξ₂}` of the third-order Stieltjes cap. -/
def j3Poly (ξ₁ ξ₂ x : ℝ) : ℝ := (x - ξ₁) ^ 2 * (x - ξ₂) ^ 2 * (x ^ 2 + 2 * (ξ₁ + ξ₂) * x + (ξ₁ + ξ₂) ^ 2 + ξ₁ * ξ₂) / (2 * (ξ₁ * ξ₂) * (ξ₁ + ξ₂) ^ 3)
/-! ## The static structure factor -/
/-- `S` is the regular (atom-removed) static structure factor of `ω`, with a constant `m`: the static correlations of the staggered spins are the Fourier
coefficients of `S(k) dk` plus an atom at `k = 0` that adds `m` to each of them (this atom has the weight `2 m` on the acoustic vector `(1, 1)/√2`). Theorem 4.1(2)
proves for periodic-limit ground states that `m` is the squared Néel order parameter. -/
structure IsRegularStructureFactor (ω : State) (a : Comp) (m : ℝ) (S : ℝ × ℝ → Matrix Bool Bool ℂ) : Prop where
  posSemidef : ∀ k, (S k).PosSemidef
  integrable : ∀ α β, Integrable (fun k => S k α β) bzMeasure
  correlation : ∀ (R : Cell) (α β : Bool), ω (staggeredAt a ((0, 0), α) * staggeredAt a (R, β)) = m + ∫ k, phase k R * S k α β ∂bzMeasure
/-! ## Strip states and their reference energies -/
/-- The trace norm of a Hermitian matrix: the least value of `Tr P + Tr N` over all decompositions `M = P - N` into positive semidefinite matrices. -/
def traceNorm {n : Type*} [Fintype n] (M : Matrix n n ℂ) : ℝ := sInf {t : ℝ | ∃ P N : Matrix n n ℂ, P.PosSemidef ∧ N.PosSemidef ∧ M = P - N ∧
    t = P.trace.re + N.trace.re}
/-- The next site in the cell of `2 W` sites (two columns), cyclically. -/
def nextSite {W : ℕ} (i : Fin (2 * W)) : Fin (2 * W) := ⟨(i + 1) % (2 * W), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
/-- The data of a strip state: for the `2 W` sites of a two-column cell the dimensions of the virtual bonds, the real tensors `V i` (from the bond before the site
to the spin and the bond after the site), bounds `b i` of their Gram defects, unit reset vectors, and diagonal reference states `σ i` on the bonds; and one real
orthogonal gate on eight spins. -/
structure StripData (W : ℕ) where
  /-- the dimension of the virtual bond before site `i` -/ dim : Fin (2 * W) → ℕ
  /-- the tensor of site `i` -/ tensor : ∀ i, Matrix (Bool × Fin (dim (nextSite i))) (Fin (dim i)) ℝ
  /-- the bound of the Gram defect -/ defect : Fin (2 * W) → ℝ
  /-- the reset vector on the bond after site `i` -/ reset : ∀ i, Fin (dim (nextSite i)) → ℝ
  /-- the diagonal of the reference state on the bond before site `i` -/ reference : ∀ i, Fin (dim i) → ℝ
  /-- the gate on the eight sites `gateSite 0, .., gateSite 7` -/ gate : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ
  defect_nonneg : ∀ i, 0 ≤ defect i
  /-- `‖Vᵢᵀ Vᵢ - 1‖ ≤ bᵢ` -/ gram_le : ∀ i (x : Fin (dim i) → ℝ),
    |x ⬝ᵥ ((tensor i)ᵀ * tensor i - 1) *ᵥ x| ≤ defect i * (x ⬝ᵥ x)
  reset_unit : ∀ i, reset i ⬝ᵥ reset i = 1
  reference_nonneg : ∀ i x, 0 ≤ reference i x
  reference_sum : ∀ i, ∑ x, reference i x = 1
  gate_orthogonal : gateᵀ * gate = 1
namespace StripData
variable {W : ℕ} (S : StripData W)
/-- The reference density matrix `σ i`. -/
def referenceState (i : Fin (2 * W)) : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ := Matrix.diagonal fun x => (S.reference i x : ℂ)
/-- The preparation channel `𝓕ᵢ(ρ) = aᵢ Vᵢ ρ Vᵢᵀ + Tr(Dᵢ ρ) |0, rᵢ⟩⟨0, rᵢ|` with `aᵢ = 1 / (1 + bᵢ)` and `Dᵢ = 1 - aᵢ Vᵢᵀ Vᵢ`. -/
def prepare (i : Fin (2 * W)) (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) :
    Matrix (Bool × Fin (S.dim (nextSite i))) (Bool × Fin (S.dim (nextSite i))) ℂ :=
  let V : Matrix (Bool × Fin (S.dim (nextSite i))) (Fin (S.dim i)) ℂ := (S.tensor i).map Complex.ofReal
  let a : ℂ := ((1 / (1 + S.defect i) : ℝ) : ℂ)
  a • (V * ρ * Vᵀ) + ((1 - a • (Vᵀ * V)) * ρ).trace • fun p q => if p.1 = false ∧ q.1 = false then ((S.reset i p.2 * S.reset i q.2 : ℝ) : ℂ) else 0
/-- The transfer map `𝓔ᵢ(ρ) = Tr_spin 𝓕ᵢ(ρ)`. -/
def transfer (i : Fin (2 * W)) (ρ : Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ) : Matrix (Fin (S.dim (nextSite i))) (Fin (S.dim (nextSite i))) ℂ :=
  fun x y => ∑ s, S.prepare i ρ (s, x) (s, y)
/-- The total transfer defect of a two-column cell, `∑ i, ‖𝓔ᵢ(σᵢ) - σᵢ₊₁‖₁`. -/
def transferDefect : ℝ := ∑ i, traceNorm (S.transfer i (S.referenceState i) - S.referenceState (nextSite i))
/-- The expectation value of an operator `A` on `n` consecutive spins of a strip: start with the state `ρ` on the bond before site `i`, prepare the `n` spins one
after the other, and trace out the last bond. -/
def expect : (n : ℕ) → (i : Fin (2 * W)) → Matrix (Fin (S.dim i)) (Fin (S.dim i)) ℂ → Op (Fin n) → ℂ
  | 0, _, ρ, A => ρ.trace * A Fin.elim0 Fin.elim0
  | n + 1, i, ρ, A => ∑ s : Bool, ∑ t : Bool, expect n (nextSite i) (fun x y => S.prepare i ρ (s, x) (t, y))
        fun u v => A (Fin.cons t u) (Fin.cons s v)
end StripData
/-- Sites of the brick wall. -/ abbrev BrickSite := ℤ × ℤ
/-- Bonds of the brick wall: `(x, Y, false)` joins `(x, Y)` and `(x + 1, Y)`; `(x, Y, true)` with even `x + Y` joins `(x, Y)` and `(x, Y + 1)`. -/
abbrev BrickBond := ℤ × ℤ × Bool
/-- The second end of a bond; the first end is `(b.1, b.2.1)`. -/
def brickEnd (b : BrickBond) : BrickSite := if b.2.2 then (b.1, b.2.1 + 1) else (b.1 + 1, b.2.1)
/-- The eight sites of the seam gate between the strip `-1` and the strip `0`. -/
def gateSite : Fin 8 → BrickSite := ![(1, -1), (1, 0), (3, -1), (3, 0), (2, -2), (2, -1), (2, 0), (2, 1)]
/-- The sixteen bonds with at least one end in the gate. -/
def incidentBonds : Finset BrickBond := ((Finset.Icc (-1 : ℤ) 5 ×ˢ (Finset.Icc (-3 : ℤ) 3 ×ˢ (Finset.univ : Finset Bool))).filter
    fun b => (b.2.2 = true → (b.1 + b.2.1) % 2 = 0) ∧ ((∃ j, gateSite j = (b.1, b.2.1)) ∨ ∃ j, gateSite j = brickEnd b))
/-- The bonds inside the strip `0`, in four columns, that meet no gate: neither the gates at the lower seam nor those at the upper seam. -/
def bareBonds (W : ℕ) : Finset BrickBond := ((Finset.Ico (0 : ℤ) 4 ×ˢ (Finset.Ico (0 : ℤ) W ×ˢ (Finset.univ : Finset Bool))).filter
    fun b => (b.2.2 = true → (b.1 + b.2.1) % 2 = 0 ∧ b.2.1 + 1 < W) ∧
      ∀ c ∈ incidentBonds, ¬ (c.1 % 4 = b.1 % 4 ∧ c.2.1 % W = b.2.1 % W ∧ c.2.2 = b.2.2))
/-- The position `W x + y` of a site in its strip, where `y = Y mod W`. -/ def stripPosition (W : ℕ) (u : BrickSite) : ℤ := W * u.1 + u.2 % W
/-- In the frame of the tensors the product `Sᵃ_u Sᵃ_v` of a bond carries the sign `-1` for the axes `X, Z` and `+1` for `Y`: this is the rotation of every second
site by `π` about the `y`-axis. -/
def frameSign (a : Axis) : ℂ := if a = .Y then 1 else -1
/-- The positions of the sites of `X` in one of the two strips (`upper = true` is the strip `0`, `upper = false` the strip `-1`). -/
def positions (W : ℕ) (X : Finset BrickSite) (upper : Bool) : Set ℤ := {p | ∃ u ∈ X, decide (0 ≤ u.2) = upper ∧ p = stripPosition W u}
/-- The number of consecutive positions that the sites of `X` in one strip span. If `X` has no site in this strip, one idle position is counted; it contributes the
factor `1`. -/
def spanLength (W : ℕ) (X : Finset BrickSite) (upper : Bool) : ℕ := (sSup (positions W X upper) - sInf (positions W X upper) + 1).toNat
namespace StripData
variable {W : ℕ} (S : StripData W)
theorem emod_toNat_lt (hW : 0 < W) (p : ℤ) : (p % (2 * W)).toNat < 2 * W := by sorry
/-- The site number of a position in the two-column cell. -/
def cellSite (hW : 0 < W) (p : ℤ) : Fin (2 * W) := ⟨(p % (2 * W)).toNat, emod_toNat_lt hW p⟩
/-- The local reference expectation of an operator on a finite set `X` of sites in the two strips `-1` and `0`: in each of the two strips the state starts with the
reference state `σ` on the bond before the first site of `X` in this strip (before one idle position if there is none), and the two strips are independent. -/
def referenceExpect (hW : 0 < W) (X : Finset BrickSite) (A : Op X) : ℂ :=
  let lo := sInf (positions W X false)
  let up := sInf (positions W X true)
  let place : X → Fin (spanLength W X false) ⊕ Fin (spanLength W X true) → Prop := fun u q =>
    match q with
    | .inl k => u.1.2 < 0 ∧ stripPosition W u.1 = lo + k | .inr k => 0 ≤ u.1.2 ∧ stripPosition W u.1 = up + k
  open Classical in
  let B : Op (Fin (spanLength W X false) ⊕ Fin (spanLength W X true)) := fun s t =>
    if h : ∀ u : X, ∃ q, place u q then embed (fun u => (h u).choose) A s t else 0
  S.expect _ (cellSite hW lo) (S.referenceState _) fun u v => S.expect _ (cellSite hW up) (S.referenceState _) fun u' v' =>
      B (Sum.elim u u') (Sum.elim v v')
/-- The reference value of `Sᵃ_u Sᵃ_v` (with the sign of the frame) on a bond that meets no gate. -/
def bareValue (hW : 0 < W) (a : Axis) (b : BrickBond) : ℂ := S.referenceExpect hW {(b.1, b.2.1), brickEnd b}
    (frameSign a • (spin a ⟨(b.1, b.2.1), Finset.mem_insert_self _ _⟩ * spin a ⟨brickEnd b, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
/-- The sites of the gate and the two ends of a bond. -/
def gateCone (b : BrickBond) : Finset BrickSite := Finset.univ.image gateSite ∪ {(b.1, b.2.1), brickEnd b}
/-- The reference value of `Qᵀ Sᵃ_u Sᵃ_v Q` (with the sign of the frame) on a bond that meets the gate. -/
def gateValue (hW : 0 < W) (a : Axis) (b : BrickBond) : ℂ :=
  let Q : Op (gateCone b) := embed (fun j : Fin 8 => (⟨gateSite j,
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩ : gateCone b)) (S.gate.map Complex.ofReal)
  S.referenceExpect hW (gateCone b) (frameSign a • (Qᴴ * (spin a ⟨(b.1, b.2.1), Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩ *
      spin a ⟨brickEnd b, Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩) * Q))
/-- The exact local reference energy `e_a^{ref,exact}` per site for the axis `a`: the sum over the `6 W` bonds of a cell of four columns, divided by its `4 W` sites. -/
def referenceEnergy (hW : 0 < W) (a : Axis) : ℝ := ((∑ b ∈ bareBonds W, S.bareValue hW a b) + (∑ b ∈ incidentBonds, S.gateValue hW a b)).re / (4 * W)
end StripData
/-! ## The ground-state energy per site -/
/-- `ε₀` is the ground-state energy per site of `H_Δ` in the thermodynamic limit. -/
def IsGroundEnergyDensity (Δ ε₀ : ℝ) : Prop := IsEnergyDensity Δ .X (fun _ => 0) ε₀
/-! ## Finite-depth circuits -/
/-- The colours `0, 1, 2` pair nearest neighbours in the three bond directions, `3, …, 8` pair next-nearest neighbours of one sublattice, `9, 10, 11` pair opposite
corners of hexagons. For a site `u` the value says whether it is the first site of its pair. -/
def isFirst (c : Fin 12) (u : Site) : Bool := if 3 ≤ (c : ℕ) ∧ (c : ℕ) < 9 then
    ((if ((c : ℕ) - 3) % 3 = 1 then u.1.2 else u.1.1) + ((c : ℕ) - 3) / 3) % 2 = 0 else !u.2
/-- The vector from the first cell of a pair to the second. -/
def colorStep : Fin 12 → Cell := ![(0, 0), (-1, 0), (0, -1), (1, 0), (0, 1), (-1, 1), (1, 0), (0, 1), (-1, 1), (-1, -1), (1, -1), (-1, 1)]
/-- The partner of a site in the pairing with colour `c`. -/
def partner (c : Fin 12) (u : Site) : Site := (if isFirst c u then u.1 + colorStep c else u.1 - colorStep c,
    if 3 ≤ (c : ℕ) ∧ (c : ℕ) < 9 then u.2 else !u.2)
/-- The entries of the two-site gate with parameter `q`. -/
def gateEntry (q : ℚ) (s s' t t' : Bool) : ℂ := if s = s' then if t = t' then if s = t then (((1 - q ^ 2) / (1 + q ^ 2) : ℚ) : ℂ)
      else if s then ((2 * q / (1 + q ^ 2) : ℚ) : ℂ) else ((-(2 * q / (1 + q ^ 2)) : ℚ) : ℂ) else 0 else if s = t ∧ s' = t' then 1 else 0
/-- A set of sites together with all partners. -/ def closeUp (c : Fin 12) (X : Finset Site) : Finset Site := X ∪ X.image (partner c)
theorem subset_closeUp (c : Fin 12) (X : Finset Site) : X ≤ closeUp c X := by sorry
theorem partner_mem_closeUp (c : Fin 12) (X : Finset Site) (u : closeUp c X) : partner c u ∈ closeUp c X := by sorry
/-- One layer of gates on all pairs of `closeUp c X`. -/
def layerUnitary (c : Fin 12) (q : ℚ) (X : Finset Site) : Op (closeUp c X) := fun s t => ∏ u : closeUp c X, if isFirst c u then
    gateEntry q (s u) (s ⟨partner c u, partner_mem_closeUp c X u⟩) (t u) (t ⟨partner c u, partner_mem_closeUp c X u⟩) else 1
/-- The expectation value of an operator on the finite set `X` in the circuit state. The list has the last layer first: only the gates that touch the current set
matter, all others cancel. -/
def circuitExpect : List (Fin 12 × ℚ) → (X : Finset Site) → Op X → ℂ
  | [], _, A => A (fun _ => false) fun _ => false
  | (c, q) :: rest, X, A => circuitExpect rest (closeUp c X) ((layerUnitary c q X)ᴴ * inclusion (subset_closeUp c X) A * layerUnitary c q X)
/-- The expectation value of `Sᵃ_u Sᵃ_v` on the bond `(c, α)` in the circuit state. -/
def circuitBond (layers : List (Fin 12 × ℚ)) (a : Axis) (c : Cell) (α : Fin 3) : ℂ := circuitExpect layers.reverse {(c, false), (c + step α, true)}
    (spin a ⟨(c, false), Finset.mem_insert_self _ _⟩ * spin a ⟨(c + step α, true), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
/-- The contribution per site of the products `Sᵃ_u Sᵃ_v` over all bonds: the mean over the `2 × 2` cells of the period of all pairings, that is over 12 bonds and 8 sites. -/
def circuitComponent (layers : List (Fin 12 × ℚ)) (a : Axis) : ℝ := (∑ c ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset Cell), ∑ α : Fin 3,
    circuitBond layers a c α).re / 8
/-- **Named computer check (circuit energies).** After a fixed rotation of the spins on one sublattice (and, for `X`, of all spins) the energy per site of the circuit state
is the affine function `c₀ + c₁ Δ`. With the components `x, y, z` of `circuitComponent` this is `-x - z + Δ y` for the ordering component `X` and `-x + y - Δ z` for `Z`. -/
def CircuitCheck (a : Comp) (layers : List (Fin 12 × ℚ)) (c₀ c₁ : ℚ) : Prop :=
  match a with
  | .X => -circuitComponent layers .X - circuitComponent layers .Z = c₀ ∧ circuitComponent layers .Y = c₁
  | .Z => -circuitComponent layers .X + circuitComponent layers .Y = c₀ ∧ -circuitComponent layers .Z = c₁
/-! ## Weights and integrals of the linearized caps -/
/-- The parameters of a cap: the polynomial `w(y) = ∑ w_j y^j`, the coefficient `t` of the fourth-shell harmonic, and the tangent weight `p(y) = amp (1 + ratio y)`. -/
structure CapData where
  /-- the coefficients of the polynomial weight -/ weights : Fin 5 → ℚ
  /-- the coefficient of `H_L - H_S` -/ angle : ℚ
  /-- the amplitude of the tangent weight -/ amp : ℚ
  /-- the slope of the tangent weight -/ ratio : ℚ
/-- The difference `H_L(k) - H_S(k)` of the two fourth-neighbour harmonics. -/
def harmonic (k : ℝ × ℝ) : ℝ := (Real.cos (2 * k.1) + Real.cos (2 * k.2) + Real.cos (2 * (k.1 - k.2))) / 3
    - (Real.cos (k.1 + k.2) + Real.cos (2 * k.1 - k.2) + Real.cos (k.1 - 2 * k.2)) / 3
namespace CapData
variable (P : CapData)
/-- The band weight `𝒲_s(k) = w(y_s(k)) + t (H_L(k) - H_S(k))`. -/
def bandWeight (s : Bool) (k : ℝ × ℝ) : ℝ := (∑ j : Fin 5, (P.weights j : ℝ) * bandY s k ^ (j : ℕ)) + P.angle * harmonic k
/-- The tangent weight `p(y) = amp (1 + ratio y)`. -/ def tangent (y : ℝ) : ℝ := P.amp * (1 + P.ratio * y)
/-- The mean over both bands and the Brillouin zone of `{𝒲_s}₊ F(y_s)`. -/
def bandIntegral (F : ℝ → ℝ) : ℝ := 1 / 2 * ∑ s, ∫ k, max 0 (P.bandWeight s k) * F (bandY s k) ∂bzMeasure
/-- **Named computer check (integrals, easy plane).** The three coefficients of the linearized cap `I₀ + I₁ (u + Δ v) + I₂ (v + Δ u)` lie in the stated intervals. -/
def PlaneCheck (lo hi : Fin 3 → ℚ) : Prop :=
  let I : Fin 3 → ℝ := ![ P.bandIntegral fun y => Real.sqrt (P.tangent y) / (4 * Real.sqrt (1 - y)),
    P.bandIntegral fun y => 1 / (4 * Real.sqrt (P.tangent y) * Real.sqrt (1 - y)),
    P.bandIntegral fun y => y / (4 * Real.sqrt (P.tangent y) * Real.sqrt (1 - y))]
  ∀ i, (lo i : ℝ) ≤ I i ∧ I i ≤ hi i
/-- **Named computer check (integrals, easy axis).** The two coefficients of the linearized cap `√(2/Δ) (J₀ + J₁ u)` lie in the stated intervals. This is the
first-order cap with the tangent parameter `γ = √(2/Δ) / (6 √p(y) √(1 - y²))`, which depends on the momentum through `y`. -/
def AxisCheck (lo hi : Fin 2 → ℚ) : Prop :=
  let J : Fin 2 → ℝ := ![ P.bandIntegral fun y => Real.sqrt (P.tangent y) * Real.sqrt (1 + y) / (4 * Real.sqrt (1 - y)),
    P.bandIntegral fun y => Real.sqrt (1 + y) / (4 * Real.sqrt (P.tangent y) * Real.sqrt (1 - y))]
  ∀ i, (lo i : ℝ) ≤ J i ∧ J i ≤ hi i
end CapData
/-- The integral `I_BZ = ∫ (1 - y₊(k)²)^{-1/2} dk` of the constant-weight cap. -/
def constantCapIntegral : ℝ := ∫ k, (Real.sqrt (1 - bandY true k ^ 2))⁻¹ ∂bzMeasure
/-! ## The cluster of twelve spins and its integer matrices -/
/-- The position of a site as a pair `(x, y)` that stands for the point `(x, √3 y)` of the plane (bonds have length `2`): `A(i,j)` is at `(3 (i+j), j-i)` and
`B(i,j)` at `(3 (i+j) + 2, j-i)`. -/
def sitePoint (u : Site) : ℤ × ℤ := (3 * (u.1.1 + u.1.2) + if u.2 then 2 else 0, u.1.2 - u.1.1)
/-- The squared distance of two sites. Bonded sites have squared distance `4`. -/
def sqDist (u v : Site) : ℤ := ((sitePoint v).1 - (sitePoint u).1) ^ 2 + 3 * ((sitePoint v).2 - (sitePoint u).2) ^ 2
/-- The twelve sites of the cluster, ordered by their positions. The hexagon consists of the sites `2, 4, 5, 6, 7, 9`. -/
def clusterSite : Fin 12 → Site := ![((-1, 0), false), ((0, -1), true), ((-1, 0), true), ((-2, 1), true), ((0, 0), false),
    ((-1, 1), false), ((0, 0), true), ((-1, 1), true), ((1, 0), false), ((0, 1), false), ((-1, 2), false), ((0, 1), true)]
/-- The permutations of the twelve sites by the twelve lattice symmetries that keep the hexagon. -/
def clusterPerm : Fin 12 → Fin 12 → Fin 12 := ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], ![0, 3, 2, 1, 5, 4, 7, 6, 10, 9, 8, 11],
    ![1, 0, 4, 8, 2, 6, 5, 9, 3, 7, 11, 10], ![1, 8, 4, 0, 6, 2, 9, 5, 11, 7, 3, 10], ![3, 0, 5, 10, 2, 7, 4, 9, 1, 6, 11, 8],
    ![3, 10, 5, 0, 7, 2, 9, 4, 11, 6, 1, 8], ![8, 1, 6, 11, 4, 9, 2, 7, 0, 5, 10, 3], ![8, 11, 6, 1, 9, 4, 7, 2, 10, 5, 0, 3],
    ![10, 3, 7, 11, 5, 9, 2, 6, 0, 4, 8, 1], ![10, 11, 7, 3, 9, 5, 6, 2, 8, 4, 0, 1], ![11, 8, 9, 10, 6, 7, 4, 5, 1, 2, 3, 0],
    ![11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]]
/-- The pairs `i < j` of cluster sites with squared distance `d`. -/
def shellPairs (d : ℤ) : List (Fin 12 × Fin 12) := (List.finRange 12 ×ˢ List.finRange 12).filter fun p =>
    p.1 < p.2 ∧ sqDist (clusterSite p.1) (clusterSite p.2) = d
/-- The twelve bonds of the cluster. -/ def clusterBonds : List (Fin 12 × Fin 12) := shellPairs 4
/-- The squared distances that occur in the cluster. Two pairs of sites with the same one of these squared distances are related by a symmetry of the lattice, up to
the order of the two sites. -/
def clusterShells : List ℤ := [4, 12, 16, 28, 36, 48, 64]
/-- A signed partial permutation of configurations. -/ inductive LocalTerm (V : Type*)
  /-- the product of the signs `σᶻ` over a list of sites -/ | signs (S : List V)
  /-- the exchange of two opposite spins at `a` and `b`, times the signs over a list of sites -/ | swap (a b : V) (S : List V)
  /-- the exchange `|11 00⟩ ↔ |00 11⟩` on the sites `a b` and `c d` -/ | pair (a b c d : V)
  deriving DecidableEq
/-- The product of the signs `σᶻ` over a list of sites (`-1` for each occupied site). -/
def spinSign {V : Type*} (S : List V) (s : V → Bool) : ℤ := (S.map fun v => if s v then -1 else 1).prod
/-- The configuration `s` with the spins of a list of sites flipped. -/
def flipAt {V : Type*} [DecidableEq V] (S : List V) (s : V → Bool) : V → Bool := fun v => if v ∈ S then !s v else s v
namespace LocalTerm
variable {V W : Type*}
/-- The same term on the images of the sites. -/ def map (f : V → W) : LocalTerm V → LocalTerm W
  | signs S => signs (S.map f) | swap a b S => swap (f a) (f b) (S.map f) | pair a b c d => pair (f a) (f b) (f c) (f d)
/-- The matrix of a term in the basis of configurations. -/ def matrix [Fintype V] [DecidableEq V] : LocalTerm V → Matrix (V → Bool) (V → Bool) ℤ
  | signs S => fun s t => if t = s then spinSign S s else 0 | swap a b S => fun s t => if s a ≠ s b ∧ t = flipAt [a, b] s then spinSign S s else 0
  | pair a b c d => fun s t => if s a = s b ∧ s c = s d ∧ s a ≠ s c ∧ t = flipAt [a, b, c, d] s then 1 else 0
/-- The same term with all lists of sites in increasing order. -/ def normalForm [LinearOrder V] : LocalTerm V → LocalTerm V
  | signs S => signs (S.insertionSort (· ≤ ·)) | swap a b S => swap (min a b) (max a b) (S.insertionSort (· ≤ ·))
  | pair a b c d => if min a b ≤ min c d then pair (min a b) (max a b) (min c d) (max c d) else pair (min c d) (max c d) (min a b) (max a b)
end LocalTerm
/-- The configurations of the cluster. -/ abbrev ClusterConf := Fin 12 → Bool
/-- The term of a pair of sites in a channel, four times `(X_i X_j + Y_i Y_j)/2` or `Z_i Z_j`. -/
def pairTerm : Comp → Fin 12 × Fin 12 → LocalTerm (Fin 12)
  | .X, p => .swap p.1 p.2 [] | .Z, p => .signs [p.1, p.2]
/-- `1` for two sites of the same sublattice, `-1` for sites of different sublattices. -/
def pairSign (p : Fin 12 × Fin 12) : ℚ := if (clusterSite p.1).2 = (clusterSite p.2).2 then 1 else -1
/-- For three pairs of sites the mean over the cluster symmetries minus the mean over all cluster pairs with the same distance has expectation zero. -/
def pairNull : Fin 3 → Fin 12 × Fin 12 := ![(0, 1), (0, 4), (0, 2)]
/-- The squared distances of the pairs `pairNull`. -/ def pairNullShell : Fin 3 → ℤ := ![16, 12, 4]
/-- Pairs `(t, t')` of four-spin terms. A symmetry of the lattice maps the sites of `t` to those of `t'`, so the mean of `t` over the cluster symmetries minus that
of `t'` has expectation zero. -/
def fourNullList : List (LocalTerm (Fin 12) × LocalTerm (Fin 12)) := [(.signs [0, 1, 2, 5], .signs [2, 9, 4, 1]),
    (.signs [0, 1, 2, 6], .signs [2, 9, 4, 8]), (.signs [0, 1, 2, 4], .signs [2, 9, 4, 6]), (.swap 0 5 [1, 2], .swap 5 10 [6, 7]),
    (.swap 1 6 [0, 2], .swap 6 11 [5, 7]), (.swap 0 2 [4, 7], .swap 2 4 [1, 8]), (.swap 0 2 [4, 6], .swap 2 4 [6, 8]),
    (.swap 0 2 [1, 6], .swap 2 4 [9, 8]), (.swap 0 4 [5, 6], .swap 4 9 [8, 11]), (.swap 0 4 [2, 6], .swap 4 9 [6, 11]),
    (.swap 1 2 [0, 5], .swap 2 7 [9, 10]), (.swap 0 1 [5, 6], .swap 5 6 [10, 11]), (.swap 0 1 [2, 6], .swap 2 9 [4, 8]),
    (.swap 0 1 [2, 5], .swap 2 9 [4, 1]), (.swap 1 5 [0, 2], .swap 5 1 [6, 4]), (.swap 0 6 [1, 2], .swap 6 0 [5, 4]),
    (.swap 0 2 [1, 5], .swap 2 4 [9, 1]), (.swap 0 2 [1, 4], .swap 2 4 [9, 6]), (.swap 1 2 [0, 6], .swap 2 7 [9, 3]),
    (.swap 0 4 [1, 2], .swap 4 9 [7, 6]), (.swap 0 1 [2, 4], .swap 2 9 [4, 6]), (.swap 2 4 [0, 1], .swap 2 5 [4, 7]),
    (.swap 0 2 [4, 5], .swap 2 4 [6, 1]), (.swap 0 4 [2, 5], .swap 4 9 [6, 8]), (.pair 0 5 1 2, .pair 5 10 6 7), (.pair 0 2 1 6, .pair 2 4 9 8),
    (.pair 0 1 2 5, .pair 2 9 4 1), (.pair 0 1 2 6, .pair 2 9 4 8), (.pair 0 2 1 5, .pair 2 4 9 1), (.pair 0 6 1 2, .pair 6 0 5 4),
    (.pair 0 2 1 4, .pair 2 4 9 6), (.pair 0 4 1 2, .pair 4 9 7 6), (.pair 0 1 2 4, .pair 2 9 4 6), (.pair 0 2 4 5, .pair 2 4 6 1)]
/-- The entry with number `n` of the list. -/ def fourNull (n : Fin 34) : LocalTerm (Fin 12) × LocalTerm (Fin 12) := fourNullList.get ⟨n, n.2⟩
/-- The six sites of the hexagon. -/ def ring : Fin 6 → Fin 12 := ![2, 4, 5, 6, 7, 9]
/-- Pairs `(l, r)` of configurations of the hexagon with equal numbers of occupied sites. The binary digit `j` belongs to the site `ring j`. -/
def generatorList : List (ℕ × ℕ) := [(3, 6), (3, 12), (3, 17), (3, 18), (3, 24), (6, 3), (6, 10), (6, 12), (6, 33), (6, 40), (7, 13),
    (7, 14), (7, 25), (7, 26), (7, 38), (7, 44), (12, 3), (12, 5), (12, 6), (12, 17), (13, 7),
    (13, 11), (13, 25), (13, 38), (13, 42), (13, 56), (25, 7), (25, 11), (25, 13), (25, 14)]
/-- The entry with number `n` of the list. -/ def generator (n : Fin 30) : ℕ × ℕ := generatorList.get ⟨n, n.2⟩
/-- On the hexagon, `(s, t)` is the image of the pair `(l, r)` under a cluster symmetry, possibly followed by the flip of all spins. -/
def InOrbit (p : ℕ × ℕ) (s t : ClusterConf) : Prop := ∃ g : Fin 12, ∃ f : Bool, ∀ j : Fin 6, s (clusterPerm g (ring j)) = xor (p.1.testBit j) f ∧
      t (clusterPerm g (ring j)) = xor (p.2.testBit j) f
instance (p : ℕ × ℕ) (s t : ClusterConf) : Decidable (InOrbit p s t) := inferInstanceAs (Decidable (∃ _ : Fin 12, ∃ _ : Bool, ∀ _ : Fin 6, _))
/-- The real skew matrix `G`: the sum of `|s⟩⟨t| - |t⟩⟨s|` over the orbit of a pair of configurations of the hexagon, times the identity on the six outer sites. -/
def generatorMatrix (n : Fin 30) : Matrix ClusterConf ClusterConf ℤ := fun s t => if ∀ i, (∀ j, i ≠ ring j) → s i = t i then
    (if InOrbit (generator n) s t then 1 else 0) - (if InOrbit (generator n) t s then 1 else 0) else 0
/-- Four times the `XY` part `∑ (X_i X_j + Y_i Y_j)` of the Hamiltonian of the twelve bonds. -/
def hopMatrix : Matrix ClusterConf ClusterConf ℤ := (clusterBonds.map fun p => 2 • (LocalTerm.swap p.1 p.2 []).matrix).sum
/-- Four times the `ZZ` part `∑ Z_i Z_j` of the Hamiltonian of the twelve bonds. -/
def parityMatrix : Matrix ClusterConf ClusterConf ℤ := (clusterBonds.map fun p => (LocalTerm.signs [p.1, p.2]).matrix).sum
/-- The commutator of four times the `XY` part (`part = false`) or the `ZZ` part (`part = true`) of the Hamiltonian with the skew matrix `G`. All bonds that meet
the hexagon are in the cluster, so `[4 H_Δ, G]` is the commutator for `false` plus `Δ` times the commutator for `true`. -/
def stationaryMatrix (n : Fin 30) (part : Bool) : Matrix ClusterConf ClusterConf ℤ := (if part then parityMatrix else hopMatrix) * generatorMatrix n
    - generatorMatrix n * (if part then parityMatrix else hopMatrix)
/-- The three neighbours of a site. -/
def neighbours (u : Site) : List Site := (List.finRange 3).map fun α => if u.2 then (u.1 - step α, false) else (u.1 + step α, true)
/-- The ends of the `3^j` walks of length `j` that start at `A(0,0)`. -/ def walkEnds : ℕ → List Site
  | 0 => [((0, 0), false)] | j + 1 => (walkEnds j).flatMap neighbours
/-- The number of walks of length `j` from `A(0,0)` to a site at squared distance `d`. -/
def walkCount (j : ℕ) (d : ℤ) : ℕ := (walkEnds j).countP fun v => sqDist ((0, 0), false) v = d
/-- The data of the certificate of one segment `lo ≤ Δ ≤ hi`. -/ structure SegmentRecord where
  /-- the ordering component -/ comp : Comp
  /-- the coefficients of the polynomial weight `w(y) = ∑ w_j y^j`, in units of `10⁻⁷` -/ weights : Fin 5 → ℤ
  /-- the coefficient of the difference of the two fourth-neighbour harmonics, in units of `10⁻⁷` -/ angle : ℤ
  /-- the amplitude of the tangent weight, in units of `10⁻⁷` -/ amp : ℤ
  /-- the slope of the tangent weight, in units of `10⁻⁷` -/ ratio : ℤ
  /-- the multiplier `μ` of the energy, in units of `10⁻⁷` -/ mu : ℤ
  /-- the multipliers of the observables with expectation zero, in units of `10⁻⁷`: six for pairs, 34 for four spins, and 30 for the commutators when `stationary` holds -/
  nulls : List ℤ
  /-- whether the commutators with the Hamiltonian are used -/ stationary : Bool
  /-- the constant `c₀` of the upper bound `c₀ + c₁ Δ` of the ground-state energy per site -/ energyConst : ℚ
  /-- the slope `c₁` of the upper bound `c₀ + c₁ Δ` of the ground-state energy per site -/ energySlope : ℚ
  /-- the left end of the segment -/ lo : ℚ
  /-- the right end of the segment -/ hi : ℚ
  /-- the lower bound `b` for the squared order parameter -/ target : ℚ
  /-- lower and upper bounds of the three integrals of the cap, in units of `10⁻¹²` -/ integrals : Fin 3 → ℤ × ℤ
  /-- the circuit of the energy bound (first layer first), empty when the bound comes from a strip -/ layers : List (Fin 12 × ℚ)
/-- An affine function `a + b Δ + c σ` of the coupling `Δ` and of the scale `σ ≈ √(2/Δ)` of the cap, as the triple `(a, b, c)`. -/
abbrev Coef := ℚ × ℚ × ℚ
/-- The value of the affine function. -/ def Coef.eval {K : Type*} [Field K] (c : Coef) (Δ σ : K) : K := (c.1 : K) + (c.2.1 : K) * Δ + (c.2.2 : K) * σ
/-- The mean over all cluster pairs with squared distance `d` of the staggered correlation in one channel, times a coefficient. -/
def shellMean (a : Comp) (d : ℤ) (c : Coef) : List (LocalTerm (Fin 12) × Coef) :=
  let pairs := shellPairs d
  pairs.map fun p => (pairTerm a p, (pairSign p / (4 * pairs.length)) • c)
/-- The mean of a term over the twelve cluster symmetries, times `1/4` and a coefficient. -/
def orbitMean (t : LocalTerm (Fin 12)) (c : Coef) : List (LocalTerm (Fin 12) × Coef) :=
  (List.finRange 12).map fun g => ((t.map (clusterPerm g)).normalForm, (1 / 48 : ℚ) • c)
namespace SegmentRecord
variable (r : SegmentRecord)
/-- The weight and the tangent of the cap as rational numbers. -/ def capData : CapData where
  weights j := r.weights j / 10 ^ 7
  angle := r.angle / 10 ^ 7
  amp := r.amp / 10 ^ 7
  ratio := r.ratio / 10 ^ 7
/-- The multiplier `μ`. -/ def muQ : ℚ := r.mu / 10 ^ 7
/-- The multiplier of the observable with number `n` with expectation zero. -/ def null (n : ℕ) : ℚ := (r.nulls.getD n 0 : ℤ) / 10 ^ 7
/-- The lower bounds of the integrals of the cap. -/ def integralLo (i : Fin 3) : ℚ := (r.integrals i).1 / 10 ^ 12
/-- The upper bounds of the integrals of the cap. -/ def integralHi (i : Fin 3) : ℚ := (r.integrals i).2 / 10 ^ 12
/-- The middle of an interval of an integral, rounded to a multiple of `10⁻⁷`. -/
def slope (i : Fin 3) : ℚ := round (10 ^ 7 * (r.integralLo i + r.integralHi i) / 2) / 10 ^ 7
/-- The largest distance of the rounded value from the interval of the integral. -/
def slopeError (i : Fin 3) : ℚ := max |r.integralLo i - r.slope i| |r.integralHi i - r.slope i|
/-- The sum of the errors of the two slopes. -/ def margin : ℚ := r.slopeError 1 + r.slopeError 2
/-- The constant of the cap operator `A_a(Δ) = capConst + capX T_X + capZ T_Z`. The errors of the slopes are paid with the bound `1/4` of the correlations. -/
def capConst : Coef :=
  match r.comp with
  | .X => (r.integralHi 0 + r.margin / 4, r.margin / 4, 0) | .Z => (0, 0, r.integralHi 0 + r.margin / 4)
/-- The coefficient of `T_X` in the cap operator. -/ def capX : Coef :=
  match r.comp with
  | .X => (r.slope 1, r.slope 2, 0) | .Z => (0, 0, r.slope 1)
/-- The coefficient of `T_Z` in the cap operator. -/ def capZ : Coef :=
  match r.comp with
  | .X => (r.slope 2, r.slope 1, 0) | .Z => 0
/-- The upper bound `c₀ + c₁ Δ` of the ground-state energy per site. -/ def energy : Coef := (r.energyConst, r.energySlope, 0)
/-- The coefficient of the staggered correlation at squared distance `d` in the static functional of the weight `w`: walks of length `j` count `w_j / 3^j`. -/
def shellWeight (d : ℤ) : ℚ := ∑ j : Fin 5, (r.weights j / 10 ^ 7 : ℚ) * walkCount j d / 3 ^ (j : ℕ)
/-- The multiple of the identity in the matrix. -/
def constant : Coef := (r.shellWeight 0 / 4 - r.target, 0, 0) - r.capConst - (2 / 3 * r.muQ) • r.energy
/-- The static functional without the term of distance zero. -/
def staticTerms : List (LocalTerm (Fin 12) × Coef) := clusterShells.flatMap fun d => shellMean r.comp d (r.shellWeight d, 0, 0)
/-- The difference of the two fourth-neighbour harmonics (squared distances `48` and `36`). -/
def angleTerms : List (LocalTerm (Fin 12) × Coef) := shellMean r.comp 48 (r.angle / 10 ^ 7, 0, 0) ++ shellMean r.comp 36 (-(r.angle / 10 ^ 7), 0, 0)
/-- Minus the cap operator without its constant. -/
def capTerms : List (LocalTerm (Fin 12) × Coef) := shellMean .X 4 (-r.capX) ++ shellMean .Z 4 (-r.capZ)
/-- The energy term `-μ (2 T_X + Δ T_Z)`. -/
def energyTerms : List (LocalTerm (Fin 12) × Coef) := shellMean .X 4 (-2 * r.muQ, 0, 0) ++ shellMean .Z 4 (0, -r.muQ, 0)
/-- The differences of pair correlations with expectation zero. -/
def pairNullTerms : List (LocalTerm (Fin 12) × Coef) := (List.finRange 3).flatMap fun n : Fin 3 =>
    [(Comp.X, 2 * n.val), (Comp.Z, 2 * n.val + 1)].flatMap fun a =>
      orbitMean (pairTerm a.1 (pairNull n)) (pairSign (pairNull n) * r.null a.2, 0, 0) ++ shellMean a.1 (pairNullShell n) (-r.null a.2, 0, 0)
/-- The differences of four-spin correlations with expectation zero. -/
def fourNullTerms : List (LocalTerm (Fin 12) × Coef) := (List.finRange 34).flatMap fun n => orbitMean (fourNull n).1 (r.null (6 + n), 0, 0) ++
      orbitMean (fourNull n).2 (-r.null (6 + n), 0, 0)
/-- All local terms of the matrix with their coefficients. The same term can occur several times. -/
def localTerms : List (LocalTerm (Fin 12) × Coef) :=
  r.staticTerms ++ r.angleTerms ++ r.capTerms ++ r.energyTerms ++ r.pairNullTerms ++ r.fourNullTerms
/-- The coefficient of the commutator with number `n`. -/ def stationaryNull (n : Fin 30) : ℚ := if r.stationary then r.null (40 + n) / 32 else 0
/-- The scale of the cap at an end point: `√(2/Δ)` rounded up to a multiple of `10⁻¹⁰`, and exactly `1` for `Δ = 2`. For the component `X` its value plays no role,
because every coefficient of the scale is zero. -/
def capScale (Δ : ℚ) : ℚ := if Δ = 2 then 1 else (Nat.sqrt (2 * 10 ^ 20 * Δ.den / Δ.num.toNat) + 1 : ℕ) / 10 ^ 10
end SegmentRecord
/-- The number of occupied sites. -/ def occupied {V : Type*} [Fintype V] (s : V → Bool) : ℕ := (Finset.univ.filter fun v => s v).card
/-- The configuration with the number `n`. -/ def confOfNat (n : ℕ) : ClusterConf := fun i => n.testBit i
/-- The configurations with `k` occupied sites, ordered by their numbers. -/
def sectorStates (k : ℕ) : List ClusterConf := ((List.range 4096).map confOfNat).filter fun s => occupied s = k
/-- The number of configurations with `k` occupied sites. -/ abbrev sectorDim (k : ℕ) : ℕ := (sectorStates k).length
/-- The block of a matrix on the configurations with `k` occupied sites. -/
def sectorBlock {R : Type*} (k : ℕ) (M : Matrix ClusterConf ClusterConf R) : Matrix (Fin (sectorDim k)) (Fin (sectorDim k)) R :=
  M.submatrix (sectorStates k).get (sectorStates k).get
/-- The sum of all coefficients of one local term in a list, evaluated at `Δ` and `σ`. -/
def totalCoeff {T K : Type*} [DecidableEq T] [Field K] (L : List (T × Coef)) (Δ σ : K) (t : T) : K :=
  ((L.filter fun c => c.1 = t).map fun c => c.2.eval Δ σ).sum
/-- The rounding of a coefficient: the scalar floor of `2⁵¹ x`. -/ def scaledFloor (x : ℚ) : ℤ := ⌊2 ^ 51 * x⌋
/-- The largest sum of the absolute values in a row of an integer matrix. -/
def maxRowSum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : ℕ := Finset.univ.sup fun i => ∑ j, (M i j).natAbs
namespace SegmentRecord
variable (r : SegmentRecord)
/-- The total coefficient of a local term at an end point `Δ`. -/
def coeff (Δ : ℚ) (t : LocalTerm (Fin 12)) : ℚ := totalCoeff r.localTerms Δ (capScale Δ) t
/-- The local terms with a nonzero total coefficient, each one once. -/
def activeTerms (Δ : ℚ) : List (LocalTerm (Fin 12)) := (r.localTerms.map Prod.fst).dedup.filter fun t => r.coeff Δ t ≠ 0
/-- The coefficient of a commutator at an end point `Δ`. -/
def stationaryCoeff (Δ : ℚ) (c : Fin 30 × Bool) : ℚ := r.stationaryNull c.1 * if c.2 then Δ else 1
/-- The commutators with a nonzero coefficient. -/
def activeCommutators (Δ : ℚ) : List (Fin 30 × Bool) := (List.finRange 30 ×ˢ [false, true]).filter fun c => r.stationaryCoeff Δ c ≠ 0
/-- The diagonal of the integer matrix before the reserves for the commutators: one unit is subtracted for every nonzero term. -/
def integerDiagonal (Δ : ℚ) : ℤ := scaledFloor (r.constant.eval Δ (capScale Δ)) - ((r.activeTerms Δ).length + (r.activeCommutators Δ).length : ℕ)
/-- **The integer matrix of the certificate on the configurations with `k` occupied sites.** All coefficients are rounded down at the scale `2⁵¹`. For every nonzero
term one unit is subtracted from the diagonal, and for every commutator also its largest absolute row sum. -/
def integerBlock (Δ : ℚ) (k : ℕ) : Matrix (Fin (sectorDim k)) (Fin (sectorDim k)) ℤ :=
  r.integerDiagonal Δ • (1 : Matrix (Fin (sectorDim k)) (Fin (sectorDim k)) ℤ)
    + ((r.activeTerms Δ).map fun t => scaledFloor (r.coeff Δ t) • sectorBlock k t.matrix).sum + ((r.activeCommutators Δ).map fun c =>
        scaledFloor (r.stationaryCoeff Δ c) • sectorBlock k (stationaryMatrix c.1 c.2) - (maxRowSum (sectorBlock k (stationaryMatrix c.1 c.2)) : ℤ) •
            (1 : Matrix (Fin (sectorDim k)) (Fin (sectorDim k)) ℤ)).sum
end SegmentRecord
/-- **The integer elimination.** The first diagonal entry `p` is positive, and the rest of the matrix minus the rounded up products `b_i b_j / p` and minus its
dimension on the diagonal passes again. Here `b` is the first row. -/
def LowerSchurPositive : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → Prop
  | 0, _ => True | n + 1, A => 0 < A 0 0 ∧ LowerSchurPositive n fun i j =>
      A i.succ j.succ - ⌈((A 0 i.succ * A 0 j.succ : ℤ) : ℚ) / A 0 0⌉ - if i = j then (n : ℤ) else 0
/-- **Named computer check (pivots).** At both ends of the segment the integer matrices for `0, …, 6` occupied sites pass the elimination. -/
def SegmentRecord.PivotCheck (r : SegmentRecord) : Prop := ∀ Δ ∈ [r.lo, r.hi], ∀ k ≤ 6, LowerSchurPositive (sectorDim k) (r.integerBlock Δ k)
/-- The conditions on the numbers of a record that the certificate needs: the weights add up to one, the tangent and the multiplier of the energy are nonnegative,
the list of multipliers is complete, and the segment lies in the range of its component. -/
def SegmentRecord.Admissible (r : SegmentRecord) : Prop := r.weights 0 + r.weights 1 + r.weights 2 + r.weights 3 + r.weights 4 = 10 ^ 7 ∧ 0 < r.amp ∧
    |r.ratio| < 10 ^ 7 ∧ 0 ≤ r.mu ∧ r.nulls.length = (if r.stationary then 70 else 40) ∧ 0 < r.target ∧ r.lo < r.hi ∧
    (r.comp = .X → 0 ≤ r.lo ∧ r.hi < 1) ∧
    (r.comp = .Z → 1 < r.lo ∧ r.hi ≤ 2 ∧ r.ratio = 0 ∧ 0 ≤ (r.integrals 0).2 ∧ 0 ≤ r.slope 1)
/-! ## Integer strip data and the rounded contraction -/
/-- The nearest integer to `z / 2⁵⁸`, where halves are rounded away from zero. -/
def roundGrid (z : ℤ) : ℤ := if 0 ≤ z then (z + 2 ^ 57) / 2 ^ 58 else -((-z + 2 ^ 57) / 2 ^ 58)
/-- The product of two integer matrices in units of `2⁻⁵⁸`, every entry rounded to the grid. -/
def roundMul {l m n : Type*} [Fintype m] (A : Matrix l m ℤ) (B : Matrix m n ℤ) : Matrix l n ℤ := fun i j => roundGrid (∑ k, A i k * B k j)
/-- The sum of the squares of all entries. -/ def squareSum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) : ℤ := ∑ i, ∑ j, A i j ^ 2
/-- The integer data of a strip state of width `W`: for the `2 W` bonds of a two-column cell the dimensions, the charge labels of the basis vectors, the tensors and
the diagonal reference states in units of `2⁻⁵⁸`; and in units of `2⁻²⁵` the skew generator of the gate and an approximation of the gate itself. -/
structure StripInput (W : ℕ) where
  /-- the dimension of the virtual bond before site `i` -/ dim : Fin (2 * W) → ℕ
  /-- the charges of the basis vectors of this bond -/ label : ∀ i, Fin (dim i) → ℤ
  /-- the tensor of site `i` for each of the two spin values -/ tensor : ∀ i, Bool → Matrix (Fin (dim i)) (Fin (dim (nextSite i))) ℤ
  /-- the diagonal of the reference state on the bond before site `i` -/ weight : ∀ i, Fin (dim i) → ℤ
  /-- the skew-symmetric generator `Ω` of the gate `(1 + Ω)⁻¹ (1 - Ω)` -/ skew : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℤ
  /-- the approximation of the gate -/ proxy : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℤ
  weight_nonneg : ∀ i x, 0 ≤ weight i x
  weight_sum : ∀ i, ∑ x, weight i x = 2 ^ 58
  skew_transpose : skewᵀ = -skew
/-- Only the blocks with `a ≤ b` are computed, the others are their transposes. -/
def half {n : Type*} (F : ℕ → ℕ → Matrix n n ℤ) (a b : ℕ) : Matrix n n ℤ := if a ≤ b then F a b else (F b a)ᵀ
/-- The number with the binary digits `s 0, s 1, …`. -/ def spinCode {k : ℕ} (s : Fin k → Bool) : ℕ := ∑ j, if s j then 2 ^ (j : ℕ) else 0
/-- The real matrices `σˣ`, `-i σʸ`, `σᶻ`. In the frame of the tensors the product `Sᵃ_u Sᵃ_v` on a bond is `-1/4` times the product of these matrices, for each of
the three axes. -/
def realPauli : Axis → Matrix Bool Bool ℤ
  | .X => fun s t => if s = t then 0 else 1 | .Y => fun s t => if s = t then 0 else if s then 1 else -1
  | .Z => fun s t => if s = t then (if s then -1 else 1) else 0
/-- The positions of the two ends of a bond inside a strip, moved to the first two columns. -/ def bondSites (W : ℕ) (b : BrickBond) : List ℕ :=
  let p := W * (b.1 % 2).toNat + b.2.1.toNat
  [p, if b.2.2 then p + 1 else p + W]
/-- The positions of the four sites of the gate in the upper and in the lower strip. -/
def sideSites (W : ℕ) (upper : Bool) : List ℕ := if upper then [W, 3 * W, 2 * W, 2 * W + 1] else [2 * W - 1, 4 * W - 1, 3 * W - 2, 3 * W - 1]
/-- The numbers of these four sites in the list `gateSite`. -/
def sideIndex (upper : Bool) : Fin 4 → Fin 8 := if upper then ![1, 3, 6, 7] else ![0, 2, 4, 5]
/-- The end of a bond that lies outside the gate, in the upper or in the lower strip, if any. -/
def outerEnd (b : BrickBond) (upper : Bool) : List BrickSite := [(b.1, b.2.1), brickEnd b].filter fun u =>
    decide ((∀ j, gateSite j ≠ u) ∧ decide (0 ≤ u.2) = upper)
/-- The product of the matrices `realPauli a` on those ends of the bond that lie in the gate. -/
def gateOperator (a : Axis) (b : BrickBond) : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℤ := fun s t =>
  ∏ j, if gateSite j = (b.1, b.2.1) ∨ gateSite j = brickEnd b then realPauli a (s j) (t j) else if s j = t j then 1 else 0
namespace StripInput
variable {W : ℕ} (D : StripInput W)
/-- Families of integer matrices on the bond before site `i`, numbered by the spins kept so far. -/
abbrev Blocks (i : Fin (2 * W)) : Type := ℕ → ℕ → Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℤ
/-- `Uᵃᵀ M Uᵇ` with the tensor of site `i`, rounded after each of the two products. -/
def push (i : Fin (2 * W)) (a b : Bool) (M : Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℤ) :
    Matrix (Fin (D.dim (nextSite i))) (Fin (D.dim (nextSite i))) ℤ := roundMul (roundMul (D.tensor i a)ᵀ M) (D.tensor i b)
/-- `Uᵃ M Uᵇᵀ` with the tensor of site `i`, rounded after each of the two products. -/
def pull (i : Fin (2 * W)) (a b : Bool) (M : Matrix (Fin (D.dim (nextSite i))) (Fin (D.dim (nextSite i))) ℤ) :
    Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℤ := roundMul (roundMul (D.tensor i a) M) (D.tensor i b)ᵀ
/-- One step from left to right that keeps the spin of site `i`: it becomes the highest digit. -/
def pushKeep (i : Fin (2 * W)) (size : ℕ) (F : D.Blocks i) : D.Blocks (nextSite i) := fun a b =>
  D.push i (a / size % 2 == 1) (b / size % 2 == 1) (half F (a % size) (b % size))
/-- One step from left to right that traces out the spin of site `i`. -/
def pushSkip (i : Fin (2 * W)) (F : D.Blocks i) : D.Blocks (nextSite i) := fun a b => D.push i false false (F a b) + D.push i true true (F a b)
/-- One step from right to left that keeps the spin of site `i`: it becomes the highest digit. -/
def pullKeep (i : Fin (2 * W)) (size : ℕ) (F : D.Blocks (nextSite i)) : D.Blocks i := fun a b =>
  D.pull i (a / size % 2 == 1) (b / size % 2 == 1) (half F (a % size) (b % size))
/-- One step from right to left that traces out the spin of site `i`. -/
def pullSkip (i : Fin (2 * W)) (F : D.Blocks (nextSite i)) : D.Blocks i := fun a b => D.pull i false false (F a b) + D.pull i true true (F a b)
/-- The contraction from the right end up to the bond before site `i`. The list says for each site, beginning with site `i`, whether its spin is kept. The first
component counts the spin configurations. -/
def pullRun : List Bool → (i : Fin (2 * W)) → ℕ × D.Blocks i
  | [], _ => (1, fun _ _ => Matrix.diagonal fun _ => 2 ^ 58) | true :: rest, i =>
    let next := pullRun rest (nextSite i)
    (2 * next.1, D.pullKeep i next.1 next.2)
  | false :: rest, i =>
    let next := pullRun rest (nextSite i)
    (next.1, D.pullSkip i next.2)
/-- The pairing `∑ₓᵧ Lₓᵧ Rₓᵧ` of both contractions at a bond. The sum over each pair of charge sectors is rounded separately. -/
def pair (i : Fin (2 * W)) (L R : Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℤ) : ℤ :=
  ∑ q ∈ Finset.univ.image fun p : Fin (D.dim i) × Fin (D.dim i) => (D.label i p.1, D.label i p.2),
    roundGrid (∑ x, ∑ y, if (D.label i x, D.label i y) = q then L x y * R x y else 0)
/-- The contraction from the left along the first list, followed by the pairing with the contraction from the right along the second list. -/
def contract : List Bool → List Bool → (i : Fin (2 * W)) → ℕ → D.Blocks i → ℕ → ℕ → ℕ → ℕ → ℤ
  | [], right, i, _, F, a, b, c, d => D.pair i (half F a b) (half (D.pullRun right i).2 c d)
  | true :: rest, right, i, size, F, a, b, c, d => contract rest right (nextSite i) (2 * size) (D.pushKeep i size F) a b c d
  | false :: rest, right, i, size, F, a, b, c, d => contract rest right (nextSite i) size (D.pushSkip i F) a b c d
/-- The entry of the computed reduced density matrix (in units of `2⁻⁵⁸`) of the spins at the listed positions of a strip. Digit `k` of the row and column number belongs to
the `k`-th position of the list. The first half of the spins is contracted from the left, the second half from the right, and the lower triangle is filled by symmetry. -/
def reduced (hW : 0 < W) (positions : List ℕ) (row col : ℕ) : ℤ :=
  let sorted := positions.mergeSort (· ≤ ·)
  let kept := sorted.take ((sorted.length + 1) / 2)
  let back := (sorted.drop ((sorted.length + 1) / 2)).reverse
  let first := sorted.headD 0
  let cut := kept.getLastD 0
  let last := sorted.getLastD 0
  let digits := fun (number : ℕ) (sites : List ℕ) => sites.foldr (fun p rest => number / 2 ^ positions.idxOf p % 2 + 2 * rest) 0
  D.contract ((List.range (cut + 1 - first)).map fun k => decide (first + k ∈ kept))
    ((List.range (last - cut)).map fun k => decide (cut + 1 + k ∈ back)) (StripData.cellSite hW first) 1 (fun _ _ => Matrix.diagonal (D.weight _))
    (digits (min row col) kept) (digits (max row col) kept) (digits (min row col) back) (digits (max row col) back)
/-- The trace of the computed two-spin density matrix with the product of the real matrices on a bond that meets no gate. -/
def bareSum (hW : 0 < W) (a : Axis) (b : BrickBond) : ℤ :=
  ∑ s : Fin 2 → Bool, ∑ t : Fin 2 → Bool, D.reduced hW (bondSites W b) (spinCode s) (spinCode t) * (realPauli a (t 0) (s 0) * realPauli a (t 1) (s 1))
/-- The computed density matrix of the four gate sites in one strip. If the bond has an end outside the gate in this strip, then the matrix `realPauli a` on this
end is included and traced out. -/
def sideMatrix (hW : 0 < W) (a : Axis) (b : BrickBond) (upper : Bool) (s t : Fin 4 → Bool) : ℤ :=
  match outerEnd b upper with
  | [] => D.reduced hW (sideSites W upper) (spinCode s) (spinCode t)
  | u :: _ => ∑ p : Bool, ∑ q : Bool, D.reduced hW (sideSites W upper ++ [(stripPosition W u).toNat])
        (spinCode s + if p then 16 else 0) (spinCode t + if q then 16 else 0) * realPauli a q p
/-- The computed trace for a bond that meets the gate. -/
def gateSum (hW : 0 < W) (a : Axis) (b : BrickBond) : ℤ := ∑ s : Fin 8 → Bool, ∑ t : Fin 8 → Bool,
    D.sideMatrix hW a b false (s ∘ sideIndex false) (t ∘ sideIndex false) * D.sideMatrix hW a b true (s ∘ sideIndex true) (t ∘ sideIndex true) *
      (D.proxyᵀ * gateOperator a b * D.proxy) t s
/-- The computed reference energy per site for the axis `a`: the exact rational number that the program prints. -/
def energy (hW : 0 < W) (a : Axis) : ℚ := -(∑ b ∈ bareBonds W, D.bareSum hW a b : ℤ) / (16 * W * 2 ^ 58)
    - (∑ b ∈ incidentBonds, D.gateSum hW a b : ℤ) / (16 * W * (2 ^ 58) ^ 2 * (2 ^ 25) ^ 2)
/-- The rounded Gram matrix minus the identity, `Rᵢ`. -/ def gramResidual (i : Fin (2 * W)) : Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℤ :=
  roundMul (D.tensor i false) (D.tensor i false)ᵀ + roundMul (D.tensor i true) (D.tensor i true)ᵀ - Matrix.diagonal fun _ => 2 ^ 58
/-- The rounded image of the reference state minus the next reference state, `Nᵢ`. -/
def transferResidual (i : Fin (2 * W)) : Matrix (Fin (D.dim (nextSite i))) (Fin (D.dim (nextSite i))) ℤ :=
  D.push i false false (Matrix.diagonal (D.weight i)) + D.push i true true (Matrix.diagonal (D.weight i)) - Matrix.diagonal (D.weight (nextSite i))
/-- The residual `(1 + Ω) Q̂ - (1 - Ω)` of the approximate gate, in units of `2⁻⁵⁰`. -/
def gateResidual : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℤ := ((Matrix.diagonal fun _ => 2 ^ 25) + D.skew) * D.proxy
    - (2 ^ 25 : ℤ) • ((Matrix.diagonal fun _ => 2 ^ 25) - D.skew)
/-- The bound `bᵢ` of the Gram defect, computed from `Rᵢ`. -/
noncomputable def gramBound (i : Fin (2 * W)) : ℝ := (Real.sqrt (squareSum (D.gramResidual i)) + D.dim i) / 2 ^ 58
/-- The bound of the transfer defect of site `i`, computed from `Nᵢ` and `Rᵢ`, for data with bond dimensions at most `χ`. -/
noncomputable def transferBound (χ : ℕ) (i : Fin (2 * W)) : ℝ :=
  (Real.sqrt (squareSum (D.transferResidual i)) + 3 * χ) * Real.sqrt (D.dim (nextSite i)) / 2 ^ 58 + 3 * D.gramBound i
end StripInput
/-- **Named computer check (strip states).** There are integer strip data of width `W` with bond dimensions at most `χ` for which the exact integer program gives:
Gram defects at most `β`, a total transfer defect at most `δ`, a gate residual at most `γ`, and the reference energies `e`. -/
def StripCheck (W : ℕ) (hW : 0 < W) (χ : ℕ) (β δ γ : ℚ) (e : Axis → ℚ) : Prop := ∃ D : StripInput W, (∀ i, D.dim i ≤ χ) ∧ (∀ i, D.gramBound i ≤ β) ∧
    ∑ i, D.transferBound χ i ≤ δ ∧ Real.sqrt (squareSum D.gateResidual) / 2 ^ 50 ≤ γ ∧ ∀ a, D.energy hW a = e a
/-- The computed energies of the strip state for the easy plane (`χ = 512`), in the frame of the tensors. The physical axes `X, Y, Z` are the axes `Z, X, Y` of this frame. -/
def planeStripEnergy : Axis → ℚ
  | .X => -522195309927783781584707485371524437677425672132297 / 3741444191567111470601433171753684530319187310018560
  | .Y => -10568995492633798614581243269999195205290642388019 / 93536104789177786765035829293842113257979682750464
  | .Z => -2093673455048277318794463026633158609045326152534559 / 7482888383134222941202866343507369060638374620037120
/-- **Named computer check (strip state for the easy plane).** The tensors are public: file `honeycomb-strip-X512-v1.tar` of doi 10.5281/zenodo.25349143, SHA-256
`086f3e7baffd58e94285c667f89eb8942c2181fd286cbea4aa154999ffb53e5e`. -/
def PlaneStripCheck : Prop := StripCheck 10 (Nat.succ_pos 9) 512 (6858555 / 10 ^ 20) (741024154 / 10 ^ 20)
    (346255968145018 / 10 ^ 20) planeStripEnergy
/-- The computed energies of the strip state for the easy axis (`χ = 1024`). -/ def axisStripEnergy : Axis → ℚ
  | .X => -914684250993230989414893719324353017336507643484149 / 7482888383134222941202866343507369060638374620037120
  | .Y => -914684250993230989414893719324353017336507643484149 / 7482888383134222941202866343507369060638374620037120
  | .Z => -542395356370885746163489881075108044364221162772227 / 1870722095783555735300716585876842265159593655009280
/-- **Named computer check (strip state for the easy axis).** The tensors are public: file `honeycomb-strip-Z1024-v1.tar` of doi 10.5281/zenodo.25349143, SHA-256
`396488da1ebab943d2d83e088b1606ffc7a05a62ad378271a57fa5173c27eda5`. -/
def AxisStripCheck : Prop := StripCheck 10 (Nat.succ_pos 9) 1024 (9328738 / 10 ^ 20) (1200535840 / 10 ^ 20)
    (215641621699883 / 10 ^ 20) axisStripEnergy
/-- The computed energies of the isotropic strip state (`χ = 2048`). -/ def isotropicStripEnergy : Axis → ℚ
  | .X => -1156351763870906556627369057998325083383394939297577 / 7482888383134222941202866343507369060638374620037120
  | .Y => -1156351763870906556627369057998325083383394939297577 / 7482888383134222941202866343507369060638374620037120
  | .Z => -3502455499509335247723882828943755889802913993345521 / 14965776766268445882405732687014738121276749240074240
/-- **Named computer check (isotropic strip state).** The tensors are public: file `honeycomb-isotropic-2048-v1.npz` of doi 10.5281/zenodo.25349143, SHA-256
`45697bbd5bb3d0adf6ec782ec05131e0dd0bd96faf3b495c636f67ded212b5f4`. -/
def IsotropicStripCheck : Prop := StripCheck 10 (Nat.succ_pos 9) 2048 (15587513 / 10 ^ 20) (2912637932 / 10 ^ 20)
    (214269980287543 / 10 ^ 20) isotropicStripEnergy
/-! ## The certificate at `Δ = 2` -/
/-- The three-layer circuit of the points `Δ = 0` and `Δ = 2`: cosine `144/145`, sine `17/145`. -/
def pointCircuit : List (Fin 12 × ℚ) := [(0, 1 / 17), (1, 1 / 17), (2, 1 / 17)]
/-- The energy components `x = -y` and `z` of the three-layer circuit. -/ def pointX : ℚ := 778494904164 / 9294114390625
/-- The energy component `z` of the three-layer circuit. -/ def pointZ : ℚ := 232160277450015465924778563 / 691044498448181720703125000
/-- The weight and tangent of the certificate at `Δ = 2`. -/ def axisPointCap : CapData where
  weights := ![249 / 1000, -705 / 1000, -764 / 1000, 2220 / 1000, 0]
  angle := 0
  amp := 121 / 1000
  ratio := 0
/-- The integral enclosures of the certificate at `Δ = 2`, in units of `2⁻³⁰`. -/
def AxisPointCheck : Prop := axisPointCap.AxisCheck ![46605149 / 1073741824, 385166530 / 1073741824] ![47447270 / 1073741824, 392126189 / 1073741824]
/-! ## The named computer checks of Theorem 6.1 -/
namespace SegmentRecord
/-- **Named computer check (integrals of a segment).** The integrals of the linearized cap lie in the intervals of the record. -/
def IntegralCheck (r : SegmentRecord) : Prop :=
  match r.comp with
  | .X => r.capData.PlaneCheck r.integralLo r.integralHi
  | .Z => r.capData.AxisCheck (fun i => r.integralLo i.castSucc) fun i => r.integralHi i.castSucc
end SegmentRecord
/-- The weight and the tangent of the certificate at `Δ = 0`. -/ def planePointCap : CapData where
  weights := ![13 / 1000, -218 / 1000, 210 / 1000, 995 / 1000, 0]
  angle := 0
  amp := 142 / 1000
  ratio := 635 / 1000
/-- **Named computer check (integrals at `Δ = 0`).** In units of `2⁻³⁰`. -/
def PlanePointCheck : Prop := planePointCap.PlaneCheck ![49693557 / 1073741824, 229891128 / 1073741824, 188809620 / 1073741824]
    ![50132020 / 1073741824, 232279326 / 1073741824, 190430319 / 1073741824]
/-- **Named computer check (one segment).** There is a record for the component `a`, the segment `[lo, hi]` and the bound `b` whose energy line satisfies `E`, whose
integrals lie in the intervals of the record, and whose integer matrices pass the elimination at both ends. The records are in `HoneycombXXZ/ClusterData.lean`, the
programs in `honeycomb-xxz-lro-replay-v1.tar.gz` of doi 10.5281/zenodo.25349143, SHA-256 `c3fb2cbde7915ce32c4ea557e58e2322fe77b38e4d4c0d857c9599735b3d105f`. -/
def SegmentCheck (a : Comp) (lo hi b : ℚ) (E : SegmentRecord → Prop) : Prop :=
  ∃ r : SegmentRecord, r.comp = a ∧ r.lo = lo ∧ r.hi = hi ∧ r.target = b ∧ r.Admissible ∧ E r ∧ r.IntegralCheck ∧ r.PivotCheck
/-- The segments whose energy bound comes from a circuit: component, ends, and lower bound of the order parameter. -/
def circuitSegments : List (Comp × ℚ × ℚ × ℚ) := [(.X, 0, 8 / 25, 1 / 1000), (.X, 8 / 25, 2 / 5, 1 / 20000), (.X, 2 / 5, 203 / 500, 1 / 100000),
    (.X, 203 / 500, 821 / 2000, 1 / 100000), (.Z, 2731 / 2000, 1367 / 1000, 1 / 200000),
    (.Z, 1367 / 1000, 11 / 8, 1 / 10000), (.Z, 11 / 8, 7 / 5, 1 / 10000), (.Z, 7 / 5, 2, 1 / 1000)]
/-- The energy line `c₀ + c₁ Δ` of the strip state for the easy plane, by Theorem 5.1 for `L = 848366`. -/
def planeStripLine : ℚ × ℚ := (planeStripEnergy .Z + planeStripEnergy .X
    + 866942121400662217554319041446212940918697030837164109824121 / 28544953854119197621165719388989902727654932480000000000000000000,
   planeStripEnergy .Y)
/-- The energy line `c₀ + c₁ Δ` of the strip state for the easy axis, by Theorem 5.1 for `L = 666518`. -/
def axisStripLine : ℚ × ℚ := (axisStripEnergy .X + axisStripEnergy .Y, axisStripEnergy .Z
    + 2662486768922786531417880080703772428675011901860458992670671 / 71362384635297994052914298472474756819137331200000000000000000000)
/-- The named computer checks of Theorem 6.1. -/ structure IntervalChecks : Prop where
  /-- the eight segments with a circuit, whose exact energy is the energy line of the record -/
  circuits : ∀ s ∈ circuitSegments, SegmentCheck s.1 s.2.1 s.2.2.1 s.2.2.2 fun r => CircuitCheck r.comp r.layers r.energyConst r.energySlope
  /-- the segment `[821/2000, 47/100]` with the energy line of a strip state -/
  planeSegment : SegmentCheck .X (821 / 2000) (47 / 100) (1 / 100000) fun r => (r.energyConst, r.energySlope) = planeStripLine
  /-- the segment `[13399/10000, 2731/2000]` with the energy line of a strip state -/
  axisSegment : SegmentCheck .Z (13399 / 10000) (2731 / 2000) (1 / 200000) fun r => (r.energyConst, r.energySlope) = axisStripLine
  /-- the integer output of the strip state for the easy plane -/ planeStrip : PlaneStripCheck
  /-- the integer output of the strip state for the easy axis -/ axisStrip : AxisStripCheck
  /-- the energy of the three-layer circuit for the point `Δ = 0` -/ planePointEnergy : CircuitCheck .X pointCircuit (-pointX - pointZ) (-pointX)
  /-- the energy of the three-layer circuit for the point `Δ = 2` -/ axisPointEnergy : CircuitCheck .Z pointCircuit (-2 * pointX) (-pointZ)
  /-- the integrals for the point `Δ = 0` -/ planePoint : PlanePointCheck
  /-- the integrals for the point `Δ = 2` -/ axisPoint : AxisPointCheck
/-- Every periodic-limit ground state of `H_Δ` has a squared Néel order parameter above `b`. -/
def HasOrderAbove (a : Comp) (Δ b : ℝ) : Prop := ∀ ω : State, IsPeriodicLimit Δ ω → ∃ m : ℝ, IsOrderParameter ω a m ∧ b < m
/-! ## Ground states of the infinite lattice -/
/-- `ω` is an infinite-volume ground state of `H_Δ`: no local change lowers the energy, `ω(A* [H_Δ, A]) ≥ 0` for every local observable `A`. -/
def IsGroundState (Δ : ℝ) (ω : State) : Prop := ∀ A : LocalAlgebra, 0 ≤ ω (star A * commutatorH Δ A)
/-! ## The theorems -/
/-- **Periodic-limit ground states exist** for every coupling, so the theorems about them are not empty. -/
theorem exists_periodicLimit (Δ : ℝ) : ∃ ω : State, IsPeriodicLimit Δ ω := by sorry
/-- **Theorem 2.2 (bulk Gaussian domination).** For `Δ ≥ 0`, an ordering component with coupling `g > 0` and every periodic real site field `h`, the thermodynamic
ground-state energies per site `e₀(h)` and `e₀(0) = ε₀(Δ)` exist and `e₀(h) ≥ e₀(0)`. -/
theorem theorem_2_2 : ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ h : Site → ℝ, IsPeriodicField h →
    ∃ e₀ eh : ℝ, IsEnergyDensity Δ a (fun _ => 0) e₀ ∧ IsEnergyDensity Δ a h eh ∧ e₀ ≤ eh := by sorry
/-- **Theorem 3.1(1) (Kraus variational inequality).** For `Δ ≥ 0`, an ordering component with coupling `g > 0`, every periodic-limit ground state, every field of
finite support and every local observable `B`. -/
theorem theorem_3_1_1 : ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    ∀ h : Site → ℝ, h.support.Finite → ∀ B : LocalAlgebra, (ω (star B * commutatorH Δ B)).im = 0 ∧ 0 ≤ (ω (star B * commutatorH Δ B)).re
          - 2 * a.coupling Δ * (ω (fieldObservable a h * B)).re + a.coupling Δ / 2 * fieldEnergy h ∧ ‖ω (fieldObservable a h * B)‖ ^ 2 ≤
        fieldEnergy h / (2 * a.coupling Δ) * (ω (star B * commutatorH Δ B)).re := by sorry
/-- **Theorem 3.1(2) (no zero mode, inverse-moment bound).** For `Δ ≥ 0`, an ordering component with coupling `g > 0`, every periodic-limit ground state and every
field `h` of finite support: the GNS Hamiltonian is self-adjoint, its graph is the closure of the pairs `(A Ω, [H_Δ, A] Ω)`, the vector `F Ω` has exactly one
spectral measure `μ_F`, and `μ_F` lives on `[0, ∞)`, has no atom at `0`, and satisfies `∫ E⁻¹ dμ_F(E) ≤ κ / (2 g)`. -/
theorem theorem_3_1_2 : ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω → IsSelfAdjoint (gnsHamiltonian ω Δ) ∧
    (gnsHamiltonian ω Δ).graph = (Submodule.span ℂ (Set.range fun A : LocalAlgebra =>
      (gnsVector ω A, gnsVector ω (commutatorH Δ A)))).topologicalClosure ∧ ∀ h : Site → ℝ, h.support.Finite →
      ∃ μ : Measure ℝ, IsSpectralMeasure (gnsHamiltonian ω Δ) (gnsVector ω (fieldObservable a h)) μ ∧
        (∀ μ' : Measure ℝ, IsSpectralMeasure (gnsHamiltonian ω Δ) (gnsVector ω (fieldObservable a h)) μ' → μ' = μ) ∧ μ (Set.Iio 0) = 0 ∧ μ {0} = 0 ∧
        ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ ≤ ENNReal.ofReal (fieldEnergy h / (2 * a.coupling Δ)) := by sorry
/-- **Theorem 3.1(3) (two-band infrared bound).** For `Δ ≥ 0`, an ordering component with coupling `g > 0` and every periodic-limit ground state: the joint
momentum-energy spectral measure `dμ_τ = D dν` exists, and as an inequality of positive matrix-valued measures on the whole Brillouin zone, `2 K(k) [∫ E⁻¹ dμ_τ(k,
E)] K(k) ≤ K(k) / g dk`. Since `K(0)` vanishes exactly on the uniform staggered vector `(1, 1)`, at `k = 0` this is a statement on the optical mode only. -/
theorem theorem_3_1_3 : ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    (∃ ν D, IsJointSpectralMeasure ω Δ a ν D) ∧ ∀ ν D, IsJointSpectralMeasure ω Δ a ν D →
      ∀ (c : Bool → ℂ) (S : Set (ℝ × ℝ)), MeasurableSet S → S ⊆ brillouin → 2 * ∫⁻ p in S ×ˢ Set.univ,
            ENNReal.ofReal (star (blochK p.1 *ᵥ c) ⬝ᵥ D p *ᵥ (blochK p.1 *ᵥ c)).re / ENNReal.ofReal p.2 ∂ν ≤ ENNReal.ofReal
              (∫ k in S, (star c ⬝ᵥ blochK k *ᵥ c).re / a.coupling Δ ∂bzMeasure) := by sorry
/-- **Theorem 4.1(1) (third-order Stieltjes factorization).** -/ theorem theorem_4_1_1 : ∀ ξ₁ ξ₂ : ℝ, 0 < ξ₁ → 0 < ξ₂ →
    let σ := ξ₁ + ξ₂
    let p := ξ₁ * ξ₂
    let α₁ := (σ ^ 4 - p * σ ^ 2 + 3 * p ^ 2) / (2 * p * σ ^ 3)
    let α₃ := (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3)
    let α₅ := 1 / (2 * p * σ ^ 3)
    0 < j3Lambda ξ₁ ξ₂ ∧
    (∀ x : ℝ, j3Poly ξ₁ ξ₂ x = j3Lambda ξ₁ ξ₂ - x + α₁ * x ^ 2 + α₃ * x ^ 4 + α₅ * x ^ 6) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ j3Poly ξ₁ ξ₂ x ∧ j3Lambda ξ₁ ξ₂ * (1 - x * ((σ - x) / p)) ^ 2 ≤ j3Poly ξ₁ ξ₂ x) ∧
    (∀ (μ : Measure ℝ) (A : ℝ), IsFiniteMeasure μ → μ (Set.Iio 0) = 0 → ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂μ ≤ ENNReal.ofReal A → 0 ≤ A →
      Integrable (fun E : ℝ => E ^ 5) μ → μ.real Set.univ ≤ j3Lambda ξ₁ ξ₂ * A + α₁ * ∫ E, E ∂μ + α₃ * ∫ E, E ^ 3 ∂μ + α₅ * ∫ E, E ^ 5 ∂μ) := by sorry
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
        + (3 * p - 2 * σ ^ 2) / (2 * p * σ ^ 3) * m₃ + 1 / (2 * p * σ ^ 3) * m₅ = (m₁ + A * p) / σ := by sorry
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
          - 1 / 2 * ∑ s, ∫ k, max 0 (bandValue s k (W.symbol k)) * c s k ∂bzMeasure ≤ m := by sorry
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
  ∀ δ L : ℝ, 0 < δ → 0 < L → 9 / 4 * (Real.sqrt (16 / (3 * δ)) + 5) * δ + 12 / Real.sqrt (16 / (3 * δ)) ≤ 9 / 4 * (L + 5) * δ + 12 / L := by sorry
/-- **The energy at the isotropic point (abstract and Table 1).** Given the named computer check, the ground-state energy per site of the Heisenberg antiferromagnet
`Δ = 1` is at most `-0.543039`. -/
theorem isotropic_energy : IsotropicStripCheck → ∀ ε₀ : ℝ, IsGroundEnergyDensity 1 ε₀ → ε₀ ≤ -0.543039 := by sorry
/-- **Theorem 6.1 (order on `[0, 47/100]` and `[13399/10000, 2]`).** Given the named computer checks, every periodic-limit ground state has long-range Néel order
with the stated bounds, for the component `X` in the easy-plane part and for the component `Z` in the easy-axis part. -/
theorem theorem_6_1 : IntervalChecks → (HasOrderAbove .X 0 (1 / 100) ∧ (∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 8 / 25 → HasOrderAbove .X Δ (1 / 1000)) ∧
      (∀ Δ : ℝ, 8 / 25 ≤ Δ → Δ ≤ 2 / 5 → HasOrderAbove .X Δ (1 / 20000)) ∧ ∀ Δ : ℝ, 2 / 5 ≤ Δ → Δ ≤ 47 / 100 → HasOrderAbove .X Δ (1 / 100000)) ∧
    (HasOrderAbove .Z 2 (1 / 25) ∧ (∀ Δ : ℝ, 7 / 5 ≤ Δ → Δ ≤ 2 → HasOrderAbove .Z Δ (1 / 1000)) ∧
      (∀ Δ : ℝ, 1367 / 1000 ≤ Δ → Δ ≤ 7 / 5 → HasOrderAbove .Z Δ (1 / 10000)) ∧
      ∀ Δ : ℝ, 13399 / 10000 ≤ Δ → Δ ≤ 1367 / 1000 → HasOrderAbove .Z Δ (1 / 200000)) := by sorry
/-- **Theorem 6.2(1).** For every `Δ ∈ [2, 11/4]` every periodic-limit ground state has the squared Néel order parameter `m_Z² > 1/25 - (1919/1000) (1/50) =
81/50000`. The two named checks are the exact energy of the three-layer circuit and the enclosures of two integrals. -/
theorem theorem_6_2_1 : CircuitCheck .Z pointCircuit (-2 * pointX) (-pointZ) → AxisPointCheck →
    ∀ Δ : ℝ, 2 ≤ Δ → Δ ≤ 11 / 4 → ∀ ω : State, IsPeriodicLimit Δ ω → ∃ m : ℝ, IsOrderParameter ω .Z m ∧ 1 / 25 - 1919 / 1000 * (1 / 50) < m := by sorry
/-- **Theorem 6.2(2).** The integral `I_BZ` (its integrand grows only like `1/|k|` at `k = 0`) is below `31/20`, and for every `Δ ≥ 11/4` every periodic-limit
ground state has `m_Z² ≥ 1/4 - I_BZ / √(24 (Δ - 1)) ≥ 1/4 - I_BZ / √42 > 0.0108 > 1/100`. No computer check. -/
theorem theorem_6_2_2 : constantCapIntegral < 31 / 20 ∧ ∀ Δ : ℝ, 11 / 4 ≤ Δ → ∀ ω : State, IsPeriodicLimit Δ ω → ∃ m : ℝ, IsOrderParameter ω .Z m ∧
      1 / 4 - constantCapIntegral / Real.sqrt (24 * (Δ - 1)) ≤ m ∧ 1 / 4 - constantCapIntegral / Real.sqrt 42
        ≤ 1 / 4 - constantCapIntegral / Real.sqrt (24 * (Δ - 1)) ∧ 0.0108 < 1 / 4 - constantCapIntegral / Real.sqrt 42 := by sorry
/-- **Spontaneous symmetry breaking (Section 1.1).** For `Δ ≥ 0` and an ordering component with coupling `g > 0`: if the squared order parameter `m` of a periodic-limit
ground state is positive, then there are two infinite-volume ground states with the opposite staggered magnetizations `± 2 m / (1 + m)` at every site. -/
theorem symmetry_breaking : ∀ (Δ : ℝ) (a : Comp), 0 ≤ Δ → 0 < a.coupling Δ → ∀ ω : State, IsPeriodicLimit Δ ω →
    ∀ m : ℝ, IsOrderParameter ω a m → 0 < m → ∃ ω₁ ω₂ : State, IsGroundState Δ ω₁ ∧ IsGroundState Δ ω₂ ∧
        ∀ u : Site, ω₁ (staggeredAt a u) = ((2 * m / (1 + m) : ℝ) : ℂ) ∧ ω₂ (staggeredAt a u) = ((-(2 * m / (1 + m)) : ℝ) : ℂ) := by sorry
end HoneycombXXZ

namespace StieltjesCap
open Polynomial
/-- Every feasible cap of order at most 2k, k ≥ 1, can be reduced to order at most 2k−1 by subtracting one square. Its factors have positive knots, possibly
repeated. The reduction works simultaneously for all moment functionals nonnegative on squares. -/
theorem even_order (k : ℕ) (hk : 1 ≤ k) (P : ℝ[X]) (hdeg : P.natDegree ≤ 2*k) (hcap : ∀ x : ℝ, 0 ≤ x → x ≤ P.eval (x^2)) :
    ∃ (Q : ℝ[X]) (c : ℝ) (a : Fin k → ℝ), Q.natDegree < 2*k ∧ (∀ x : ℝ, 0 ≤ x → x ≤ Q.eval (x^2)) ∧ 0 ≤ c ∧ (∀ i, 0 < a i) ∧
      P = Q + (C c * ∏ i, (X - C (a i)))^2 ∧ (P.natDegree = 2*k → 0 < c ∧ ∃ u : ℝ, 0 < u ∧ Q.eval (u^2) = P.eval (u^2) ∧
          ∀ x : ℝ, 0 ≤ x → P.eval (u^2) - u ≤ Q.eval (x^2) - x) ∧ ∀ L : ℝ[X] →ₗ[ℝ] ℝ, (∀ R : ℝ[X], 0 ≤ L (R^2)) → L Q ≤ L P := by sorry
end StieltjesCap
