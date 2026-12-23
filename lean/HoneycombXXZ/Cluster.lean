-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.Definitions
public import HoneycombXXZ.Lattice
public import HoneycombXXZ.Caps

/-!
# The cluster of twelve spins and its positive definite matrices

The cluster is a hexagon of the honeycomb lattice with the six outside neighbours of its corners.
For every certified segment of the coupling `Δ` a record of integers (`SegmentRecord`) defines

* `SegmentRecord.clusterWitness r Δ`: the rational matrix `M_a(Δ)` of the certificate at an end
  point `Δ` of the segment,
* `SegmentRecord.clusterWitnessReal r Δ`: the same matrix for real `Δ` in the segment, where for the
  component `Z` the factor `√(2/Δ)` is replaced by a line through its values at the ends,
* `SegmentRecord.integerBlock r Δ k`: an integer matrix below `2⁵¹ M_a(Δ)` on the configurations with
  `k` occupied sites,
* `LowerSchurPositive`: the integer elimination that shows that such a matrix is positive definite.

Configurations are functions to `Bool`, and `true` is an occupied site (`σᶻ = -1`). The configuration
with the number `n` has the site `i` occupied when the binary digit `i` of `n` is `1`.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace HoneycombXXZ

/-! ## Symmetries of the lattice and the cluster -/

/-- A symmetry of the honeycomb lattice. In the plane it is `x ↦ L x + const` or `x ↦ -L x + const`
(for `inversion`), where the linear map `L` permutes the three bond vectors by `dir`. The site
`A(0,0)` goes to `A(shift)`, or to `B(shift)` for an inversion. -/
structure LatticeSymmetry where
  /-- the permutation of the three bond directions -/
  dir : Fin 3 → Fin 3
  /-- whether the two sublattices are exchanged -/
  inversion : Bool
  /-- the cell of the image of `A(0,0)` -/
  shift : Cell
  dir_injective : Function.Injective dir := by decide

/-- The linear part `L` on lattice vectors: `(1,0)` is the difference of the bond vectors `0` and
`1`, and `(0,1)` is the difference of the bond vectors `0` and `2`. -/
def LatticeSymmetry.linear (g : LatticeSymmetry) (c : Cell) : Cell :=
  c.1 • (step (g.dir 0) - step (g.dir 1)) + c.2 • (step (g.dir 0) - step (g.dir 2))

/-- The image of a site. -/
def LatticeSymmetry.act (g : LatticeSymmetry) (u : Site) : Site :=
  if g.inversion then
    if u.2 then (g.shift - g.linear u.1 - step (g.dir 0), false) else (g.shift - g.linear u.1, true)
  else
    if u.2 then (g.shift + g.linear u.1 + step (g.dir 0), true) else (g.shift + g.linear u.1, false)

/-- The twelve symmetries of the lattice that map the cluster to itself. -/
def clusterSymmetry : Fin 12 → LatticeSymmetry :=
  ![.mk ![0, 1, 2] false (0, 0),
    .mk ![0, 2, 1] false (-1, 1),
    .mk ![2, 1, 0] true (-1, 0),
    .mk ![2, 0, 1] true (0, 0),
    .mk ![1, 2, 0] true (-1, 0),
    .mk ![1, 0, 2] true (-1, 1),
    .mk ![1, 0, 2] false (0, 0),
    .mk ![1, 2, 0] false (0, 1),
    .mk ![2, 0, 1] false (-1, 1),
    .mk ![2, 1, 0] false (0, 1),
    .mk ![0, 2, 1] true (0, 0),
    .mk ![0, 1, 2] true (-1, 1)]

/-! ## Local terms -/

namespace LocalTerm

variable {V W : Type*}

/-- The conditions under which the matrix is symmetric, keeps the number of occupied sites, and is
invariant under the flip of all spins. -/
def WellFormed : LocalTerm V → Prop
  | signs S => Even S.length
  | swap a b S => a ≠ b ∧ a ∉ S ∧ b ∉ S ∧ Even S.length
  | pair a b c d => [a, b, c, d].Nodup

instance [DecidableEq V] : DecidablePred (WellFormed (V := V))
  | signs S => inferInstanceAs (Decidable (Even S.length))
  | swap a b S => inferInstanceAs (Decidable (a ≠ b ∧ a ∉ S ∧ b ∉ S ∧ Even S.length))
  | pair a b c d => inferInstanceAs (Decidable [a, b, c, d].Nodup)

end LocalTerm

/-- The mean `T_X = -(1/12) ∑ (X_i X_j + Y_i Y_j)/2` over the bonds of the cluster. -/
def averageX : Matrix ClusterConf ClusterConf ℚ :=
  (-1 / 48 : ℚ) • (clusterBonds.map fun p => (pairTerm .X p).matrix.map (Int.cast : ℤ → ℚ)).sum

/-- The mean `T_Z = -(1/12) ∑ Z_i Z_j` over the bonds of the cluster. -/
def averageZ : Matrix ClusterConf ClusterConf ℚ :=
  (-1 / 48 : ℚ) • (clusterBonds.map fun p => (pairTerm .Z p).matrix.map (Int.cast : ℤ → ℚ)).sum

/-! ## Observables with expectation zero -/

/-! ## Walks -/

/-! ## Records and the matrix of a certificate -/

namespace SegmentRecord

variable (r : SegmentRecord)

/-- The matrix of a list of local terms with coefficients. -/
def termSum {K : Type*} [Field K] (L : List (LocalTerm (Fin 12) × Coef)) (Δ σ : K) :
    Matrix ClusterConf ClusterConf K :=
  (L.map fun c => c.2.eval Δ σ • c.1.matrix.map (Int.cast : ℤ → K)).sum

/-- The sum of the commutators `[4 H_Δ, G] / 32` with their multipliers. -/
def stationarySum {K : Type*} [Field K] (Δ : K) : Matrix ClusterConf ClusterConf K :=
  ∑ n : Fin 30, (r.stationaryNull n : K) •
    ((stationaryMatrix n false).map (Int.cast : ℤ → K)
      + Δ • (stationaryMatrix n true).map (Int.cast : ℤ → K))

/-- The matrix `M_a(Δ)` as a function of the coupling `Δ` and of the scale `σ` of the cap, with
entries in any field `K` of characteristic zero. -/
def witnessAt {K : Type*} [Field K] (Δ σ : K) : Matrix ClusterConf ClusterConf K :=
  r.constant.eval Δ σ • (1 : Matrix ClusterConf ClusterConf K) + termSum r.localTerms Δ σ
    + r.stationarySum Δ

/-- **The matrix `M_a(Δ)` of the certificate at an end point `Δ` of the segment.** -/
def clusterWitness (Δ : ℚ) : Matrix ClusterConf ClusterConf ℚ := r.witnessAt Δ (capScale Δ)

/-- The line through the scales of the cap at the two ends of the segment. -/
noncomputable def secant (Δ : ℝ) : ℝ :=
  capScale r.lo + ((capScale r.hi : ℝ) - capScale r.lo) * ((Δ - r.lo) / (r.hi - r.lo))

/-- **The matrix `M_a(Δ)` for real `Δ` in the segment.** For `X` it is affine in `Δ` and does not
depend on the scale. For `Z` the factor `√(2/Δ)` is replaced by the line `secant`. -/
noncomputable def clusterWitnessReal (Δ : ℝ) : Matrix ClusterConf ClusterConf ℝ :=
  r.witnessAt Δ (r.secant Δ)

/-! ## The integer matrices -/

end SegmentRecord

namespace SegmentRecord

variable (r : SegmentRecord)

end SegmentRecord

end HoneycombXXZ
