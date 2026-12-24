# What to read

This guide explains what the Lean files prove about *The Spin-1/2 Honeycomb Quantum XY Model Has Zero-Temperature Magnetic Order, Shrinking the 1989 XXZ Gap* and where to look.

## The short version

1. `RegistryChallenge.lean` has all definitions and the compared theorems with open proofs. It imports Mathlib only.
2. The library has the same definitions in `HoneycombXXZ/Definitions.lean` and the theorems with their proofs in `HoneycombXXZ/Main.lean`.
3. Theorems 2.2, 3.1, 4.1, 5.1 and 6.2(2), Proposition 4.2 and the statement on symmetry breaking are proved without any computer check. Theorems 6.1 and 6.2(1) and the energy bound at the isotropic point have named computer checks as hypotheses. Public programs have checked them. Lean does not repeat these computations.

To trust the result, read `RegistryChallenge.lean` and the table of the checks below. Lean checks the rest.

## The definitions

- **Spins.** `Op V` are the complex matrices on the configurations of the sites V, `embed f A` lets A act on the sites f(w), and `spin a u` is the operator $S^a=\sigma^a/2$ at the site u. `groundEnergy M` is the smallest real part of $\langle v,Mv\rangle$ over unit vectors v, for a nonempty index set.
- **The lattice.** A site is a cell $(i,j)\in\mathbb Z^2$ with a sublattice. $A(c)$ is bonded to $B(c+\mathrm{step}\,\alpha)$ for $\alpha=0,1,2$. `openHamiltonian` is the Hamiltonian on a finite set of cells, with a real site field h as in the paper. `PeriodicDomain` is a lattice of periods with a finite cell, and `hamiltonian` its periodic Hamiltonian $H_\Delta$.
- **The energy per site.** `IsEnergyDensity Δ a h e` says that the ground-state energies per site of finite pieces, made of whole unit cells, converge to e along every Følner sequence. `IsGroundEnergyDensity Δ ε₀` is the case h = 0.
- **States.** `LocalAlgebra` is the algebra of all local observables of the infinite lattice, a `State` a positive normalized functional on it. `IsPeriodicLimit Δ ω` says that ω is a limit of the normalized ground-state projections of periodic domains whose cells form a Følner sequence. These are the states of the paper. `exists_periodicLimit` proves that there is one for every Δ. `IsGroundState Δ ω` says that $\omega(A^*[H_\Delta,A])\ge0$ for every local A.
- **The order parameter.** `IsOrderParameter ω a m` says that $|B_R|^{-2}\,\omega((\sum_{u\in B_R}\tau_u)^2)\to m$ on the graph balls. This is $m_a^2(\omega)$.
- **The GNS space.** `GNS ω` is the Hilbert space of ω, `gnsHamiltonian ω Δ` the operator whose graph is the closure of the pairs $(A\Omega,[H_\Delta,A]\Omega)$. For periodic-limit ground states Theorem 3.1(2) proves that this closure is the graph of an operator. `IsSpectralMeasure` and `IsJointSpectralMeasure` describe spectral measures through the resolvent.
- **Strips.** `StripData W` are the tensors, reset vectors, reference states and the gate of a strip state. `referenceEnergy` is the value $e_a^{\rm ref,exact}$ of the paper, `transferDefect` the sum of the channel defects.

## The theorems and their conditions

Theorems 2.2, 3.1 and 4.1(2) and the symmetry breaking hold for Δ ≥ 0 and an ordering component with coupling g > 0. The coupling is g = 1 for the component X and g = Δ for Z. Theorems 3.1, 4.1(2), 6.1 and 6.2 and the symmetry breaking start from a periodic-limit ground state.

| Paper | Lean | Conditions to know |
| --- | --- | --- |
| Theorem 2.2 | `theorem_2_2` | Δ ≥ 0, coupling g > 0, h periodic in both directions. The energies exist along every Følner sequence of finite sets of whole unit cells |
| Theorem 3.1(1) | `theorem_3_1_1` | fields h of finite support, all local B |
| Theorem 3.1(2) | `theorem_3_1_2` | The GNS Hamiltonian is self-adjoint. For every field h of finite support, $F\Omega$ has exactly one spectral measure, without atom at 0, and $\int E^{-1}d\mu_F\le\kappa/(2g)$ |
| Theorem 3.1(3) | `theorem_3_1_3` | The joint measure exists. The inequality holds for all vectors c and all Borel sets of momenta |
| Theorem 4.1(1) | `theorem_4_1_1`, `theorem_4_1_1_saturation` | all $\xi_1,\xi_2>0$, finite measures on [0, ∞) with finite inverse and fifth moments, and the two-atom measure that saturates the bound |
| Theorem 4.1(2) | `theorem_4_1_2` | The order parameter exists, the static structure factor is an atom at k = 0 plus an integrable part, with the caps of first and third order at almost every k. The weights are Hermitian and band-diagonal, with real, absolutely summable entries and $w_+(0)=1$, and the bounds $c_s$ of the bands have integrable $\{w_s\}_+c_s$ |
| Proposition 4.2 | `StieltjesCap.even_order` | all even orders 2k with k ≥ 1 |
| Theorem 5.1 | `theorem_5_1` | even width W ≥ 6, even patch length L ≥ 10, the energy bound for Δ ≥ 0, the affine ceilings for 0 ≤ Δ ≤ 1 and for Δ ≥ 1, the rotation inequality for 0 ≤ Δ < 1, and for δ > 0 the real patch length that minimizes the isotropic bound |
| Abstract, Table 1 | `isotropic_energy` | $\epsilon_0(1)\le-0.543039$, given one named check |
| Theorem 6.1 | `theorem_6_1` | given the named checks `IntervalChecks` |
| Theorem 6.2(1) | `theorem_6_2_1` | given two named checks |
| Theorem 6.2(2) | `theorem_6_2_2` | Δ ≥ 11/4, no check. The bound $I_{BZ}<31/20$ is proved. The integral converges, its integrand grows only like $1/\lvert k\rvert$ at k = 0 (`integrable_constantCap` in `ConstantCap.lean`) |
| Section 1.1 | `symmetry_breaking` | If m > 0, there are two ground states of the infinite lattice with the staggered magnetizations ± 2m/(1+m) at every site |

Theorem 2.2 is stated for fields that are periodic in both directions and for Følner sequences of finite sets of whole unit cells. For arbitrary growing volumes, for example thin strips, the limit need not be the same.

## The named computer checks

The checks at the points Δ = 0 and Δ = 2 are statements about given numbers. For the segments and the strip states they say that data with the stated results exist. The programs and the data are public: doi [10.5281/zenodo.25349143](https://doi.org/10.5281/zenodo.25349143).

| Name in Lean | What it says | Program in `honeycomb-xxz-lro-replay-v1.tar.gz` |
| --- | --- | --- |
| `CircuitCheck` | The exact rational energy of a finite-depth circuit of two-spin gates | `points/transport.py`, `wide/gate.py`, `lines/longgate.py` |
| `CapData.PlaneCheck`, `CapData.AxisCheck` | Two or three integrals over the Brillouin zone lie in rational intervals | `points/wedge.py`, `wide/bounds.py`, `lines/quadrature.py` |
| `SegmentRecord.PivotCheck` | Explicit integer matrices, built in Lean from the rational coefficients, pass an elimination with positive pivots | `lines/checkwide.py`, `lines/pivot.cpp` |
| `StripCheck` | There are integer tensors for which the exact integer program, with its rounding, gives the printed energies, and defects and a gate residual of at most the printed bounds | `lines/verifystrip.py`, `rdms.py`, `seamverify.py`, `axisstrip.py` |

- `SegmentCheck` and `StripCheck` say "there is a record" and "there are tensors". The ten records are written out in `HoneycombXXZ/ClusterData.lean`. The tensors are in three public files. Their entries are rounded to multiples of $2^{-58}$. On odd sites the pair $(B_0,B_1)$ is replaced by $(B_1,-B_0)$. The weights are the rounded squares of the Schmidt values, the largest one adjusted so that the sum is $2^{58}$.

| File | SHA-256 | Used in |
| --- | --- | --- |
| `honeycomb-xxz-lro-replay-v1.tar.gz` | `c3fb2cbde7915ce32c4ea557e58e2322fe77b38e4d4c0d857c9599735b3d105f` | all checks |
| `honeycomb-strip-X512-v1.tar` | `086f3e7baffd58e94285c667f89eb8942c2181fd286cbea4aa154999ffb53e5e` | `PlaneStripCheck`, for Δ from 0.4105 to 0.47 |
| `honeycomb-strip-Z1024-v1.tar` | `396488da1ebab943d2d83e088b1606ffc7a05a62ad378271a57fa5173c27eda5` | `AxisStripCheck`, for Δ from 1.3399 to 1.3655 |
| `honeycomb-isotropic-2048-v1.npz` | `45697bbd5bb3d0adf6ec782ec05131e0dd0bd96faf3b495c636f67ded212b5f4` | `IsotropicStripCheck` |

- **What Lean proves about them:** a circuit or a strip state gives an upper bound of the ground-state energy, the intervals of the integrals give the cap, positive pivots at both ends give a positive matrix on the whole segment, and the integer output of a strip gives the energy line (Lemma 5.2 for width W = 10). The six-site matrices for Δ = 0 and Δ = 2 are proved positive in Lean, without a check.
- `SegmentRecord.capScale` is $\sqrt{2/\Delta}$, rounded up. Only the component Z uses it. For the component X all coefficients at this scale are 0, so its value at Δ = 0 has no effect.
- `HoneycombXXZ/Consistency.lean` proves one small instance for each kind of check.

## How the proofs go

1. **Theorem 2.2** (`GaussianDomination.lean`). Reflection positivity is proved for matrices at zero temperature (`ReflectionPositivity.lean`), without exponentials. Bond reflections (`BondReflection.lean`) and words of strips (`Strips.lean`, `StripInequality.lean`) give the inequality on tori, `EnergyLimit.lean` the limit for all Følner sequences.
2. **Theorem 3.1** (`Kraus.lean`, `JointMeasure*.lean`). The random local probes are averaged over all signs (`KrausSum.lean`). The Hamiltonian is self-adjoint because the moments of its vectors grow slowly (`MomentMeasure.lean`, `ClosedOperator.lean`). The joint measure comes from the Cayley transform and the two translations.
3. **Theorem 4.1** (`StieltjesCap.lean`, `SumRule*.lean`). The measure is split into its fibres over the momenta, so part (1) applies at almost every k.
4. **Lemma 3.2, the parts that the theorems use** (`PointSymmetry.lean`, `SymmetricState.lean`). The average over the twelve point symmetries is a state with all lattice symmetries and the same order parameter. Of the spin symmetry the library proves reality (complex conjugation) and the invariance under a quarter turn of the spins about the third axis.
5. **Theorem 5.1, and Lemma 5.2 for width W = 10** (`StripState*.lean`, `StripRounding*.lean`). A product of patches, seam gates and a rotation give a state of the infinite lattice, and `VariationalState.lean` its energy bound.
6. **Theorem 6.1** (`SegmentOrder*.lean`, `Cluster*.lean`, `PointOrder.lean`, `IntervalOrder.lean`). The expectation value of the positive cluster matrix bounds the order parameter from below.
7. **Theorem 6.2** (`PointInterval.lean`, `HalfLine.lean`). Part (1) uses the six-site matrix at Δ = 2, part (2) the star bound of the energy and a grid for the integral.

8. **Symmetry breaking** (`SymmetryBreaking*.lean`). The means of the staggered spins over balls, applied to the vector Ω, converge to a vector of energy zero. Its sum and its difference with Ω give the two states.

The folder `HoneycombXY` is the library of the earlier version. `CLAIM_MAP.tsv` lists seven of its results after the compared theorems, those that the new theorems do not contain. One of its proofs, the inequality for cyclic words of strips, is used here.

## What is not covered

- **Lemmas 3.2 and 5.2** as separate statements. The library proves the parts that the theorems use, for Lemma 5.2 with width W = 10.
- **Section 4:** Proposition 4.3 is in the earlier library as a statement on Laurent polynomials.
- **Tables 1 and 2:** the numbers that no theorem above names.
- **Section 7:** the bounds at the isotropic point from the bootstrap (Propositions 7.1 and 7.2), beyond the supporting results of the earlier library.
- **Numerical comparisons** with quantum Monte Carlo and the figures.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
