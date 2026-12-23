# The Spin-1/2 Honeycomb Quantum XY Model Has Zero-Temperature Magnetic Order, Shrinking the 1989 XXZ Gap

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25153411](https://doi.org/10.5281/zenodo.25153411)).

The model is the antiferromagnetic spin-1/2 XXZ model $`H_\Delta=\sum_{\langle u,v\rangle}(X_uX_v+Y_uY_v+\Delta Z_uZ_v)`$ on the infinite honeycomb lattice. The paper proves that its periodic-limit ground states have long-range Néel order for $`\Delta\in[0,0.47]`$ (spins ordered in the easy plane) and for $`\Delta\ge1.3399`$ (along the easy axis). The point $`\Delta=0`$ is the quantum XY model.

## What is compared

[`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) has all definitions and the theorems. It imports Mathlib only. The library in `lean/HoneycombXXZ/` proves them.

| Paper | Lean | Result | Named computer checks |
| --- | --- | --- | --- |
| Theorem 2.2 | `theorem_2_2` | Bulk Gaussian domination. For Δ ≥ 0, an ordering component with coupling g > 0 and every real site field h that is periodic in both directions, the ground-state energies per site e₀(h) and e₀(0) exist along every Følner sequence of finite sets of whole unit cells, and e₀(h) ≥ e₀(0). | none |
| Theorem 3.1(1) | `theorem_3_1_1` | For Δ ≥ 0 and an ordering component with coupling g > 0: the local variational inequality for every periodic-limit ground state ω, every field h of finite support and every local observable B, and &#124;ω(FB)&#124;² ≤ κ/(2g) ω(B*[H,B]) with F = (τ,Kh), κ = (h,Kh). | none |
| Theorem 3.1(2) | `theorem_3_1_2` | For Δ ≥ 0, an ordering component with coupling g > 0, every periodic-limit ground state and every field h of finite support: the GNS Hamiltonian is self-adjoint, the vector FΩ has exactly one spectral measure, it has no atom at 0, and its inverse moment is at most κ/(2g). | none |
| Theorem 3.1(3) | `theorem_3_1_3` | For Δ ≥ 0, an ordering component with coupling g > 0 and every periodic-limit ground state: the joint momentum-energy spectral measure of the staggered spins exists, and the two-band infrared bound holds as an inequality of positive matrix measures on the whole Brillouin zone. | none |
| Theorem 4.1(1) | `theorem_4_1_1` | For all ξ₁, ξ₂ > 0: the third-order Stieltjes factorization with all coefficients, and the bound of the mass of a finite positive measure on [0, ∞) with finite inverse and fifth moments by its inverse moment and its first, third and fifth moments. | none |
| Theorem 4.1(1), saturation | `theorem_4_1_1_saturation` | For A > 0, m₁, m₃, m₅ ≥ 0 and positive discriminants the stated choice of the two nodes gives the value (m₁ + A p)/σ, and a measure with two atoms attains it. | none |
| Theorem 4.1(2) | `theorem_4_1_2` | For Δ ≥ 0, an ordering component with coupling g > 0 and every periodic-limit ground state: the squared order parameter exists. The static structure factor is an atom at k = 0 plus an integrable part, whose bands obey the caps of first and third order at almost every k. For Hermitian band-diagonal weights with real, absolutely summable entries and w₊(0) = 1, and bounds c_s of the bands with integrable {w_s}₊ c_s, this bounds the order parameter from below. | none |
| Proposition 4.2 | `StieltjesCap.even_order` | A polynomial cap of degree at most 2k, k ≥ 1, is a cap of degree below 2k plus one square, so an even order never improves the bound. The knots are positive, and at full degree the two gaps have a common positive minimizer. | none |
| Theorem 5.1 | `theorem_5_1` | The energy bound of a strip state of even width W ≥ 6 for every Δ ≥ 0 and every even patch length L ≥ 10, its affine ceilings for 0 ≤ Δ ≤ 1 and for Δ ≥ 1, the rotation inequality ε₀(Δ) ≤ (1+Δ)/2 ε₀(2/(1+Δ)) for 0 ≤ Δ < 1, and for δ > 0 the real patch length that minimizes the isotropic bound. | none |
| Abstract and Table 1, Δ = 1 | `isotropic_energy` | ε₀(1) ≤ -0.543039. | IsotropicStripCheck |
| Theorem 6.1 | `theorem_6_1` | Every periodic-limit ground state has long-range order: for the component X at Δ = 0 with m² > 1/100 and on [0, 47/100], for the component Z at Δ = 2 with m² > 1/25 and on [13399/10000, 2], with the printed bounds on each interval. | IntervalChecks (CircuitCheck, PlaneCheck, AxisCheck, PivotCheck, StripCheck) |
| Theorem 6.2(1) | `theorem_6_2_1` | m_Z² > 81/50000 for every periodic-limit ground state and every Δ in [2, 11/4]. | CircuitCheck, AxisPointCheck |
| Theorem 6.2(2) | `theorem_6_2_2` | I_BZ < 31/20, and m_Z² ≥ 1/4 - I_BZ/√(24(Δ-1)) > 0.0108 for every periodic-limit ground state and every Δ ≥ 11/4. | none |
| Section 1.1, symmetry breaking | `symmetry_breaking` | For Δ ≥ 0 and an ordering component with coupling g > 0: if the squared order parameter m of a periodic-limit ground state is positive, there are two infinite-volume ground states with the staggered magnetizations 2m/(1+m) and -2m/(1+m) at every site. | none |
| Section 1.1, states | `exists_periodicLimit` | Periodic-limit ground states exist for every Δ. | none |

**Named computer checks.** Theorems 6.1 and 6.2(1) and the bound at the isotropic point have named computer checks as hypotheses: exact circuit energies, rational enclosures of integrals over the Brillouin zone, positive pivots of explicit integer matrices, and the integer output of strip states. At the points Δ = 0 and Δ = 2 these are statements about given numbers. For the segments and the strip states they say that data with the stated results exist, and these data are public. Public programs (doi 10.5281/zenodo.25349143) have checked them, and Lean does not repeat these computations. The [guide](lean/WHAT_TO_READ.md) lists each check with its program, its data file and the SHA-256 of the file.

**What Lean proves about these data:** that a circuit or a strip state bounds the ground-state energy from above, that the integrals give the bound of the structure factor, that positive pivots at both ends of a segment give a positive matrix on the whole segment, and that all this together gives the order.

The other theorems have no hypothesis beyond their own conditions.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
