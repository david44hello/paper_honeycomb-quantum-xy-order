<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-18-000043](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000043&version=2).**

The formalized main theorems are proved, given named external computer checks (inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_honeycomb-quantum-xy-order/
<!-- LIVE-LINKS-END -->

# The Spin-1/2 Honeycomb Quantum XY Model Has Zero-Temperature Magnetic Order, Shrinking the 1989 XXZ Gap

Lean 4 proofs of the main theorems of the [paper](https://doi.org/10.5281/zenodo.25153411): Theorems 2.2, 3.1, 4.1, 5.1, 6.1 and 6.2, Proposition 4.2 and the step from order to symmetry breaking, about the spin-1/2 XXZ model on the infinite honeycomb lattice.

Theorems 6.1 and 6.2(1) and the bound at the isotropic point have named computer checks as hypotheses: exact circuit energies, rational enclosures of integrals over the Brillouin zone, positive pivots of explicit integer matrices, and the integer output of strip states. At the points Δ = 0 and Δ = 2 these are statements about given numbers. For the segments and the strip states they say that data with the stated results exist, and these data are public. Public programs (doi 10.5281/zenodo.25349143) have checked them, and Lean does not repeat these computations. The other compared theorems have no such hypothesis. The [guide](WHAT_TO_READ.md) lists every check with its program and its file.

| File | Content |
| --- | --- |
| [RegistryChallenge.lean](RegistryChallenge.lean) | all definitions and the 15 compared theorems, with open proofs. The 15 short lemmas between the definitions are used inside definitions |
| [HoneycombXXZ/Main.lean](HoneycombXXZ/Main.lean) | the theorems with their proofs |
| [HoneycombXXZ](HoneycombXXZ) | the library |
| [HoneycombXY](HoneycombXY) | the library of the earlier version. 7 of its results that the new theorems do not contain are in the claim map |
| [CLAIM_MAP.tsv](CLAIM_MAP.tsv) | places in the paper and Lean names |

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads the pinned Mathlib. The last line is

```text
PASS Build, source scan and mapped declaration audit.
```

`lake comparator` compares the proofs with the statements.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
