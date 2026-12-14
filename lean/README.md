# Removing even orders from Stieltjes bounds by subtracting a single square

[Proposition 4.2](https://doi.org/10.5281/zenodo.25153411) concerns upper bounds on a spectral mass. The [one compared theorem](RegistryChallenge.lean) proves the reduction at every even order. For an integer k ≥ 1, any polynomial of degree at most 2k that majorizes √t for t ≥ 0 admits a majorant of degree below 2k by subtracting one square. All k knots can be chosen positive. At full degree the gaps share a positive minimizer, and the square is nonzero. The same reduction works for all linear functionals nonnegative on squares.

The [proof](RegistrySolution.lean) imports only Mathlib. The [guide](WHAT_TO_READ.md) explains why truncated moment data suffice and separates the [18 supporting declarations](CLAIM_MAP.tsv), ten of which use custom input records. The other eight may still have explicit hypotheses. The comparison excludes physical magnetic order and numerical interval certification.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder. The solution and supporting library have none. The command checks axiom dependencies for 19 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
