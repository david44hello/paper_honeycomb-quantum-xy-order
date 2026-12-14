# Removing even orders from Stieltjes bounds by subtracting a single square

An extra moment might seem to give a better upper bound. For the Stieltjes bounds in [Proposition 4.2](https://doi.org/10.5281/zenodo.25153411), the step from odd order to even order never helps. Lean proves this by reducing **each polynomial separately**, before choosing any moment data.

Take an integer k ≥ 1 and a real polynomial P of degree at most 2k with P(t) ≥ √t for every t ≥ 0. There is a polynomial Q of degree below 2k such that

```text
√t ≤ Q(t) ≤ P(t)       for every t ≥ 0,
P − Q = R²,            R(t) = c (t − a₁) ⋯ (t − aₖ).
```

Here c ≥ 0 and every knot aᵢ is positive. Repeated knots are allowed. At full degree c > 0 and both gaps above √t reach the same minimum at a common positive point. The same Q works for every real linear functional nonnegative on squares.

[Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide and moment interpretation](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

Only this polynomial reduction is compared. The [18 supporting results](lean/CLAIM_MAP.tsv) include ten that use custom input records and eight without such records. The comparison excludes the magnetic-order conclusions and numerical interval certificates of the honeycomb paper.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
