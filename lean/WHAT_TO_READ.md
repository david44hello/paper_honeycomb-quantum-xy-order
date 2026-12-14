# Why an even Stieltjes order gives no gain

The [statement](RegistryChallenge.lean) and [proof](RegistrySolution.lean) compare one theorem, `StieltjesCap.even_order`. It strengthens the all-even assertion of [Proposition 4.2](https://doi.org/10.5281/zenodo.25153411). See lines 488 and 522–541 of the [v1.05 source](https://github.com/david44hello/paper_honeycomb-quantum-xy-order/blob/v1.05/tex/goel_honeycomb_xxz_v1.05.tex).

## From energy to polynomials

Let x ≥ 0 be the energy and set t = x². A cap of order J is a polynomial P of degree at most J in t with P(t) ≥ √t on the nonnegative ray. The paper writes its nonnegative polynomial in the **energy** variable. In Lean notation that polynomial is

```text
P(x²) − x = λ − x + α₁ x² + α₃ x⁴ + ⋯ + α_{2J−1} x^{2J}.
```

For any k ≥ 1 start from such a P with J = 2k. Lean produces a cap Q of degree below 2k with the polynomial identity

```text
P(t) = Q(t) + R(t)²,       R(t) = c ∏ᵢ (t − aᵢ).
```

The k knots aᵢ are positive in the t variable and may repeat. If the degree was already smaller, Q = P and c = 0 work. At degree exactly 2k the proof gives c > 0 and a common minimizer u > 0 of the gaps P(x²) − x and Q(x²) − x. They agree at u. The minimum can be positive.

For example, take P(t) = 1 + (t−1)/2 + (t−1)². Removing (t−1)² leaves the tangent Q(t) = (1+t)/2. Its gap at x is (x−1)²/2. Increasing both constant terms by one gives a shared minimum of one.

## How to remove a square

The paper compares against Gaussian quadrature and uses Hermite interpolation. The Lean proof instead reduces a polynomial before any moments are supplied. It keeps track of functions

```text
F(x) = P(x²) + f(x).
```

Initially f(x) = −x. After a reduction, f is a positive combination of products of reciprocals 1/(x+b) with b > 0. The proof calls that class `Kernel`.

**Locate the minimum.** For positive even degree the leading coefficient is positive because P majorizes √t on the entire ray. Mathlib's polynomial limits at infinity and the extreme value theorem give a minimum of F on the ray. It occurs at some u > 0. At zero the polynomial part changes by order x², while f decreases by x times a continuous factor strictly positive at zero. This excludes a minimum at zero.

**Divide twice.** For u > 0 the negative divided difference of −x with respect to x² is 1/(x+u). The same operation preserves the positive class. For an inverse linear factor the difference in x contributes 1/((x+b)(u+b)), and division by x+u gives the difference in x². The product rule here follows by adding and subtracting one mixed product. The formulas supply the continuous values at the knot.

Divide P twice by t−u², with second quotient S. Combining the first polynomial division with the divided difference of f gives F(x) − F(u) = (x²−u²) times a continuous function. Minimality forces that function to be nonpositive on the left and nonnegative on the right, hence zero at u. A second division now gives

```text
F(x) = F(u) + (x²−u²)² (S(x²) + g(x)).
```

The new g belongs to the positive class. The bracket is nonnegative off the knot by minimality and at the knot by continuity. This is the lemma `peel`.

**Restore the two degrees.** If the smaller problem can lose a square B(t)², then the original one can lose exactly ((t−u²)B(t))². This preserves the value at u and leaves every other value at least F(u). The recursion ends with a positive constant and a positive remainder. Subtract the square of the constant's positive square root. Restoring the degrees gives one factor per step, proving the identity in `reduceCap`.

## What the identity gives for moments

The final Lean clause quantifies over real linear functionals L on all real polynomials with L(B²) ≥ 0 for every B. The same Q gives L(Q) ≤ L(P) for all of them.

For the paper's application, **truncated data through degree 2k suffice**. For a positive energy measure μ with inverse moment at most A, the moment rule assigns L(1) = A and L(tʲ) = m_{2j−1} for 1 ≤ j ≤ 2k. It is evaluation against the image under x ↦ x² of x⁻¹ dμ plus the unused inverse-moment allowance at zero. Thus the square of R has nonnegative value. This argument uses no higher moments and requires no positive extension to all polynomials. It applies the polynomial identity directly.

Every even-order candidate therefore has a preceding odd-order candidate of no greater cost. The reverse comparison of infima follows from inclusion of the lower-degree class. The comparison does not formalize the measure representation, the explicit Kennedy–Lieb–Shastry first-order optimum, quadrature, or primal attainment.

## Supporting declarations

The [claim map](CLAIM_MAP.tsv) lists the 18 separate results in [the supporting statements](HoneycombXY/Paper/Statements.lean). Ten use custom input records and eight do not. The latter still have their ordinary hypotheses, such as the reflection inequality in the cyclic strip result. Their hypotheses matter even where the conclusion has a physical interpretation.

- [The supporting Stieltjes result](HoneycombXY/Stieltjes.lean) includes a scalar second-order inequality. Its general-order argument takes `EvenJQuadratureData`, including moment matching and top-moment slack. The compared proof imports only Mathlib.
- The other nine declarations with records concern symmetry breaking, bulk domination, infrared estimates, symmetry averaging, strip energy, contraction bounds, interval continuation, the half-line and hexagon excitation bounds. The half-line result uses both `TailCertData` and `IntervalCertBundle` and counts once. The finite star inequality alone does not establish the half-line conclusion.
- [Consistency examples](HoneycombXY/NonVacuity.lean) instantiate abstract records. The physical realization of those inputs, numerical replay archives and magnetic-order assertions are outside the comparison.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice and quotient soundness. The independent statement module has one deliberate placeholder and is excluded from proof replay. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server and private parts of the modules. The 18 proof modules yielded 1,054 requests for 1,033 distinct safe names. All were present, including the mathematical definitions of `riordan` and `AllLowerSchurPivotsPos`. Their two compiler-generated `_unsafe_rec` auxiliaries were excluded from the export.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche`, `con-ron` and bundled NanoDa. The script gives each of `con-leche` and `con-ron` the export file alone. Both report their default mode as `--verified`.

For a seventh run, pass `HoneycombXY_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed for these Lean inputs. Both versions of NanoDa reported zero type-checking errors and a separate pretty-printer error, “Unable to print axioms”. The Lean probes list the axioms directly.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
