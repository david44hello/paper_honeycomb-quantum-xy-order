# The Spin-1/2 Honeycomb Quantum XY Model Has Zero-Temperature Magnetic Order, Shrinking the 1989 XXZ Gap

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Paper (v3)

- **Version 3 (29 pages, dated December 20, 2026):** adds the Palomar registry link (`PALOMAR-2026-12-18-000043`); mathematics unchanged ([https://doi.org/10.5281/zenodo.25452021](https://doi.org/10.5281/zenodo.25452021)).
- **Version 2 (29 pages, dated December 17, 2026):** adds a Lean 4 formalization (see below) and corrects a sign in the proof of Theorem 2.2 ("differs from `-p(h)`"). The statements and numbering of all results are unchanged from version 1.05.
  - Zenodo (latest version): [https://doi.org/10.5281/zenodo.25153411](https://doi.org/10.5281/zenodo.25153411)
  - Hexagon: [https://hexagonmath.org/2612.01675](https://hexagonmath.org/2612.01675)
- **Version 1.05 (28 pages, dated December 13, 2026):** [https://doi.org/10.5281/zenodo.25153412](https://doi.org/10.5281/zenodo.25153412)
- Proves zero-temperature long-range Néel order and spontaneous symmetry breaking in the two-dimensional spin-1/2 antiferromagnetic quantum XY model (`Δ = 0`) on the honeycomb lattice and throughout the continuous XXZ anisotropy domain `Δ ∈ [0, 0.47] ∪ [1.3399, ∞)`, shrinking the 1989 easy-axis gap `[0, 2.55]` by nearly two-thirds, and certifies an isotropic (`Δ = 1`) ground-state energy per site of at most `-0.543039` (within `0.28%` of the QMC central estimate). Key deductions and supporting results are verified in Lean.

## Lean 4 Formalization

- Palomar registry entry: [`PALOMAR-2026-12-18-000043`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000043&version=1)
- Lean source (tag `v2.01`): [https://github.com/david44hello/paper_honeycomb-quantum-xy-order/tree/v2.01/lean](https://github.com/david44hello/paper_honeycomb-quantum-xy-order/tree/v2.01/lean)
- Only the pointwise square-subtraction reduction for even-order Stieltjes bounds was checked locally with `lake comparator` using `nanoda 0.4.32` (zero custom axioms) and registered on Palomar. Eighteen supporting algebraic and conditional deduction results are formalized separately in the companion library at tag `v2.01`. The scope is described in `lean/README.md` and `lean/CLAIM_MAP.tsv` at that tag.

## Mandatory Four-File Exact-Arithmetic Archival Supplement (345.8 MB / 329.8 MiB)

All four verification archives backing the computer-assisted certificates in Sections 4–7 and Appendix B are permanently archived together on Zenodo:

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `honeycomb-xxz-lro-replay-v1.tar.gz` | `12,696,890` | `c3fb2cbde7915ce32c4ea557e58e2322fe77b38e4d4c0d857c9599735b3d105f` |
| `honeycomb-strip-X512-v1.tar` | `41,205,760` | `086f3e7baffd58e94285c667f89eb8942c2181fd286cbea4aa154999ffb53e5e` |
| `honeycomb-strip-Z1024-v1.tar` | `61,880,320` | `396488da1ebab943d2d83e088b1606ffc7a05a62ad378271a57fa5173c27eda5` |
| `honeycomb-isotropic-2048-v1.npz` | `230,042,073` | `45697bbd5bb3d0adf6ec782ec05131e0dd0bd96faf3b495c636f67ded212b5f4` |

See Appendix B of the paper for deterministic single-core replay commands covering the core bundle, both raw strip-MPS tensor replays (`X512`, `Z1024`), the 41-RDM isotropic `χ = 2048` check, and the optional `--bootstrap` diagnostic rebuild.

## What is in this repository

- `paper/` — frozen PDF of the paper: `goel_honeycomb_xxz_v3.pdf` (version 3, MD5 `912744425037f1dbfbf8598c2db9e627`) and `goel_honeycomb_xxz_v1.05.pdf` (version 1.05, MD5 `3e44015ea7e5dd89d79aa3502a11afaf`).
- `tex/` — single-file public LaTeX source: `goel_honeycomb_xxz_v3.tex` (MD5 `00959880ee6b67fa2ec25e6bfa6c593f`) and `goel_honeycomb_xxz_v1.05.tex` (MD5 `58b10bc92a46f26db712d3e9e45ce020`), with all three vector figures inlined.
- `SHA256SUMS` — SHA-256 checksums for all tracked repository files.
- The Lean 4 formalization lives at tag `v2.01` (see above).

## Rights

- `paper/` and `tex/`: Copyright © Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization at tag `v2.01` is licensed under the Apache License 2.0 (see `LICENSE` at that tag).
