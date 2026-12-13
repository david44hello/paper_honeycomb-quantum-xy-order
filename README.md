# The Spin-1/2 Honeycomb Quantum XY Model Has Zero-Temperature Magnetic Order, Shrinking the 1989 XXZ Gap

Author: Dave Goel

## Paper (v1.05)

- **Standalone focused paper (`v1.05`, 28 pages, 3 figures, 6 tables, dated December 13, 2026):**
  - Zenodo (v1.05, paper PDF + all four mandatory archival files, 345.8 MB): https://doi.org/10.5281/zenodo.25153412 (Concept DOI: https://doi.org/10.5281/zenodo.25153411)
  - Hexagon: https://hexagonmath.org/2612.01675
  - Proves zero-temperature long-range Néel order and spontaneous symmetry breaking in the two-dimensional spin-$1/2$ antiferromagnetic quantum XY model ($\Delta = 0$) on the honeycomb lattice and throughout the continuous XXZ anisotropy domain $\Delta \in [0, 0.47] \cup [1.3399, \infty)$, shrinking the 1989 easy-axis gap $[0, 2.55]$ by nearly two-thirds, and certifies an isotropic ($\Delta = 1$) ground-state energy per site of at most $-0.543039$ (within $0.28\%$ of the QMC central estimate).

## Mandatory Four-File Exact-Arithmetic Archival Supplement (345.8 MB / 329.8 MiB)

All four verification archives backing the computer-assisted certificates in Sections 4–7 and Appendix B are permanently archived together on Zenodo:

| File | Size (bytes) | SHA-256 |
| --- | ---: | --- |
| `honeycomb-xxz-lro-replay-v1.tar.gz` | `12,696,890` | `c3fb2cbde7915ce32c4ea557e58e2322fe77b38e4d4c0d857c9599735b3d105f` |
| `honeycomb-strip-X512-v1.tar` | `41,205,760` | `086f3e7baffd58e94285c667f89eb8942c2181fd286cbea4aa154999ffb53e5e` |
| `honeycomb-strip-Z1024-v1.tar` | `61,880,320` | `396488da1ebab943d2d83e088b1606ffc7a05a62ad378271a57fa5173c27eda5` |
| `honeycomb-isotropic-2048-v1.npz` | `230,042,073` | `45697bbd5bb3d0adf6ec782ec05131e0dd0bd96faf3b495c636f67ded212b5f4` |

See Appendix B of the paper for deterministic single-core replay commands covering the core bundle, both raw strip-MPS tensor replays (`X512`, `Z1024`), the 41-RDM isotropic $\chi = 2048$ check, and the optional `--bootstrap` diagnostic rebuild.

## What is in this repository

- `paper/` — frozen PDF of the paper (`goel_honeycomb_xxz_v1.05.pdf`, MD5 `3e44015ea7e5dd89d79aa3502a11afaf`).
- `tex/` — single-file public LaTeX source (`goel_honeycomb_xxz_v1.05.tex`, MD5 `58b10bc92a46f26db712d3e9e45ce020`, with all three vector figures inlined).

## Rights

- `paper/` and `tex/`: All rights reserved. (Version 1 contains no Lean formalization yet; Lean 4 formalization enters with version 2.)
