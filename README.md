# The Spin-1/2 Honeycomb Quantum XY Model Has Zero-Temperature Magnetic Order, Shrinking the 1989 XXZ Gap

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/MGPEQ.VWYDH  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25452021  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25153411  
**Hexagon Math:** https://hexagonmath.org/2612.01675

## Abstract

We prove zero-temperature long-range Néel order—and hence spontaneous symmetry breaking—in the two-dimensional spin-1/2 antiferromagnetic quantum XY model on the honeycomb lattice and throughout the continuous XXZ anisotropy domain Δ ∈ [0, 0.47] ∪ [1.3399, ∞). This gives the first rigorous proof for the spin-1/2 honeycomb quantum XY model (Δ = 0) and lowers the 1989 easy-axis threshold of Ozeki, Nishimori, and Tomita (Δ > 2.55) to Δ ≥ 1.3399 in a self-contained proof. At the isotropic Heisenberg point (Δ = 1), outside this domain, we certify a thermodynamic ground-state energy per site of at most −0.543039, within 0.28% of the quantum Monte Carlo central estimate. Our proof fuses per-direction reflection positivity, random local Kraus probes, certified strip matrix-product-state seam circuits, and exact-arithmetic twelve-site cluster witnesses; we also prove an all-order parity no-go theorem for Stieltjes moment caps, classify band-diagonal honeycomb momentum weights, and diagnose what keeps this method from the isotropic point.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_honeycomb-quantum-xy-order/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). 12 of 15 checked statements are proved unconditionally (Theorems 2.2, 3.1, 4.1 and 5.1, Theorem 6.2(2), the reduction of even orders in Proposition 4.2, and, for Section 1.1, the existence of the states ω and, whenever m_a²(ω) > 0, of two ground states with opposite staggered magnetizations), and 3 (Theorem 6.1, Theorem 6.2(1), and the bound ε₀(1) ≤ −0.543039) are proved from the finite results of the computer checks of this paper (exact energies of the circuits, enclosures of integrals over the Brillouin zone, positive pivots of the integer matrices, and the integer output of three strip states), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). For these two ground states, Lean states the magnetization at every site, not the translation invariance. The parts of Lemmas 3.2 and 5.2 that the theorems use (for Lemma 5.2, width W = 10) are proved inside other proofs, not as checked statements. The check also compares 15 short lemmas that the definitions use. Remark 2.1 and Propositions 4.3, 7.1 and 7.2 are covered only in part, by supporting results outside this check (for Proposition 7.2, the bounds of Table 5 are taken as inputs). The remark that W ≥ 4 suffices in Theorem 5.1, the other numbers of Tables 1 and 2, the dual bounds at Δ = 1, and the comparison with Monte Carlo data are not formalized.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000043&version=2

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_honeycomb-quantum-xy-order/

## Contents

- `paper/goel_honeycomb_xxz_v4.pdf`: the paper (v4, 29 pages).
- `paper/goel_honeycomb_xxz_v4.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- The programs and data of the computer checks (Sections 4 to 7, Appendix B): `honeycomb-xxz-lro-replay-v1.tar.gz`, `honeycomb-strip-X512-v1.tar`, `honeycomb-strip-Z1024-v1.tar` and `honeycomb-isotropic-2048-v1.npz`, on Zenodo with version 2 (https://doi.org/10.5281/zenodo.25349143). The appendix of the paper says how to run them and gives their checksums.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:06:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981388** (`2026-12-24 04:19:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
