# Exact Fixed-Gate Quantum Polynomial-Time Algorithms Solve Pell's Equation, Solvable Black-Box Groups, and Hidden Subgroups

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 13, 2026; This version: December 17, 2026)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25174493](https://doi.org/10.5281/zenodo.25174493) ([v2: 10.5281/zenodo.25345592](https://doi.org/10.5281/zenodo.25345592)) | [Hexagon 2612.01916](https://hexagonmath.org/2612.01916)

## Summary

We prove that uniform polynomial-time families of exact quantum circuits over the single fixed finite gate set G_0 = {NOT, CNOT, Toffoli, H, S} (with inverses and singly controlled versions)—using no runtime rotations, no modular Fourier gate oracles, and no postselection—solve five central problems in quantum algebra and algebraic number theory with probability identically 1: (1) finite abelian and finite-index Z^n-lattice hidden subgroup problems with arbitrary binary orders and orthogonal state oracles; (2) the standard classical-output tasks on uniquely encoded finite solvable black-box groups (solvability recognition, prime polycyclic series, order, membership, coordinates, derived series, and abelian quotients) without supplied prime factors or Fourier oracles; (3) the normal hidden subgroup problem on uniquely encoded finite solvable black-box groups; (4) real-quadratic irrational period finding, Pell's equation, fundamental units, and the Principal Ideal Problem (in compact representation, with regulators to unary precision); and (5) ideal, ray, and narrow class groups, together with unit and S-unit groups, of every quadratic number field. Elementary steps of the proofs are verified in Lean.

## Repository Contents

- `paper/Goel_fixed_gate_eqp_v2.pdf` — Manuscript (`v2`, 39 pages; MD5 `b6c95feea2becf6773c1fb0d8cba6a9a`)
- `paper/goel_fixed_gate_eqp_v2.tex` — Public LaTeX source (MD5 `0705f8d0d33a77fb54a8e4ddbdb84393`)
- `CITATION.cff` — Machine-readable citation metadata
- `SHA256SUMS` — SHA-256 checksums for tracked files on `main`

## Formal Verification Companion

Elementary steps of the proofs are formalized in Lean 4 at the tagged companion [`tree/v2.01/lean`](https://github.com/david44hello/paper_fixed-gate-eqp/tree/v2.01/lean) (Apache-2.0).

## Rights

- Manuscript (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).
