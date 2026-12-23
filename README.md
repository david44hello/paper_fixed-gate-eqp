# Exact Fixed-Gate Quantum Polynomial-Time Algorithms Solve Pell's Equation, Solvable Black-Box Groups, and Hidden Subgroups

Author: Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Abstract

We prove that uniform polynomial-time families of exact quantum circuits over the single fixed finite gate set G_0 = {NOT, CNOT, Toffoli, H, S} (with inverses and singly controlled versions)—using no runtime rotations, no modular Fourier gate oracles, and no postselection—solve five central problems in quantum algebra and algebraic number theory with probability identically 1: (1) finite abelian and finite-index Z^n-lattice hidden subgroup problems with arbitrary binary orders and orthogonal state oracles; (2) the standard classical-output tasks on uniquely encoded finite solvable black-box groups (solvability recognition, prime polycyclic series, order, membership, coordinates, derived series, and abelian quotients) without supplied prime factors or Fourier oracles; (3) the normal hidden subgroup problem on uniquely encoded finite solvable black-box groups; (4) real-quadratic irrational period finding, Pell's equation, fundamental units, and the Principal Ideal Problem (in compact representation, with regulators to unary precision); and (5) ideal, ray, and narrow class groups, together with unit and S-unit groups, of every quadratic number field.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_fixed-gate-eqp/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000040&version=1 ). Theorem 3.1's finite Gaussian-dyadic unitary existence and Lemma 5.2's ideal coset-mass law are proved unconditionally in one compared statement (`DyadicFourier.joint_block`) using only Lean's three standard axioms: for every prime $p$, dimension $d \ge 1$, and precision $b \ge 3$, a finite Gaussian-dyadic unitary (of unrestricted auxiliary dimension) contains the approximating Fourier block of Theorem 3.1 with an exact zero-sum phase table, both entry bounds, and a dyadic squared-norm bound, and for ideal input ($u = q = 1$) and orthogonal coset labels the joint mass of block success and each nonzero output in the proof of Lemma 5.2 is positive and uniform on the annihilator of every hidden subspace and zero elsewhere. Twelve supporting library components in the same repository (outside the `lake comparator` target, checked with `nanoda` 0.4.32, no custom Lean axioms) are formalized separately under their displayed hypotheses: the gate identities of Lemma 2.1, the LCU bounds of Theorem 3.1, the calibrations of Corollary 2.2 and Lemmas 4.1, 4.2, and 5.1, the extraction step of Lemma 4.3, the coset and totient bounds of Lemmas 5.2 and 5.3, the shear and normal-form steps of Lemmas 6.1 and 6.2, the structural split and center presentation of Theorem 3 and Lemma 7.2, the unit and tent-kernel estimates of Theorem 4, and the circle-bin and exact-sequence steps of Theorem 5 and Corollary 9.1. Uniform gate synthesis, workspace/size/time bounds, subgroup and basis recovery, and the end-to-end algorithms of Theorems 1–5 and Corollary 9.1 are not formalized as stated.

## Preprints

- Zenodo Concept DOI: https://doi.org/10.5281/zenodo.25174493
- Hexagon Math: https://hexagonmath.org/2612.01916
- MathPreprints: https://mathpreprints.org/ALUAJ.EGILK
- Palomar Registry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000040&version=1

## What is in this repository

- `paper/Goel_fixed_gate_eqp_v3.pdf` — manuscript (`v3`, 39 pages).
- `paper/goel_fixed_gate_eqp_v3.tex` — standalone public LaTeX source.
- Lean 4 formalization companion: preserved on tag [`v2.01`](https://github.com/david44hello/paper_fixed-gate-eqp/tree/v2.01) (commit `f195b950`, Apache-2.0).

## Rights

- Manuscript (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 13:06:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
