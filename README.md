# Gaussian-dyadic unitary Fourier blocks with exact coset cancellation

Can a finite unitary approximate the Fourier transform over a prime field and still cancel every forbidden frequency **exactly**? Lean proves that it can, even when every real and imaginary coordinate of the unitary must be an integer divided by a power of two.

For each prime p and integers d ≥ 1, b ≥ 3, set N = p^d and δ = 2^(−b). The [theorem](lean/RegistryChallenge.lean) constructs one such unitary. Its distinguished N by N block has entries α φ(y·x), with magnitudes between (1−2δ)/√N and 1/√N. The phase table φ approximates the p-th roots of unity within δ² and sums to zero.

The same block works for every subspace H of the d-dimensional space over the field with p elements. With ideal uniform input and orthogonal coset labels, the joint probability of block success and output y ≠ 0 is

- **α² |H| ∑ₜ |φ(t)|² / p**, strictly positive, if y·h = 0 for all h in H,
- **zero** otherwise.

This is the finite matrix part of [Theorem 3.1 and the sampling calculation in the proof of Lemma 5.2](https://doi.org/10.5281/zenodo.25174493). The auxiliary space has no size bound. Circuit synthesis, polynomial resource bounds, subgroup recovery and the Pell algorithm are outside this comparison. The [twelve supporting declarations](lean/CLAIM_MAP.tsv) are separate.

[Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
