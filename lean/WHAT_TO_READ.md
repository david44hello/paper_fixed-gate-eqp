# How a dyadic Fourier block keeps exact zeros

The [statement](RegistryChallenge.lean) and [proof](RegistrySolution.lean) compare one theorem, `DyadicFourier.joint_block`. See [the paper](https://doi.org/10.5281/zenodo.25174493) and the [public v1.03 source](https://github.com/david44hello/paper_fixed-gate-eqp/blob/v1.03/tex/goel_fixed_gate_eqp_v1.03.tex), lines 241, 278–293 and 557–572. The result covers the finite matrix in Theorem 3.1 and an ideal specialization of the single-sample calculation in the proof of Lemma 5.2.

Fix a prime p, dimension d ≥ 1 and integer precision b ≥ 3. Set δ = 2^(−b) and N = p^d. A dyadic real is an integer divided by a power of two. Both coordinates of a Gaussian dyadic are dyadic. A matrix with such entries can approximate the roots of unity used in a Fourier transform. Two further conditions pose a problem. The relevant sums must vanish exactly, and the block must fit into an exactly unitary matrix over the same ring.

## Correct one phase

For each denominator 2^k, round both coordinates of each phase exp(2πit/p) down to multiples of 2^(−k). Subtract the sum of the rounded table from the entry at residue zero. The result φ sums to zero, and this correction introduces no division by p. Mathlib's primitive standard additive character on `ZMod p` gives the vanishing of the original sum, so the correction tends to zero. Round (1−δ)/√N down in the same way to obtain α.

For sufficiently large k, α is positive, |α√N − (1−δ)| ≤ δ², and every phase error is at most δ². The dyadic sum S = ∑ₜ |φ(t)|² tends to p and exceeds p(1−2δ²). Put M(y,x) = α φ(y·x). Each magnitude tends to (1−δ)/√N, strictly between the required bounds (1−2δ)/√N and 1/√N. Finiteness permits one k for these estimates and the following completion.

## Supply the missing Gram matrix

Character orthogonality gives M†M → sI entrywise, where s = (1−δ)². Write Q = sI − M†M. Choose a positive dyadic κ with 8Nκ < 1−s. For sufficiently large k, every entry of Q has magnitude at most κ.

The proof of `gramTile` uses each ordered pair of indices a,b, including a = b. Write z = Q(a,b). Take four rows with weights as follows.

| Row | Weight |
|---|---|
| eₐ + eᵦ | κ + Re(z)/4 |
| eₐ − eᵦ | κ − Re(z)/4 |
| eₐ + i eᵦ | κ + Im(z)/4 |
| eₐ − i eᵦ | κ − Im(z)/4 |

Every weight is nonnegative and dyadic. For a weight m/2ʲ with m a nonnegative integer, take m·2ʲ copies of the row scaled by 2^(−j). Their Gram sum is exactly the weighted outer product. No square root has to lie in the coefficient ring.

The four weighted products give 4κ at each of the two diagonal positions and add half of z at (a,b) and half its conjugate at (b,a). These contributions add even when the positions coincide. Summing over pairs gives 8Nκ I + Q by Hermitian symmetry. Supply the remaining (1−s−8Nκ)I with the same repetition trick. The resulting rows form W with W†W = I − M†M.

Stack M over W to obtain an isometry Y. The self-adjoint matrix below squares to the identity, and every entry is Gaussian dyadic.

```text
    ⎡ 0        Y†  ⎤
U = ⎣ Y    I − YY† ⎦
```

The source indices select the first column block. The destination indices select the M rows in the second row block. Both maps are injective.

## Read the joint probability

The same α, φ and U serve every hidden subspace H. For a normalized uniform input and orthogonal coset labels, `mass` is the joint probability of block success and output y. Writing the coset sum once per member repeats it |H| times, hence

```text
mass(y) = ∑ₓ |∑_{h∈H} M(y,x+h)|² / (N |H|).
```

If y does not annihilate H, translation by a suitable multiple of one witness in H shifts the dot product by any prescribed residue. Averaging over shifts gives zero by the exact phase sum. If y annihilates H, every inner sum equals |H| M(y,x). For nonzero y the dot product on the full space takes each residue N/p times. Substitution gives the same positive value **α² |H| S / p** at every such y.

The ideal calculation sets preparation and oracle success masses u = q = 1. It does not divide by the probability of block success. It includes b = 3, while the application in the paper uses b ≥ 4. It excludes y = 0 and makes no dyadicity claim for the ideal mass. The paper uses the actual preparation factor u for divisibility. The upper magnitude bound and Gaussian-dyadic completion of the entire unitary are additional matrix conclusions. The construction gives no size or time bound. Uniform gate synthesis, basis recovery and the Pell algorithm remain outside the comparison.

## Supporting library

The [claim map](CLAIM_MAP.tsv) separates twelve supporting declarations from this proof. [The linear combination calculation](FixedGateEQP/Theorems/T03_JointFourierLCU.lean) takes explicit approximation bounds, and [the coset calculation](FixedGateEQP/Theorems/T06_ElemAbelianHSP.lean) treats a given zero-sum function. The comparison develops these ideas using one translation lemma and a separate construction with no supplied approximants. It imports Mathlib alone.

The other modules cover gate arithmetic, calibration, group calculations and number-theoretic estimates. For example, t11 squares a negative-norm unit without proving fundamental-solution minimality. The t12 quotient equivalence assumes the stated range-kernel equality.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice and quotient soundness. The independent statement module has one deliberate placeholder and is excluded from proof replay. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server and private parts of the modules. All 492 requested names from the 19 proof modules were present, with no skipped declarations.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche`, `con-ron` and bundled NanoDa. The script gives each of `con-leche` and `con-ron` the export file alone. Both report their default mode as `--verified`.

For a seventh run, pass `FixedGateEQP_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed for these Lean inputs. Both versions of NanoDa reported zero type-checking errors and a separate pretty-printer error, “Unable to print axioms”. The Lean probes list the axioms directly.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
