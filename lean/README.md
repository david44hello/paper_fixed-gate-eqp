# Gaussian-dyadic unitary Fourier blocks with exact coset cancellation

Lean proves [one theorem](RegistryChallenge.lean) about the finite matrix in [Theorem 3.1 and the proof of Lemma 5.2](https://doi.org/10.5281/zenodo.25174493). For every prime p and integers d ≥ 1, b ≥ 3, one finite Gaussian-dyadic unitary contains an approximate Fourier block with exact zero phase sum. For every hidden subspace H, ideal uniform input and orthogonal coset labels give the same positive joint mass for block success and each nonzero frequency annihilating H. Every other nonzero frequency has mass zero.

The [solution](RegistrySolution.lean) imports only Mathlib. There is no size bound on the auxiliary space. Efficient gate synthesis, subgroup recovery and the Pell algorithm are outside the comparison. The [proof guide](WHAT_TO_READ.md) explains the construction and distinguishes the [twelve supporting declarations](CLAIM_MAP.tsv).

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder. The solution and supporting library have none. The command checks axiom dependencies for 13 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
