-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Core Definitions: Elementary Fixed-Gate Matrices, Grover Reflection, and Flagged Uniform Mass

Defines the concrete `2 × 2` unitary matrices `H_gate`, `S_gate`, `G_red` over `ℂ`, the
Gaussian-integer reduction constants `gaussI` and `gaussOnePlusI`, the flagged uniform
superposition success mass, the finite-dimensional one-step Grover reflection operator, and the
SWAP-test trial probability used in `§§2, 4, 5.1` and Appendix A.
-/

@[expose] public section

namespace FixedGateEQP

open scoped BigOperators

/-- Complex phase `e(z) = exp(2πi z)`. -/
noncomputable def ePhase (z : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))

/-- Single-qubit Hadamard gate `H = (1 / √2) [[1, 1], [1, -1]]`. -/
noncomputable def H_gate : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of ![![1, 1], ![1, -1]]

/-- Single-qubit phase gate `S = diag(1, i)`. -/
def S_gate : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, Complex.I]]

/-- Two-level Gaussian-dyadic reduction gate `G_red = e(-1/8) H`. -/
noncomputable def G_red : Matrix (Fin 2) (Fin 2) ℂ :=
  ePhase (-1 / 8) • H_gate

/-- The imaginary unit `i` in `ℤ[i]`. -/
def gaussI : GaussianInt := ⟨0, 1⟩

/-- The Gaussian prime `1 + i` in `ℤ[i]`. -/
def gaussOnePlusI : GaussianInt := ⟨1, 1⟩

/-- Exact success mass `u = 1 - (1 - N / 2^w)^b` of the flagged uniform superposition on `{0, ..., N-1}`. -/
noncomputable def flaggedUniformMass (N w b : ℕ) : ℝ :=
  1 - (1 - (N : ℝ) / (2 : ℝ) ^ w) ^ b

/-- Exact rational form of the flagged uniform superposition mass. -/
def flaggedUniformMassQ (N w b : ℕ) : ℚ :=
  1 - (1 - (N : ℚ) / (2 : ℚ) ^ w) ^ b

/-- Standard conjugate-linear inner product `⟨x, y⟩ = ∑ i, star (x i) * y i` on `ℂ^D`. -/
def vecInner {D : ℕ} (x y : Fin D → ℂ) : ℂ :=
  ∑ i : Fin D, star (x i) * y i

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, ‖x i‖²` on `ℂ^D`. -/
noncomputable def vecNormSq {D : ℕ} (x : Fin D → ℂ) : ℝ :=
  ∑ i : Fin D, ‖x i‖ ^ 2

/-- Orthogonal projection onto coordinate subspace `S ⊆ Fin D`. -/
def projSubspace {D : ℕ} (S : Finset (Fin D)) (x : Fin D → ℂ) : Fin D → ℂ :=
  fun i => if i ∈ S then x i else 0

/-- Sign reflection `I - 2 Π_S` across the marked subspace `S`. -/
def reflSubspace {D : ℕ} (S : Finset (Fin D)) (x : Fin D → ℂ) : Fin D → ℂ :=
  fun i => if i ∈ S then -x i else x i

/-- Reflection `I - 2 |v₀⟩⟨v₀|` about a unit vector `v₀`. -/
def reflVec {D : ℕ} (v₀ x : Fin D → ℂ) : Fin D → ℂ :=
  x - (2 * vecInner v₀ x) • v₀

/-- One-step Grover amplitude-amplification operator `-U (I - 2|v₀⟩⟨v₀|) U† (I - 2Π_S) U |v₀⟩`. -/
def groverStep {D : ℕ} (U : Matrix (Fin D) (Fin D) ℂ) (v₀ : Fin D → ℂ)
    (S : Finset (Fin D)) : Fin D → ℂ :=
  -(U.mulVec (reflVec v₀ (U.conjTranspose.mulVec (reflSubspace S (U.mulVec v₀)))))

/-- Scalar one-step Grover amplification curve `p ↦ p (3 - 4p)² = sin²(3 arcsin √p)`. -/
def groverBoost (p : ℝ) : ℝ :=
  p * (3 - 4 * p) ^ 2

/-- Coin-halved SWAP equality test success probability `(1 - |⟨ψ₁, ψ₂⟩|²) / 4`. -/
noncomputable def swapTrialProb {D : ℕ} (ψ₁ ψ₂ : Fin D → ℂ) : ℝ :=
  (1 - ‖vecInner ψ₁ ψ₂‖ ^ 2) / 4

end FixedGateEQP
