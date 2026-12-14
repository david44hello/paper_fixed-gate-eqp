/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Fintype.Pi

/-! # Gaussian-dyadic joint Fourier blocks with exact coset cancellation

Finite matrix existence and the sampling law from Theorem 3.1 and
Lemma 5.2. The unitary uses a finite auxiliary space with no size bound.
Uniform polynomial-time gate synthesis and algorithmic recovery are separate.
-/

@[expose] public section
noncomputable section
namespace DyadicFourier
open scoped Matrix Classical

abbrev Space (p d : ℕ) := Fin d → ZMod p

def dyadic (x : ℝ) : Prop := ∃ k : ℕ, ∃ a : ℤ, x * 2^k = (a : ℝ)

def gauss (z : ℂ) : Prop := dyadic z.re ∧ dyadic z.im

variable {p d : ℕ} [Fact p.Prime]

def phase (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (p : ℂ))

def pairing (y x : Space p d) : ZMod p := ∑ i, y i * x i

def block (α : ℝ) (φ : ZMod p → ℂ) (y x : Space p d) : ℂ :=
  (α : ℂ) * φ (pairing y x)

/-- Sum over all cosets for a normalized uniform input and orthogonal
coset labels. Each coset is counted once per member, hence the extra
factor of the subgroup size in the denominator. -/
def mass (α : ℝ) (φ : ZMod p → ℂ) (H : Submodule (ZMod p) (Space p d))
    (y : Space p d) : ℝ :=
  (∑ x : Space p d, ‖∑ h : H, block α φ y (x + h.val)‖ ^ 2) /
    ((p : ℝ)^d * Fintype.card H)

/-- A single exact unitary over Gaussian dyadics works simultaneously
for all hidden subspaces. Every nonzero annihilator frequency has
the same explicit positive mass and all other nonzero frequencies
have mass zero. -/
theorem joint_block (p d b : ℕ) [Fact p.Prime] (hd : 1 ≤ d) (hb : 3 ≤ b) :
    let δ := (2 : ℝ)⁻¹ ^ b
    let N := (p : ℝ)^d
    ∃ (α : ℝ) (φ : ZMod p → ℂ),
      0 < α ∧ dyadic α ∧ |α * Real.sqrt N - (1-δ)| ≤ δ^2 ∧
      (∀ t, gauss (φ t) ∧ ‖φ t - phase t‖ ≤ δ^2) ∧ (∑ t, φ t) = 0 ∧
      dyadic (∑ t, ‖φ t‖^2) ∧ (p : ℝ) * (1-2*δ^2) ≤ ∑ t, ‖φ t‖^2 ∧
      (∀ y x : Space p d, (1-2*δ) / Real.sqrt N ≤ ‖block α φ y x‖ ∧
        ‖block α φ y x‖ ≤ 1 / Real.sqrt N) ∧
      (∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (U : Matrix ι ι ℂ) (src dst : Space p d → ι),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i j, gauss (U i j)) ∧
        Function.Injective src ∧ Function.Injective dst ∧
        (∀ y x, U (dst y) (src x) = block α φ y x)) ∧
      ∀ (H : Submodule (ZMod p) (Space p d)) (y : Space p d), y ≠ 0 →
        ((∀ h : H, pairing y h.val = 0) →
          mass α φ H y = α^2 * Fintype.card H / p * (∑ t, ‖φ t‖^2) ∧
          0 < mass α φ H y) ∧
        (¬ (∀ h : H, pairing y h.val = 0) → mass α φ H y = 0) := by
  sorry

end DyadicFourier
