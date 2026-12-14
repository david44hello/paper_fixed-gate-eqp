-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.QuantumGates
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic

/-!
# Core Definitions: Joint Dyadic Fourier Block, Calibration, and Elementary Abelian HSP

Defines the zero-mean residue shift, the joint dyadic Fourier block matrix and LCU correction,
the two-branch and three-branch dyadic calibration retention probabilities, and the orthogonal
complement predicate for the elementary abelian hidden subgroup problem (`§§3–5`).
-/

@[expose] public section

namespace FixedGateEQP

open scoped BigOperators

/-- Exact character phase `e(t / p)` for a residue `t : ZMod p`. -/
noncomputable def charPhase (p : ℕ) (t : ZMod p) : ℂ :=
  ePhase ((t.val : ℝ) / (p : ℝ))

/-- Zero-mean shifted residue function `φ(0) = P(0) - ∑ s, P(s)` and `φ(t) = P(t)` for `t ≠ 0`. -/
def zeroMeanShift {p : ℕ} [NeZero p] (P : ZMod p → ℂ) (t : ZMod p) : ℂ :=
  if t = 0 then P 0 - ∑ s : ZMod p, P s else P t

/-- Target joint dyadic Fourier block entry `M_{y,x} = α φ(y · x)`. -/
def jointFourierEntry {p d : ℕ} (α : ℝ) (φ : ZMod p → ℂ)
    (y x : Fin d → ZMod p) : ℂ :=
  (α : ℂ) * φ (dotProduct y x)

/-- Exact LCU correction entry `D_{y,x} = (M_{y,x} - (1 - δ) B_{y,x}) / δ`. -/
noncomputable def lcuCorrectionEntry {p d : ℕ} (δ α : ℝ) (φ : ZMod p → ℂ)
    (B : (Fin d → ZMod p) → (Fin d → ZMod p) → ℂ) (y x : Fin d → ZMod p) : ℂ :=
  (jointFourierEntry α φ y x - ((1 - δ : ℝ) : ℂ) * B y x) / (δ : ℂ)

/-- Two-branch calibration retention probability `c = 2^{-(W+2)} ⌊2^{W+2} / (2s)⌋`. -/
def twoBranchC (W : ℕ) (s : ℚ) : ℚ :=
  ((⌊(2 : ℚ) ^ (W + 2) / (2 * s)⌋ : ℤ) : ℚ) / (2 : ℚ) ^ (W + 2)

/-- Two-branch guess-branch retention probability `q = 2^W (1/2 - s c)`. -/
def twoBranchQ (W : ℕ) (s : ℚ) : ℚ :=
  (2 : ℚ) ^ W * (1 / 2 - s * twoBranchC W s)

/-- Three-branch signed-error Branch-2 retention probability `p_{w,a,i}`. -/
def threeBranchP (W A h : ℕ) (B_a T_a c_a E_i : ℚ) : ℚ :=
  4 * (2 : ℚ) ^ (W + A + h) * ((T_a - c_a * B_a / 2) / (2 : ℚ) ^ h - c_a * E_i / 2)

/-- Per-frequency dyadic bin target `T_a = 2^{-D₀} ⌊2^{D₀} z / (L F)⌋`. -/
def freqTargetT (D₀ L F : ℕ) (z : ℚ) : ℚ :=
  ((⌊(2 : ℚ) ^ D₀ * z / ((L : ℚ) * (F : ℚ))⌋ : ℤ) : ℚ) / (2 : ℚ) ^ D₀

/-- Per-frequency Branch-3 gap retention probability `4 · 2^W · L · (z / L - F T_a)`. -/
def freqBranch3P (W D₀ L F : ℕ) (z : ℚ) : ℚ :=
  4 * (2 : ℚ) ^ W * (L : ℚ) * (z / (L : ℚ) - (F : ℚ) * freqTargetT D₀ L F z)

/-- Orthogonal complement membership `y ∈ H^⊥` over `𝔽_p^k`. -/
def inOrthComp {p k : ℕ} (H : Submodule (ZMod p) (Fin k → ZMod p))
    (y : Fin k → ZMod p) : Prop :=
  ∀ h ∈ H, dotProduct y h = 0

end FixedGateEQP
