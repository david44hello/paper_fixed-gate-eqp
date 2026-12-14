-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Core Definitions: Barvinok Extraction, Real-Quadratic Kernels, and Circle-Bin Overlaps

Defines the moment-curve vector, truncated exponential power series and Laurent-pole unit factor
for Lemma 4.3, the tent kernel and phase reduction for `§8`, and the real-circle bin overlap
partition function for `§9`.
-/

@[expose] public section

namespace FixedGateEQP

open scoped BigOperators

/-- Moment-curve integer vector `(1, k, k^2, ..., k^{d-1})`. -/
def momentCurve (d : ℕ) (k : ℤ) : Fin d → ℤ :=
  fun j => k ^ j.val

/-- Rational dot product of two integer vectors in `ℤ^d`. -/
def dotProductQ {d : ℕ} (v w : Fin d → ℤ) : ℚ :=
  ∑ j : Fin d, (v j : ℚ) * (w j : ℚ)

/-- Formal exponential series `exp(τ (γ + t c))` in `PowerSeries (Polynomial ℚ)`. -/
noncomputable def expPolySeries (γ c : ℚ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n =>
    Polynomial.C ((n.factorial : ℚ)⁻¹) * (Polynomial.C γ + Polynomial.C c * Polynomial.X) ^ n

/-- Formal exponential series `exp(τ x)` in `PowerSeries A` for a `ℚ`-algebra `A`. -/
noncomputable def expAlgSeries {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    PowerSeries A :=
  PowerSeries.mk fun n => algebraMap ℚ A ((n.factorial : ℚ)⁻¹) * x ^ n

/-- Regular unit factor `U(τ) = 1 + ∑_{ℓ ≥ 1} (x^ℓ / (ℓ+1)!) τ^ℓ` in `1 - exp(τ x) = -τ x U(τ)`. -/
noncomputable def oneSubExpFactor {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    PowerSeries A :=
  PowerSeries.mk fun ℓ => algebraMap ℚ A (((ℓ + 1).factorial : ℚ)⁻¹) * x ^ ℓ

/-- Unit tent kernel `(1 - |x|)_+` from `§8.3`. -/
def tentKernel (x : ℝ) : ℝ :=
  max 0 (1 - |x|)

/-- Integer-shifted cosine phase argument `u = -k d / Q + l_* f / M + j n` from `§8.5`. -/
noncomputable def phaseShiftU (k Q l_s M : ℝ) (d f j n : ℤ) : ℝ :=
  -(k * (d : ℝ) / Q) + l_s * (f : ℝ) / M + ((j * n : ℤ) : ℝ)

/-- Exact overlap length `a^0_{b,b'}(u)` of `[b - u, b + 1 - u)` with `[b', b' + 1)` on `ℝ / B ℤ`. -/
noncomputable def circleBinOverlap (B : ℕ) (u : ℝ) (b b' : Fin B) : ℝ :=
  (if (b'.val : ZMod B) = (b.val : ZMod B) - (⌊u⌋ : ZMod B) then 1 - Int.fract u else 0) +
  (if (b'.val : ZMod B) = (b.val : ZMod B) - (⌊u⌋ : ZMod B) - 1 then Int.fract u else 0)

/-- Combined ray-class homomorphism `(v, u) ↦ α(v) + ι(u)` from `M × U` to `G_m`. -/
def rayCombinedHom {M U G_m : Type*} [AddCommGroup M] [AddCommGroup U] [AddCommGroup G_m]
    (α : M →+ G_m) (ι : U →+ G_m) : M × U →+ G_m where
  toFun p := α p.1 + ι p.2
  map_zero' := by simp
  map_add' p q := by simp [add_assoc, add_left_comm, add_comm]

end FixedGateEQP
