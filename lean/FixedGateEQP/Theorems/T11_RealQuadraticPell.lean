-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T11 — Real-Quadratic Fundamental Unit Bound, Pell Squaring, Tent Kernel, and Fourier Recovery
-/

@[expose] public section

namespace FixedGateEQP

private lemma t11_sqrt5_le_unit (Δ : ℕ) (a b : ℤ)
    (hΔ0 : 0 < Δ) (hnsq : ¬ IsSquare Δ)
    (hnorm : a ^ 2 - (Δ : ℤ) * b ^ 2 = 4 ∨ a ^ 2 - (Δ : ℤ) * b ^ 2 = -4)
    (hε1 : (1 : ℝ) < ((a : ℝ) + (b : ℝ) * Real.sqrt (Δ : ℝ)) / 2) :
    (1 + Real.sqrt 5) / 2 ≤ ((a : ℝ) + (b : ℝ) * Real.sqrt (Δ : ℝ)) / 2 := by
  set ε : ℝ := ((a : ℝ) + (b : ℝ) * Real.sqrt (Δ : ℝ)) / 2
  set ε' : ℝ := ((a : ℝ) - (b : ℝ) * Real.sqrt (Δ : ℝ)) / 2
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ0
  have hsqΔ : (Real.sqrt (Δ : ℝ)) ^ 2 = (Δ : ℝ) := Real.sq_sqrt (le_of_lt hΔ_pos)
  have hprod : ε * ε' = 1 ∨ ε * ε' = -1 := by
    rcases hnorm with h | h
    · left
      have hr : (a : ℝ) ^ 2 - (Δ : ℝ) * (b : ℝ) ^ 2 = 4 := by exact_mod_cast h
      dsimp only [ε, ε']; nlinarith only [hr, hsqΔ]
    · right
      have hr : (a : ℝ) ^ 2 - (Δ : ℝ) * (b : ℝ) ^ 2 = -4 := by exact_mod_cast h
      dsimp only [ε, ε']; nlinarith only [hr, hsqΔ]
  have hε'_abs : -1 < ε' ∧ ε' < 1 := by
    rcases hprod with h | h <;> constructor <;> nlinarith only [h, hε1]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have : (a : ℝ) = ε + ε' := by dsimp only [ε, ε']; ring
    linarith only [this, hε1, hε'_abs.1]
  have ha_ge1 : (1 : ℤ) ≤ a := by
    have : (0 : ℤ) < a := by exact_mod_cast ha_pos
    omega
  have hb_sqrt_pos : (0 : ℝ) < (b : ℝ) * Real.sqrt (Δ : ℝ) := by
    have : (b : ℝ) * Real.sqrt (Δ : ℝ) = ε - ε' := by dsimp only [ε, ε']; ring
    linarith only [this, hε1, hε'_abs.2]
  have hb_pos : (0 : ℝ) < (b : ℝ) :=
    pos_of_mul_pos_left hb_sqrt_pos (Real.sqrt_nonneg _)
  have hb_ge1 : (1 : ℤ) ≤ b := by
    have : (0 : ℤ) < b := by exact_mod_cast hb_pos
    omega
  have hΔ_ne1 : Δ ≠ 1 := fun h => hnsq ⟨1, by omega⟩
  have hΔ_ne4 : Δ ≠ 4 := fun h => hnsq ⟨2, by omega⟩
  have ha_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge1
  by_cases hΔ5 : 5 ≤ Δ
  · have h5_le : (5 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ5
    have hrt : Real.sqrt 5 ≤ Real.sqrt (Δ : ℝ) := Real.sqrt_le_sqrt h5_le
    have hb_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge1
    have : Real.sqrt 5 ≤ (b : ℝ) * Real.sqrt (Δ : ℝ) := by
      nlinarith only [hrt, hb_r, Real.sqrt_nonneg 5]
    dsimp only [ε]; linarith only [ha_r, this]
  · have hΔ23 : Δ = 2 ∨ Δ = 3 := by omega
    have hb_ge2 : (2 : ℤ) ≤ b := by
      by_contra hlt
      have hb1 : b = 1 := by omega
      subst hb1
      have ha23 : a ≤ 2 ∨ 3 ≤ a := by omega
      rcases hΔ23 with rfl | rfl <;> rcases hnorm with h | h <;>
        (norm_num at h; rcases ha23 with h' | h' <;> nlinarith only [h, ha_ge1, h'])
    have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge2
    have hΔ_ge2 : (2 : ℝ) ≤ (Δ : ℝ) := by
      rcases hΔ23 with rfl | rfl <;> norm_num
    have hrt5 : Real.sqrt 5 ≤ 2 * Real.sqrt (Δ : ℝ) := by
      have h1 : (5 : ℝ) ≤ (2 * Real.sqrt (Δ : ℝ)) ^ 2 := by nlinarith only [hsqΔ, hΔ_ge2]
      have h2 : 0 ≤ 2 * Real.sqrt (Δ : ℝ) := by positivity
      calc Real.sqrt 5 ≤ Real.sqrt ((2 * Real.sqrt (Δ : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt (Δ : ℝ) := Real.sqrt_sq h2
    have : Real.sqrt 5 ≤ (b : ℝ) * Real.sqrt (Δ : ℝ) := by
      nlinarith only [hrt5, hb_r, Real.sqrt_nonneg (Δ : ℝ)]
    dsimp only [ε]; linarith only [ha_r, this]

private lemma t11_log_phi_gt : (1000 : ℝ) < 4096 * Real.log ((1 + Real.sqrt 5) / 2) := by
  have hphi_pos : (0 : ℝ) < (1 + Real.sqrt 5) / 2 := by positivity
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hphi4 : (3 : ℝ) < ((1 + Real.sqrt 5) / 2) ^ 4 := by
    have heq : ((1 + Real.sqrt 5) / 2) ^ 4 = (7 + 3 * Real.sqrt 5) / 2 := by
      have h2 : ((1 + Real.sqrt 5) / 2) ^ 2 = (3 + Real.sqrt 5) / 2 := by
        nlinarith only [hsq5]
      calc ((1 + Real.sqrt 5) / 2) ^ 4
          = (((1 + Real.sqrt 5) / 2) ^ 2) ^ 2 := by ring
        _ = ((3 + Real.sqrt 5) / 2) ^ 2 := by rw [h2]
        _ = (7 + 3 * Real.sqrt 5) / 2 := by nlinarith only [hsq5]
    rw [heq]; linarith only [hrt5_gt2]
  have h4log : (1 : ℝ) < 4 * Real.log ((1 + Real.sqrt 5) / 2) := by
    have hlt : Real.exp 1 < ((1 + Real.sqrt 5) / 2) ^ 4 := lt_trans hexp1 hphi4
    have hlog := Real.log_lt_log (Real.exp_pos 1) hlt
    rw [Real.log_exp, Real.log_pow] at hlog
    simpa using hlog
  linarith only [h4log]

theorem t11_real_quadratic_regulator_tent_and_fourier_recovery :
    (∀ (Δ : ℕ) (a b : ℤ),
      0 < Δ → ¬ IsSquare Δ →
      (a ^ 2 - (Δ : ℤ) * b ^ 2 = 4 ∨ a ^ 2 - (Δ : ℤ) * b ^ 2 = -4) →
      let ε : ℝ := ((a : ℝ) + (b : ℝ) * Real.sqrt (Δ : ℝ)) / 2
      1 < ε →
      (1 + Real.sqrt 5) / 2 ≤ ε ∧ (1000 : ℝ) < 4096 * Real.log ε) ∧
    (∀ (D : ℕ) (x y : ℤ),
      0 < D → ¬ IsSquare D →
      x ^ 2 - (D : ℤ) * y ^ 2 = -1 →
      1 < (x : ℝ) + (y : ℝ) * Real.sqrt (D : ℝ) →
      let X : ℤ := x ^ 2 + (D : ℤ) * y ^ 2
      let Y : ℤ := 2 * x * y
      0 < X ∧ 0 < Y ∧
      X ^ 2 - (D : ℤ) * Y ^ 2 = 1 ∧
      (X : ℝ) + (Y : ℝ) * Real.sqrt (D : ℝ) = ((x : ℝ) + (y : ℝ) * Real.sqrt (D : ℝ)) ^ 2) ∧
    (∀ x y : ℝ,
      0 ≤ tentKernel x ∧ tentKernel x ≤ 1 ∧ |tentKernel x - tentKernel y| ≤ |x - y|) ∧
    (∀ (ρ x : ℝ) (n₁ n₂ : ℤ),
      2 < ρ → |x - (n₁ : ℝ) * ρ| ≤ 1 → |x - (n₂ : ℝ) * ρ| ≤ 1 → n₁ = n₂) ∧
    (∀ (L j₁ j₂ j₁' j₂' : ℕ),
      1 ≤ L → 1 ≤ j₂ → j₂ ≤ 2 * L → 1 ≤ j₂' → j₂' ≤ 2 * L →
      (j₁ : ℚ) / (j₂ : ℚ) ≠ (j₁' : ℚ) / (j₂' : ℚ) →
      (1 : ℝ) / (4 * (L : ℝ) ^ 2) ≤ |(j₁ : ℝ) / (j₂ : ℝ) - (j₁' : ℝ) / (j₂' : ℝ)|) ∧
    (∀ (L : ℕ) (a₁ a₂ j₁ j₂ : ℤ) (l₁ l₂ M S ρ : ℝ),
      0 < M → 0 < ρ →
      a₁ * j₁ + a₂ * j₂ = 1 →
      |(a₁ : ℝ)| ≤ 2 * (L : ℝ) + 1 →
      |(a₂ : ℝ)| ≤ 2 * (L : ℝ) + 1 →
      |l₁ - M * (j₁ : ℝ) * S / ρ| ≤ 1 →
      |l₂ - M * (j₂ : ℝ) * S / ρ| ≤ 1 →
      |((a₁ : ℝ) * l₁ + (a₂ : ℝ) * l₂) / M - S / ρ| ≤ (4 * (L : ℝ) + 2) / M) ∧
    (∀ (k Q l_s M S ρ : ℝ) (d f j n : ℤ),
      0 < Q → 0 < M → 0 < ρ →
      phaseShiftU k Q l_s M d f j n =
        -(k / Q - (j : ℝ) / ρ) * (d : ℝ) +
          (l_s / M - (j : ℝ) * S / ρ) * (f : ℝ) -
          ((j : ℝ) / ρ) * ((d : ℝ) - (f : ℝ) * S - (n : ℝ) * ρ) ∧
      Real.cos (2 * Real.pi * (-(k * (d : ℝ) / Q) + l_s * (f : ℝ) / M)) =
        Real.cos (2 * Real.pi * phaseShiftU k Q l_s M d f j n) ∧
      (|(d : ℝ)| ≤ Q → |(f : ℝ)| ≤ M →
        |k - Q * (j : ℝ) / ρ| ≤ 51 / 100 →
        |l_s - M * (j : ℝ) * S / ρ| ≤ 51 / 100 →
        |(d : ℝ) - (f : ℝ) * S - (n : ℝ) * ρ| ≤ 101 / 100 →
        0 ≤ (j : ℝ) / ρ → (j : ℝ) / ρ ≤ 1 / 4 →
        |phaseShiftU k Q l_s M d f j n| ≤ 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Δ a b hΔ0 hnsq hnorm
    dsimp only
    intro hε1
    have hge := t11_sqrt5_le_unit Δ a b hΔ0 hnsq hnorm hε1
    refine ⟨hge, ?_⟩
    have hlog_le : Real.log ((1 + Real.sqrt 5) / 2) ≤
        Real.log (((a : ℝ) + (b : ℝ) * Real.sqrt (Δ : ℝ)) / 2) :=
      Real.log_le_log (by positivity) hge
    linarith only [t11_log_phi_gt, hlog_le]
  · intro D x y hD0 _ hnorm hgt1
    dsimp only
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hsqD : (Real.sqrt (D : ℝ)) ^ 2 = (D : ℝ) := Real.sq_sqrt (le_of_lt hD_pos)
    have hnorm_r : (x : ℝ) ^ 2 - (D : ℝ) * (y : ℝ) ^ 2 = -1 := by exact_mod_cast hnorm
    have hprod : ((x : ℝ) + (y : ℝ) * Real.sqrt (D : ℝ)) *
        ((x : ℝ) - (y : ℝ) * Real.sqrt (D : ℝ)) = -1 := by
      nlinarith only [hnorm_r, hsqD]
    have hconj : -1 < (x : ℝ) - (y : ℝ) * Real.sqrt (D : ℝ) ∧
        (x : ℝ) - (y : ℝ) * Real.sqrt (D : ℝ) < 0 := by
      constructor <;> nlinarith only [hprod, hgt1]
    have hx_pos : (0 : ℤ) < x := by
      have : (0 : ℝ) < (x : ℝ) := by linarith only [hgt1, hconj.1]
      exact_mod_cast this
    have hy_pos : (0 : ℤ) < y := by
      have : (0 : ℝ) < (y : ℝ) * Real.sqrt (D : ℝ) := by linarith only [hgt1, hconj.2]
      have : (0 : ℝ) < (y : ℝ) := pos_of_mul_pos_left this (Real.sqrt_nonneg _)
      exact_mod_cast this
    have hX_pos : 0 < x ^ 2 + (D : ℤ) * y ^ 2 := by nlinarith
    have hY_pos : 0 < 2 * x * y := by nlinarith
    have hPell : (x ^ 2 + (D : ℤ) * y ^ 2) ^ 2 - (D : ℤ) * (2 * x * y) ^ 2 = 1 := by
      have : (x ^ 2 + (D : ℤ) * y ^ 2) ^ 2 - (D : ℤ) * (2 * x * y) ^ 2 =
          (x ^ 2 - (D : ℤ) * y ^ 2) ^ 2 := by ring
      rw [this, hnorm]; norm_num
    have hsq_eq : ((x ^ 2 + (D : ℤ) * y ^ 2 : ℤ) : ℝ) + ((2 * x * y : ℤ) : ℝ) * Real.sqrt (D : ℝ) =
        ((x : ℝ) + (y : ℝ) * Real.sqrt (D : ℝ)) ^ 2 := by
      push_cast
      nlinarith only [hsqD]
    exact ⟨hX_pos, hY_pos, hPell, hsq_eq⟩
  · intro x y
    unfold tentKernel
    refine ⟨le_max_left _ _, max_le (by norm_num) (by linarith [abs_nonneg x]), ?_⟩
    have hdiff : |(1 - |x|) - (1 - |y|)| ≤ |x - y| := by
      rw [show (1 - |x|) - (1 - |y|) = |y| - |x| by ring]
      rw [abs_sub_comm x y]
      exact abs_abs_sub_abs_le_abs_sub y x
    have h1 : |max 0 (1 - |x|) - max 0 (1 - |y|)| ≤ |(1 - |x|) - (1 - |y|)| := by
      rw [max_comm 0 (1 - |x|), max_comm 0 (1 - |y|)]
      exact abs_max_sub_max_le_abs (1 - |x|) (1 - |y|) 0
    linarith only [h1, hdiff]
  · intro ρ x n₁ n₂ hρ h1 h2
    have hsub : |((n₁ - n₂ : ℤ) : ℝ)| * ρ ≤ 2 := by
      have heq : (x - (n₂ : ℝ) * ρ) - (x - (n₁ : ℝ) * ρ) = ((n₁ - n₂ : ℤ) : ℝ) * ρ := by
        push_cast; ring
      have htri : |((n₁ - n₂ : ℤ) : ℝ) * ρ| ≤ 2 := by
        rw [← heq]
        calc |(x - (n₂ : ℝ) * ρ) - (x - (n₁ : ℝ) * ρ)|
            ≤ |x - (n₂ : ℝ) * ρ| + |x - (n₁ : ℝ) * ρ| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add h2 h1
          _ = 2 := by norm_num
      rwa [abs_mul, abs_of_pos (a := ρ) (by linarith only [hρ])] at htri
    have hlt1 : |((n₁ - n₂ : ℤ) : ℝ)| < 1 := by nlinarith only [hsub, hρ]
    have habs_int : |n₁ - n₂| < 1 := by exact_mod_cast hlt1
    rw [abs_lt] at habs_int
    omega
  · intro L j₁ j₂ j₁' j₂' hL hj2 hj2_le hj2' hj2'_le hne
    have hj2_pos : (0 : ℝ) < (j₂ : ℝ) := by exact_mod_cast (by omega : 0 < j₂)
    have hj2'_pos : (0 : ℝ) < (j₂' : ℝ) := by exact_mod_cast (by omega : 0 < j₂')
    have hcross_ne : (j₁ : ℤ) * (j₂' : ℤ) - (j₁' : ℤ) * (j₂ : ℤ) ≠ 0 := by
      intro heq
      apply hne
      have hj2q : (j₂ : ℚ) ≠ 0 := by exact_mod_cast (by omega : j₂ ≠ 0)
      have hj2'q : (j₂' : ℚ) ≠ 0 := by exact_mod_cast (by omega : j₂' ≠ 0)
      rw [div_eq_div_iff hj2q hj2'q]
      have hq : (j₁ : ℚ) * (j₂' : ℚ) - (j₁' : ℚ) * (j₂ : ℚ) = 0 := by exact_mod_cast heq
      linarith only [hq]
    have habs_ge1 : (1 : ℝ) ≤ |((j₁ : ℤ) * (j₂' : ℤ) - (j₁' : ℤ) * (j₂ : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |(j₁ : ℤ) * (j₂' : ℤ) - (j₁' : ℤ) * (j₂ : ℤ)| := Int.one_le_abs hcross_ne
      exact_mod_cast this
    have hden_le : (j₂ : ℝ) * (j₂' : ℝ) ≤ 4 * (L : ℝ) ^ 2 := by
      have h1 : (j₂ : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hj2_le
      have h2 : (j₂' : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hj2'_le
      nlinarith only [h1, h2, hj2_pos, hj2'_pos]
    have hsub : (j₁ : ℝ) / (j₂ : ℝ) - (j₁' : ℝ) / (j₂' : ℝ) =
        ((j₁ : ℤ) * (j₂' : ℤ) - (j₁' : ℤ) * (j₂ : ℤ) : ℝ) / ((j₂ : ℝ) * (j₂' : ℝ)) := by
      push_cast; field_simp [ne_of_gt hj2_pos, ne_of_gt hj2'_pos]
    rw [hsub, abs_div, abs_of_pos (mul_pos hj2_pos hj2'_pos)]
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    calc (1 : ℝ) / (4 * (L : ℝ) ^ 2)
        ≤ 1 / ((j₂ : ℝ) * (j₂' : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hj2_pos hj2'_pos) hden_le
      _ ≤ |((j₁ : ℤ) * (j₂' : ℤ) - (j₁' : ℤ) * (j₂ : ℤ) : ℝ)| / ((j₂ : ℝ) * (j₂' : ℝ)) :=
          div_le_div_of_nonneg_right habs_ge1 (le_of_lt (mul_pos hj2_pos hj2'_pos))
  · intro L a₁ a₂ j₁ j₂ l₁ l₂ M S ρ hM hρ hbez ha₁ ha₂ hl₁ hl₂
    have hbez_r : (a₁ : ℝ) * (j₁ : ℝ) + (a₂ : ℝ) * (j₂ : ℝ) = 1 := by exact_mod_cast hbez
    have hdecomp : ((a₁ : ℝ) * l₁ + (a₂ : ℝ) * l₂) / M - S / ρ =
        ((a₁ : ℝ) * (l₁ - M * (j₁ : ℝ) * S / ρ) +
          (a₂ : ℝ) * (l₂ - M * (j₂ : ℝ) * S / ρ)) / M := by
      field_simp [ne_of_gt hM, ne_of_gt hρ]
      linear_combination M * S * hbez_r
    rw [hdecomp, abs_div, abs_of_pos hM]
    apply div_le_div_of_nonneg_right _ (le_of_lt hM)
    have h1 : |(a₁ : ℝ) * (l₁ - M * (j₁ : ℝ) * S / ρ)| ≤ 2 * (L : ℝ) + 1 := by
      rw [abs_mul]
      calc |(a₁ : ℝ)| * |l₁ - M * (j₁ : ℝ) * S / ρ|
          ≤ (2 * (L : ℝ) + 1) * 1 := mul_le_mul ha₁ hl₁ (abs_nonneg _) (by positivity)
        _ = 2 * (L : ℝ) + 1 := mul_one _
    have h2 : |(a₂ : ℝ) * (l₂ - M * (j₂ : ℝ) * S / ρ)| ≤ 2 * (L : ℝ) + 1 := by
      rw [abs_mul]
      calc |(a₂ : ℝ)| * |l₂ - M * (j₂ : ℝ) * S / ρ|
          ≤ (2 * (L : ℝ) + 1) * 1 := mul_le_mul ha₂ hl₂ (abs_nonneg _) (by positivity)
        _ = 2 * (L : ℝ) + 1 := mul_one _
    calc |(a₁ : ℝ) * (l₁ - M * (j₁ : ℝ) * S / ρ) +
            (a₂ : ℝ) * (l₂ - M * (j₂ : ℝ) * S / ρ)|
        ≤ |(a₁ : ℝ) * (l₁ - M * (j₁ : ℝ) * S / ρ)| +
            |(a₂ : ℝ) * (l₂ - M * (j₂ : ℝ) * S / ρ)| := abs_add_le _ _
      _ ≤ (2 * (L : ℝ) + 1) + (2 * (L : ℝ) + 1) := add_le_add h1 h2
      _ = 4 * (L : ℝ) + 2 := by ring
  · intro k Q l_s M S ρ d f j n hQ hM hρ
    have hid : phaseShiftU k Q l_s M d f j n =
        -(k / Q - (j : ℝ) / ρ) * (d : ℝ) +
          (l_s / M - (j : ℝ) * S / ρ) * (f : ℝ) -
          ((j : ℝ) / ρ) * ((d : ℝ) - (f : ℝ) * S - (n : ℝ) * ρ) := by
      unfold phaseShiftU
      push_cast
      field_simp [ne_of_gt hQ, ne_of_gt hM, ne_of_gt hρ]
      ring
    have hcos : Real.cos (2 * Real.pi * (-(k * (d : ℝ) / Q) + l_s * (f : ℝ) / M)) =
        Real.cos (2 * Real.pi * phaseShiftU k Q l_s M d f j n) := by
      unfold phaseShiftU
      rw [show 2 * Real.pi * (-(k * (d : ℝ) / Q) + l_s * (f : ℝ) / M + ((j * n : ℤ) : ℝ)) =
          2 * Real.pi * (-(k * (d : ℝ) / Q) + l_s * (f : ℝ) / M) + ((j * n : ℤ) : ℝ) * (2 * Real.pi) by ring]
      exact (Real.cos_add_int_mul_two_pi _ (j * n)).symm
    refine ⟨hid, hcos, ?_⟩
    intro hd hf hk hl htent hj0 hj14
    rw [hid]
    have hterm1 : |-(k / Q - (j : ℝ) / ρ) * (d : ℝ)| ≤ 51 / 100 := by
      have heq : -(k / Q - (j : ℝ) / ρ) * (d : ℝ) = -((k - Q * (j : ℝ) / ρ) * ((d : ℝ) / Q)) := by
        field_simp [ne_of_gt hQ]
      rw [heq, abs_neg, abs_mul, abs_div, abs_of_pos hQ]
      have hdQ : |(d : ℝ)| / Q ≤ 1 := (div_le_one hQ).mpr hd
      calc |k - Q * (j : ℝ) / ρ| * (|(d : ℝ)| / Q)
          ≤ (51 / 100) * 1 := mul_le_mul hk hdQ (by positivity) (by norm_num)
        _ = 51 / 100 := mul_one _
    have hterm2 : |(l_s / M - (j : ℝ) * S / ρ) * (f : ℝ)| ≤ 51 / 100 := by
      have heq : (l_s / M - (j : ℝ) * S / ρ) * (f : ℝ) =
          (l_s - M * (j : ℝ) * S / ρ) * ((f : ℝ) / M) := by
        field_simp [ne_of_gt hM]
      rw [heq, abs_mul, abs_div, abs_of_pos hM]
      have hfM : |(f : ℝ)| / M ≤ 1 := (div_le_one hM).mpr hf
      calc |l_s - M * (j : ℝ) * S / ρ| * (|(f : ℝ)| / M)
          ≤ (51 / 100) * 1 := mul_le_mul hl hfM (by positivity) (by norm_num)
        _ = 51 / 100 := mul_one _
    have hterm3 : |((j : ℝ) / ρ) * ((d : ℝ) - (f : ℝ) * S - (n : ℝ) * ρ)| ≤ 101 / 400 := by
      rw [abs_mul, abs_of_nonneg hj0]
      calc (j : ℝ) / ρ * |(d : ℝ) - (f : ℝ) * S - (n : ℝ) * ρ|
          ≤ (1 / 4) * (101 / 100) := mul_le_mul hj14 htent (abs_nonneg _) (by norm_num)
        _ = 101 / 400 := by norm_num
    calc |-(k / Q - (j : ℝ) / ρ) * (d : ℝ) +
            (l_s / M - (j : ℝ) * S / ρ) * (f : ℝ) -
            ((j : ℝ) / ρ) * ((d : ℝ) - (f : ℝ) * S - (n : ℝ) * ρ)|
        ≤ |-(k / Q - (j : ℝ) / ρ) * (d : ℝ) +
            (l_s / M - (j : ℝ) * S / ρ) * (f : ℝ)| +
          |((j : ℝ) / ρ) * ((d : ℝ) - (f : ℝ) * S - (n : ℝ) * ρ)| := abs_sub _ _
      _ ≤ |-(k / Q - (j : ℝ) / ρ) * (d : ℝ)| +
          |(l_s / M - (j : ℝ) * S / ρ) * (f : ℝ)| +
          |((j : ℝ) / ρ) * ((d : ℝ) - (f : ℝ) * S - (n : ℝ) * ρ)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 51 / 100 + 51 / 100 + 101 / 400 := by linarith only [hterm1, hterm2, hterm3]
      _ ≤ 3 := by norm_num

end FixedGateEQP
