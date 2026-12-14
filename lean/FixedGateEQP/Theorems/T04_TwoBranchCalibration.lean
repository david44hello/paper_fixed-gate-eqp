-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.Basic
import Mathlib.Tactic

/-!
# Proof of Target 4: Two-Branch Exact Dyadic Calibration and Repetition Booster (Lemma 4.1)
-/

namespace FixedGateEQP

open scoped BigOperators

private lemma twoBranch_exact (W : ℕ) (s : ℚ) (hs_lo : 1 / 2 ≤ s) (hs_hi : s ≤ 1) :
    0 ≤ twoBranchC W s ∧ twoBranchC W s ≤ 1 ∧
    0 ≤ twoBranchQ W s ∧ twoBranchQ W s ≤ 1 / 4 ∧
    (1 / 2 : ℚ) * (s * twoBranchC W s) +
      (1 / 2 : ℚ) * (((2 : ℚ) ^ W)⁻¹ * twoBranchQ W s) = 1 / 4 := by
  have h2W : (0 : ℚ) < (2 : ℚ) ^ W := by positivity
  have h2W2 : (0 : ℚ) < (2 : ℚ) ^ (W + 2) := by positivity
  have h2s_ge1 : (1 : ℚ) ≤ 2 * s := by linarith
  have h2s_pos : (0 : ℚ) < 2 * s := by linarith
  have hfrac_nonneg : 0 ≤ (2 : ℚ) ^ (W + 2) / (2 * s) := div_nonneg h2W2.le h2s_pos.le
  have hfrac_le : (2 : ℚ) ^ (W + 2) / (2 * s) ≤ (2 : ℚ) ^ (W + 2) := by
    rw [div_le_iff₀ h2s_pos]
    nlinarith
  have hfloor_nonneg : (0 : ℚ) ≤ ((⌊(2 : ℚ) ^ (W + 2) / (2 * s)⌋ : ℤ) : ℚ) := by
    exact_mod_cast Int.floor_nonneg.mpr hfrac_nonneg
  have hfloor_le : ((⌊(2 : ℚ) ^ (W + 2) / (2 * s)⌋ : ℤ) : ℚ) ≤ (2 : ℚ) ^ (W + 2) / (2 * s) :=
    Int.floor_le _
  have hfloor_lt : (2 : ℚ) ^ (W + 2) / (2 * s) - 1 < ((⌊(2 : ℚ) ^ (W + 2) / (2 * s)⌋ : ℤ) : ℚ) := by
    linarith [Int.lt_floor_add_one ((2 : ℚ) ^ (W + 2) / (2 * s))]
  have hc0 : 0 ≤ twoBranchC W s := div_nonneg hfloor_nonneg h2W2.le
  have hc1 : twoBranchC W s ≤ 1 := by
    unfold twoBranchC
    rw [div_le_one h2W2]
    linarith
  have hsc_le : s * twoBranchC W s ≤ 1 / 2 := by
    unfold twoBranchC
    have h1 : (2 * s) * ((⌊(2 : ℚ) ^ (W + 2) / (2 * s)⌋ : ℤ) : ℚ) ≤ (2 : ℚ) ^ (W + 2) := by
      have := mul_le_mul_of_nonneg_left hfloor_le h2s_pos.le
      rwa [mul_div_cancel₀ _ (ne_of_gt h2s_pos)] at this
    have h2 : s * (((⌊(2 : ℚ) ^ (W + 2) / (2 * s)⌋ : ℤ) : ℚ) / (2 : ℚ) ^ (W + 2)) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ h2W2]
      linarith
    exact h2
  have hsc_gt : 1 / 2 - s / (2 : ℚ) ^ (W + 2) < s * twoBranchC W s := by
    unfold twoBranchC
    have h1 : (2 : ℚ) ^ (W + 2) - 2 * s < (2 * s) * ((⌊(2 : ℚ) ^ (W + 2) / (2 * s)⌋ : ℤ) : ℚ) := by
      have := mul_lt_mul_of_pos_left hfloor_lt h2s_pos
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt h2s_pos), mul_one] at this
      exact this
    have h2 : (1 / 2) * (2 : ℚ) ^ (W + 2) - s < s * ((⌊(2 : ℚ) ^ (W + 2) / (2 * s)⌋ : ℤ) : ℚ) := by
      linarith
    have h3 := div_lt_div_of_pos_right h2 h2W2
    rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt h2W2), ← mul_div_assoc'] at h3
    exact h3
  have hq0 : 0 ≤ twoBranchQ W s := by
    unfold twoBranchQ
    exact mul_nonneg h2W.le (sub_nonneg.mpr hsc_le)
  have hq_le : twoBranchQ W s ≤ 1 / 4 := by
    unfold twoBranchQ
    have h2W2_eq : (2 : ℚ) ^ (W + 2) = 4 * (2 : ℚ) ^ W := by
      rw [pow_add]; ring
    have hsub_le : 1 / 2 - s * twoBranchC W s ≤ s / (2 : ℚ) ^ (W + 2) := by linarith
    have hmul : (2 : ℚ) ^ W * (1 / 2 - s * twoBranchC W s) ≤ (2 : ℚ) ^ W * (s / (2 : ℚ) ^ (W + 2)) :=
      mul_le_mul_of_nonneg_left hsub_le h2W.le
    have hsimp : (2 : ℚ) ^ W * (s / (2 : ℚ) ^ (W + 2)) = s / 4 := by
      rw [h2W2_eq]
      field_simp [ne_of_gt h2W]
    linarith
  have hsum : (1 / 2 : ℚ) * (s * twoBranchC W s) +
      (1 / 2 : ℚ) * (((2 : ℚ) ^ W)⁻¹ * twoBranchQ W s) = 1 / 4 := by
    unfold twoBranchQ
    field_simp [ne_of_gt h2W]
    ring
  exact ⟨hc0, hc1, hq0, hq_le, hsum⟩

private lemma repetition_booster (P : ℕ) (s₀ : ℝ) (hP : 1 ≤ P)
    (hlo : (P : ℝ)⁻¹ ≤ s₀) (hhi : s₀ ≤ 1) :
    (1 / 2 : ℝ) < 1 - Real.exp (-1) ∧
    1 - Real.exp (-1) ≤ 1 - (1 - s₀) ^ P ∧
    1 - (1 - s₀) ^ P ≤ 1 := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have h1s_nonneg : 0 ≤ 1 - s₀ := sub_nonneg.mpr hhi
  have hexp_half : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [inv_lt_comm₀ he_pos (by norm_num)]
    linarith
  have h1s_le_exp : 1 - s₀ ≤ Real.exp (-(P : ℝ)⁻¹) := by
    calc
      1 - s₀ ≤ 1 - (P : ℝ)⁻¹ := by linarith
      _ = -(P : ℝ)⁻¹ + 1 := by ring
      _ ≤ Real.exp (-(P : ℝ)⁻¹) := Real.add_one_le_exp _
  have hpow_le : (1 - s₀) ^ P ≤ Real.exp (-1) := by
    calc
      (1 - s₀) ^ P ≤ (Real.exp (-(P : ℝ)⁻¹)) ^ P := pow_le_pow_left₀ h1s_nonneg h1s_le_exp P
      _ = Real.exp ((P : ℝ) * (-(P : ℝ)⁻¹)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-1) := by congr 1; field_simp [ne_of_gt hPpos]
  have hpow_nonneg : 0 ≤ (1 - s₀) ^ P := pow_nonneg h1s_nonneg P
  exact ⟨by linarith, by linarith, by linarith⟩

public theorem t04_two_branch_exact_calibration :
    (∀ (W : ℕ) (s : ℚ), 1 / 2 ≤ s → s ≤ 1 →
      0 ≤ twoBranchC W s ∧ twoBranchC W s ≤ 1 ∧
      0 ≤ twoBranchQ W s ∧ twoBranchQ W s ≤ 1 / 4 ∧
      (1 / 2 : ℚ) * (s * twoBranchC W s) +
        (1 / 2 : ℚ) * (((2 : ℚ) ^ W)⁻¹ * twoBranchQ W s) = 1 / 4) ∧
    (∀ (P : ℕ) (s₀ : ℝ), 1 ≤ P → (P : ℝ)⁻¹ ≤ s₀ → s₀ ≤ 1 →
      (1 / 2 : ℝ) < 1 - Real.exp (-1) ∧
      1 - Real.exp (-1) ≤ 1 - (1 - s₀) ^ P ∧
      1 - (1 - s₀) ^ P ≤ 1) :=
  ⟨twoBranch_exact, repetition_booster⟩

end FixedGateEQP
