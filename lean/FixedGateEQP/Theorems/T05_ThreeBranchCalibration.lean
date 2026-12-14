-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.Basic
import Mathlib.Tactic

/-!
# Proof of Target 5: Three-Branch Signed-Error Dyadic Calibration and Equalization (Lemma 4.2, §8.6)
-/

namespace FixedGateEQP

open scoped BigOperators

private lemma threeBranch_calibration (W A h : ℕ) (B_a T_a τ : ℚ) (E : Fin (2 ^ h) → ℚ)
    (hτ : 0 < τ) (hWA : 16 * (2 : ℚ) ^ (W + A) * τ ≤ 1)
    (hT_lo : 4 * τ < T_a) (hT_hi : T_a ≤ B_a / 4)
    (hE : ∀ i : Fin (2 ^ h), |E i| ≤ τ / (2 : ℚ) ^ h) :
    (∃ m k : ℕ,
      let c_a : ℚ := (m : ℚ) / (2 : ℚ) ^ k
      0 < c_a ∧ c_a ≤ 1 ∧ 2 * τ ≤ T_a - c_a * B_a / 2 ∧ T_a - c_a * B_a / 2 ≤ 3 * τ) ∧
    (∀ c_a : ℚ,
      0 < c_a → c_a ≤ 1 →
      2 * τ ≤ T_a - c_a * B_a / 2 → T_a - c_a * B_a / 2 ≤ 3 * τ →
      (∀ i : Fin (2 ^ h),
        0 < threeBranchP W A h B_a T_a c_a (E i) ∧
        threeBranchP W A h B_a T_a c_a (E i) < 1) ∧
      (1 / 2 : ℚ) * (c_a * (B_a + ∑ i : Fin (2 ^ h), E i)) +
        (1 / 4 : ℚ) * (((2 : ℚ) ^ (W + A + h))⁻¹ *
          ∑ i : Fin (2 ^ h), threeBranchP W A h B_a T_a c_a (E i)) = T_a) := by
  have hBpos : 0 < B_a := by linarith
  have h2h : (0 : ℚ) < (2 : ℚ) ^ h := by positivity
  have h2WA : (0 : ℚ) < (2 : ℚ) ^ (W + A) := by positivity
  have h2WAh : (0 : ℚ) < (2 : ℚ) ^ (W + A + h) := by positivity
  constructor
  · -- Choose k large enough that B_a ≤ 2^k * (2 * τ)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, B_a / (2 * τ) ≤ (2 : ℚ) ^ k := by
      obtain ⟨k, hk⟩ := exists_nat_gt (B_a / (2 * τ))
      refine ⟨k, le_trans hk.le ?_⟩
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    set x : ℚ := (2 : ℚ) ^ k * ((2 * T_a - 4 * τ) / B_a)
    have hx_ge : 1 < x := by
      have h1 : 2 * τ < 2 * T_a - 4 * τ := by linarith
      have h2 : B_a / (2 * τ) ≤ (2 : ℚ) ^ k := hk
      have h3 : B_a ≤ (2 : ℚ) ^ k * (2 * τ) := by
        rwa [div_le_iff₀ (by positivity)] at h2
      have h4 : B_a < (2 : ℚ) ^ k * (2 * T_a - 4 * τ) := by
        calc B_a ≤ (2 : ℚ) ^ k * (2 * τ) := h3
          _ < (2 : ℚ) ^ k * (2 * T_a - 4 * τ) := mul_lt_mul_of_pos_left h1 h2k_pos
      unfold x
      rw [mul_div_assoc', one_lt_div hBpos]
      exact h4
    set m : ℕ := Int.toNat ⌊x⌋
    have hfl_pos : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx_ge.le)
    have hm_eq : (m : ℚ) = (⌊x⌋ : ℚ) := by
      have hnn : 0 ≤ ⌊x⌋ := by omega
      exact_mod_cast Int.toNat_of_nonneg hnn
    refine ⟨m, k, ?_⟩
    dsimp only
    have hm_pos : (0 : ℚ) < (m : ℚ) := by
      rw [hm_eq]; exact_mod_cast (show (0 : ℤ) < ⌊x⌋ by omega)
    have hfl_le : (m : ℚ) ≤ x := by rw [hm_eq]; exact Int.floor_le x
    have hfl_gt : x - 1 < (m : ℚ) := by rw [hm_eq]; linarith [Int.lt_floor_add_one x]
    have hc_pos : 0 < (m : ℚ) / (2 : ℚ) ^ k := div_pos hm_pos h2k_pos
    have hc_le_target : (m : ℚ) / (2 : ℚ) ^ k ≤ (2 * T_a - 4 * τ) / B_a := by
      rw [div_le_iff₀ h2k_pos]
      simpa [x, mul_comm] using hfl_le
    have hc_le1 : (m : ℚ) / (2 : ℚ) ^ k ≤ 1 := by
      have : (2 * T_a - 4 * τ) / B_a ≤ 1 := by
        rw [div_le_one hBpos]; linarith
      linarith
    have hc_ge : (2 * T_a - 6 * τ) / B_a ≤ (m : ℚ) / (2 : ℚ) ^ k := by
      have hstep : B_a / (2 : ℚ) ^ k ≤ 2 * τ := by
        rw [div_le_iff₀ h2k_pos]
        have := (div_le_iff₀ (by positivity : (0 : ℚ) < 2 * τ)).mp hk
        linarith
      have h1 : (2 * T_a - 4 * τ) / B_a - 1 / (2 : ℚ) ^ k < (m : ℚ) / (2 : ℚ) ^ k := by
        have hlt := div_lt_div_of_pos_right hfl_gt h2k_pos
        rw [sub_div] at hlt
        have hxdiv : x / (2 : ℚ) ^ k = (2 * T_a - 4 * τ) / B_a := by
          unfold x; field_simp [ne_of_gt h2k_pos]
        rw [hxdiv] at hlt
        exact hlt
      have h2 : 1 / (2 : ℚ) ^ k ≤ 2 * τ / B_a := by
        rw [div_le_div_iff₀ h2k_pos hBpos]
        have := (div_le_iff₀ (by positivity : (0 : ℚ) < 2 * τ)).mp hk
        linarith
      have h3 : (2 * T_a - 6 * τ) / B_a = (2 * T_a - 4 * τ) / B_a - 2 * τ / B_a := by ring
      linarith
    have hmul_hi : ((m : ℚ) / (2 : ℚ) ^ k) * B_a ≤ 2 * T_a - 4 * τ := by
      have := mul_le_mul_of_nonneg_right hc_le_target hBpos.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hBpos)] at this
    have hmul_lo : 2 * T_a - 6 * τ ≤ ((m : ℚ) / (2 : ℚ) ^ k) * B_a := by
      have := mul_le_mul_of_nonneg_right hc_ge hBpos.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hBpos)] at this
    exact ⟨hc_pos, hc_le1, by linarith, by linarith⟩
  · intro c_a hc0 hc1 hlo hhi
    constructor
    · intro i
      unfold threeBranchP
      have hEi := abs_le.mp (hE i)
      have hcE_lo : -(τ / (2 : ℚ) ^ h) / 2 ≤ c_a * E i / 2 := by nlinarith
      have hcE_hi : c_a * E i / 2 ≤ (τ / (2 : ℚ) ^ h) / 2 := by nlinarith
      have hinner_lo : (3 / 2 : ℚ) * (τ / (2 : ℚ) ^ h) ≤
          (T_a - c_a * B_a / 2) / (2 : ℚ) ^ h - c_a * E i / 2 := by
        have h1 : 2 * (τ / (2 : ℚ) ^ h) ≤ (T_a - c_a * B_a / 2) / (2 : ℚ) ^ h := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hlo h2h.le
        linarith
      have hinner_hi : (T_a - c_a * B_a / 2) / (2 : ℚ) ^ h - c_a * E i / 2 ≤
          (7 / 2 : ℚ) * (τ / (2 : ℚ) ^ h) := by
        have h1 : (T_a - c_a * B_a / 2) / (2 : ℚ) ^ h ≤ 3 * (τ / (2 : ℚ) ^ h) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hhi h2h.le
        linarith
      constructor
      · have hpos_inner : 0 < (T_a - c_a * B_a / 2) / (2 : ℚ) ^ h - c_a * E i / 2 := by
          have : 0 < (3 / 2 : ℚ) * (τ / (2 : ℚ) ^ h) := by positivity
          linarith
        exact mul_pos (by positivity) hpos_inner
      · have hpow_split : (2 : ℚ) ^ (W + A + h) = (2 : ℚ) ^ (W + A) * (2 : ℚ) ^ h := by
          rw [pow_add]
        have hbound : 4 * (2 : ℚ) ^ (W + A + h) * ((7 / 2 : ℚ) * (τ / (2 : ℚ) ^ h)) =
            14 * (2 : ℚ) ^ (W + A) * τ := by
          rw [hpow_split]
          field_simp [ne_of_gt h2h]
          ring
        have hlt1 : 14 * (2 : ℚ) ^ (W + A) * τ < 1 := by
          have : 0 < 2 * (2 : ℚ) ^ (W + A) * τ := by positivity
          linarith
        have hmul := mul_le_mul_of_nonneg_left hinner_hi (show 0 ≤ 4 * (2 : ℚ) ^ (W + A + h) by positivity)
        linarith
    · unfold threeBranchP
      have hsum : ∑ i : Fin (2 ^ h),
          4 * (2 : ℚ) ^ (W + A + h) * ((T_a - c_a * B_a / 2) / (2 : ℚ) ^ h - c_a * E i / 2) =
          4 * (2 : ℚ) ^ (W + A + h) * ((T_a - c_a * B_a / 2) - c_a * (∑ i : Fin (2 ^ h), E i) / 2) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1
        have hc1 : ∑ _i : Fin (2 ^ h), (T_a - c_a * B_a / 2) / (2 : ℚ) ^ h =
            T_a - c_a * B_a / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          field_simp [ne_of_gt h2h]
        have hc2 : ∑ i : Fin (2 ^ h), c_a * E i / 2 = c_a * (∑ i : Fin (2 ^ h), E i) / 2 := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
        rw [hc1, hc2]
      rw [hsum]
      field_simp [ne_of_gt h2WAh]
      ring

private lemma freq_equalization (W D₀ L F : ℕ) (z : ℚ)
    (hL : 1 ≤ L) (hF : 1 ≤ F) (hz : 0 < z)
    (hD₀ : 4 * (2 : ℚ) ^ W * (L : ℚ) * (F : ℚ) ≤ (2 : ℚ) ^ D₀) :
    0 ≤ freqBranch3P W D₀ L F z ∧
    freqBranch3P W D₀ L F z ≤ 1 ∧
    (F : ℚ) * freqTargetT D₀ L F z +
      (1 / 4 : ℚ) * (((2 : ℚ) ^ W * (L : ℚ))⁻¹ * freqBranch3P W D₀ L F z) =
      z / (L : ℚ) := by
  have hLpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (show 0 < L by omega)
  have hFpos : (0 : ℚ) < (F : ℚ) := by exact_mod_cast (show 0 < F by omega)
  have h2W : (0 : ℚ) < (2 : ℚ) ^ W := by positivity
  have h2D : (0 : ℚ) < (2 : ℚ) ^ D₀ := by positivity
  have hfl_le : ((⌊(2 : ℚ) ^ D₀ * z / ((L : ℚ) * (F : ℚ))⌋ : ℤ) : ℚ) ≤
      (2 : ℚ) ^ D₀ * z / ((L : ℚ) * (F : ℚ)) := Int.floor_le _
  have hfl_gt : (2 : ℚ) ^ D₀ * z / ((L : ℚ) * (F : ℚ)) - 1 <
      ((⌊(2 : ℚ) ^ D₀ * z / ((L : ℚ) * (F : ℚ))⌋ : ℤ) : ℚ) := by
    linarith [Int.lt_floor_add_one ((2 : ℚ) ^ D₀ * z / ((L : ℚ) * (F : ℚ)))]
  have hFT_le : (F : ℚ) * freqTargetT D₀ L F z ≤ z / (L : ℚ) := by
    unfold freqTargetT
    have h1 := mul_le_mul_of_nonneg_left hfl_le hFpos.le
    have h2 := div_le_div_of_nonneg_right h1 h2D.le
    rw [← mul_div_assoc'] at h2
    have hsimp : (F : ℚ) * ((2 : ℚ) ^ D₀ * z / ((L : ℚ) * (F : ℚ))) / (2 : ℚ) ^ D₀ = z / (L : ℚ) := by
      field_simp [ne_of_gt hLpos, ne_of_gt hFpos, ne_of_gt h2D]
    linarith
  have hgap_lt : z / (L : ℚ) - (F : ℚ) * freqTargetT D₀ L F z < (F : ℚ) / (2 : ℚ) ^ D₀ := by
    unfold freqTargetT
    have h1 := mul_lt_mul_of_pos_left hfl_gt hFpos
    have h2 := div_lt_div_of_pos_right h1 h2D
    have hsimp : (F : ℚ) * ((2 : ℚ) ^ D₀ * z / ((L : ℚ) * (F : ℚ)) - 1) / (2 : ℚ) ^ D₀ =
        z / (L : ℚ) - (F : ℚ) / (2 : ℚ) ^ D₀ := by
      field_simp [ne_of_gt hLpos, ne_of_gt hFpos, ne_of_gt h2D]
    have hrhs : (F : ℚ) * ((⌊(2 : ℚ) ^ D₀ * z / ((L : ℚ) * (F : ℚ))⌋ : ℤ) : ℚ) / (2 : ℚ) ^ D₀ =
        (F : ℚ) * (((⌊(2 : ℚ) ^ D₀ * z / ((L : ℚ) * (F : ℚ))⌋ : ℤ) : ℚ) / (2 : ℚ) ^ D₀) := by ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold freqBranch3P
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hFT_le)
  · unfold freqBranch3P
    have hmul := mul_le_mul_of_nonneg_left hgap_lt.le
      (show 0 ≤ 4 * (2 : ℚ) ^ W * (L : ℚ) by positivity)
    have hbound : 4 * (2 : ℚ) ^ W * (L : ℚ) * ((F : ℚ) / (2 : ℚ) ^ D₀) ≤ 1 := by
      rw [mul_div_assoc', div_le_one h2D]
      linarith
    linarith
  · unfold freqBranch3P
    field_simp [ne_of_gt h2W, ne_of_gt hLpos]
    ring

public theorem t05_three_branch_signed_error_calibration :
    (∀ (W A h : ℕ) (B_a T_a τ : ℚ) (E : Fin (2 ^ h) → ℚ),
      0 < τ →
      16 * (2 : ℚ) ^ (W + A) * τ ≤ 1 →
      4 * τ < T_a →
      T_a ≤ B_a / 4 →
      (∀ i : Fin (2 ^ h), |E i| ≤ τ / (2 : ℚ) ^ h) →
      (∃ m k : ℕ,
        let c_a : ℚ := (m : ℚ) / (2 : ℚ) ^ k
        0 < c_a ∧ c_a ≤ 1 ∧ 2 * τ ≤ T_a - c_a * B_a / 2 ∧ T_a - c_a * B_a / 2 ≤ 3 * τ) ∧
      (∀ c_a : ℚ,
        0 < c_a → c_a ≤ 1 →
        2 * τ ≤ T_a - c_a * B_a / 2 → T_a - c_a * B_a / 2 ≤ 3 * τ →
        (∀ i : Fin (2 ^ h),
          0 < threeBranchP W A h B_a T_a c_a (E i) ∧
          threeBranchP W A h B_a T_a c_a (E i) < 1) ∧
        (1 / 2 : ℚ) * (c_a * (B_a + ∑ i : Fin (2 ^ h), E i)) +
          (1 / 4 : ℚ) * (((2 : ℚ) ^ (W + A + h))⁻¹ *
            ∑ i : Fin (2 ^ h), threeBranchP W A h B_a T_a c_a (E i)) = T_a)) ∧
    (∀ (W D₀ L F : ℕ) (z : ℚ),
      1 ≤ L → 1 ≤ F → 0 < z →
      4 * (2 : ℚ) ^ W * (L : ℚ) * (F : ℚ) ≤ (2 : ℚ) ^ D₀ →
      0 ≤ freqBranch3P W D₀ L F z ∧
      freqBranch3P W D₀ L F z ≤ 1 ∧
      (F : ℚ) * freqTargetT D₀ L F z +
        (1 / 4 : ℚ) * (((2 : ℚ) ^ W * (L : ℚ))⁻¹ * freqBranch3P W D₀ L F z) =
        z / (L : ℚ)) :=
  ⟨threeBranch_calibration, freq_equalization⟩

end FixedGateEQP
