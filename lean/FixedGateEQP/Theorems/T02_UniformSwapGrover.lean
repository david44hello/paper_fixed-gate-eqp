-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.Basic
import Mathlib.Tactic

/-!
# Proof of Target 2: Flagged Uniform Mass, Operator-Level Grover Reflection, and Exact SWAP Test
-/

namespace FixedGateEQP

open scoped BigOperators

private lemma flagged_uniform_bounds (N w b : ℕ) (hN : 1 ≤ N) (hb : 1 ≤ b)
    (hle : N ≤ 2 ^ w) (hmin : (N = 1 ∧ w = 0) ∨ 2 ^ (w - 1) < N) :
    1 - ((2 : ℝ)⁻¹) ^ b ≤ flaggedUniformMass N w b ∧
    flaggedUniformMass N w b ≤ 1 ∧
    ∃ m : ℤ, flaggedUniformMassQ N w b / (N : ℚ) = (m : ℚ) / (2 : ℚ) ^ (b * w) := by
  have h2w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have hleR : (N : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast hle
  have hratio_le : (N : ℝ) / (2 : ℝ) ^ w ≤ 1 := (div_le_one h2w_pos).mpr hleR
  have hsub_nonneg : 0 ≤ 1 - (N : ℝ) / (2 : ℝ) ^ w := sub_nonneg.mpr hratio_le
  have hsub_le_half : 1 - (N : ℝ) / (2 : ℝ) ^ w ≤ (2 : ℝ)⁻¹ := by
    rcases hmin with ⟨rfl, rfl⟩ | hgt
    · norm_num
    · have hw : 1 ≤ w := by
        by_contra h
        push Not at h
        have hw0 : w = 0 := by omega
        subst hw0
        simp at hle hgt
        omega
      have h2 : (2 : ℝ) ^ w = 2 * (2 : ℝ) ^ (w - 1) := by
        obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le' hw
        simp [pow_succ, mul_comm]
      have hgtR : (2 : ℝ) ^ (w - 1) < (N : ℝ) := by exact_mod_cast hgt
      have hhalf : (2 : ℝ)⁻¹ ≤ (N : ℝ) / (2 : ℝ) ^ w := by
        rw [h2, le_div_iff₀ (by positivity)]
        linarith
      linarith
  have hpow_le : (1 - (N : ℝ) / (2 : ℝ) ^ w) ^ b ≤ ((2 : ℝ)⁻¹) ^ b :=
    pow_le_pow_left₀ hsub_nonneg hsub_le_half b
  have hpow_nonneg : 0 ≤ (1 - (N : ℝ) / (2 : ℝ) ^ w) ^ b := pow_nonneg hsub_nonneg b
  refine ⟨?_, ?_, ?_⟩
  · unfold flaggedUniformMass; linarith
  · unfold flaggedUniformMass; linarith
  · refine ⟨∑ j ∈ Finset.range b, ((2 : ℤ) ^ w - (N : ℤ)) ^ j * ((2 : ℤ) ^ w) ^ (b - 1 - j), ?_⟩
    unfold flaggedUniformMassQ
    have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have h2q : ((2 : ℚ) ^ w) ≠ 0 := by positivity
    have hgeom : (1 - (1 - (N : ℚ) / (2 : ℚ) ^ w) ^ b) =
        ((N : ℚ) / (2 : ℚ) ^ w) * ∑ j ∈ Finset.range b, (1 - (N : ℚ) / (2 : ℚ) ^ w) ^ j := by
      have h := geom_sum_mul (1 - (N : ℚ) / (2 : ℚ) ^ w) b
      have hsub : (1 - (N : ℚ) / (2 : ℚ) ^ w) - 1 = -((N : ℚ) / (2 : ℚ) ^ w) := by ring
      rw [hsub] at h
      linarith
    rw [hgeom]
    have hdiv : ((N : ℚ) / (2 : ℚ) ^ w * ∑ j ∈ Finset.range b, (1 - (N : ℚ) / (2 : ℚ) ^ w) ^ j) / (N : ℚ) =
        (∑ j ∈ Finset.range b, (1 - (N : ℚ) / (2 : ℚ) ^ w) ^ j) / (2 : ℚ) ^ w := by
      field_simp [hNq, h2q]
    rw [hdiv]
    have h2bw : (2 : ℚ) ^ (b * w) = ((2 : ℚ) ^ w) ^ b := by
      rw [mul_comm, pow_mul]
    rw [h2bw, div_eq_div_iff h2q (pow_ne_zero b h2q)]
    have hbp : ((2 : ℚ) ^ w) ^ b = (2 : ℚ) ^ w * ((2 : ℚ) ^ w) ^ (b - 1) := by
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
      simp [pow_succ, mul_comm]
    rw [hbp]
    push_cast
    have hterm : ∀ j ∈ Finset.range b,
        ((2 : ℚ) ^ w) ^ (b - 1) * (1 - (N : ℚ) / (2 : ℚ) ^ w) ^ j =
          ((2 : ℚ) ^ w - (N : ℚ)) ^ j * ((2 : ℚ) ^ w) ^ (b - 1 - j) := by
      intro j hj
      have hjle : j ≤ b - 1 := by
        have := Finset.mem_range.mp hj
        omega
      have hsplit : ((2 : ℚ) ^ w) ^ (b - 1) = ((2 : ℚ) ^ w) ^ j * ((2 : ℚ) ^ w) ^ (b - 1 - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjle]
      rw [hsplit]
      have hmul : ((2 : ℚ) ^ w) ^ j * (1 - (N : ℚ) / (2 : ℚ) ^ w) ^ j =
          ((2 : ℚ) ^ w - (N : ℚ)) ^ j := by
        rw [← mul_pow]
        congr 1
        field_simp [h2q]
      calc
        ((2 : ℚ) ^ w) ^ j * ((2 : ℚ) ^ w) ^ (b - 1 - j) * (1 - (N : ℚ) / (2 : ℚ) ^ w) ^ j
            = (((2 : ℚ) ^ w) ^ j * (1 - (N : ℚ) / (2 : ℚ) ^ w) ^ j) * ((2 : ℚ) ^ w) ^ (b - 1 - j) := by ring
        _ = ((2 : ℚ) ^ w - (N : ℚ)) ^ j * ((2 : ℚ) ^ w) ^ (b - 1 - j) := by rw [hmul]
    calc
      (∑ x ∈ Finset.range b, (1 - (N : ℚ) / (2 : ℚ) ^ w) ^ x) * ((2 : ℚ) ^ w * ((2 : ℚ) ^ w) ^ (b - 1))
          = (2 : ℚ) ^ w * ∑ x ∈ Finset.range b, ((2 : ℚ) ^ w) ^ (b - 1) * (1 - (N : ℚ) / (2 : ℚ) ^ w) ^ x := by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x _; ring
      _ = (2 : ℚ) ^ w * ∑ x ∈ Finset.range b, ((2 : ℚ) ^ w - (N : ℚ)) ^ x * ((2 : ℚ) ^ w) ^ (b - 1 - x) := by
            congr 1; exact Finset.sum_congr rfl hterm
      _ = (∑ x ∈ Finset.range b, ((2 : ℚ) ^ w - (N : ℚ)) ^ x * ((2 : ℚ) ^ w) ^ (b - 1 - x)) * (2 : ℚ) ^ w := by
            ring

private lemma groverBoost_sin_sq (θ : ℝ) :
    groverBoost (Real.sin θ ^ 2) = Real.sin (3 * θ) ^ 2 := by
  unfold groverBoost
  rw [Real.sin_three_mul]
  ring

private lemma vecInner_self {D : ℕ} (x : Fin D → ℂ) :
    vecInner x x = (vecNormSq x : ℂ) := by
  unfold vecInner vecNormSq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

private lemma vecInner_mulVec_left {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (x y : Fin D → ℂ) :
    vecInner (A.mulVec x) y = vecInner x (A.conjTranspose.mulVec y) := by
  unfold vecInner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma grover_operator_identity {D : ℕ} (U : Matrix (Fin D) (Fin D) ℂ) (v₀ : Fin D → ℂ)
    (S : Finset (Fin D)) (hU1 : U.conjTranspose * U = 1) (hU2 : U * U.conjTranspose = 1)
    (hv₀ : vecNormSq v₀ = 1) :
    vecNormSq (projSubspace S (groverStep U v₀ S)) =
      groverBoost (vecNormSq (projSubspace S (U.mulVec v₀))) := by
  set ψ : Fin D → ℂ := U.mulVec v₀
  set p : ℝ := vecNormSq (projSubspace S ψ)
  have hψ_norm : vecNormSq ψ = 1 := by
    have h1 : (vecNormSq ψ : ℂ) = (vecNormSq v₀ : ℂ) := by
      rw [← vecInner_self, ← vecInner_self]
      rw [vecInner_mulVec_left, Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
    have h2 : vecNormSq ψ = vecNormSq v₀ := by exact_mod_cast h1
    rw [h2, hv₀]
  have hinner_refl : vecInner v₀ (U.conjTranspose.mulVec (reflSubspace S ψ)) = ((1 - 2 * p : ℝ) : ℂ) := by
    rw [← vecInner_mulVec_left]
    change vecInner ψ (reflSubspace S ψ) = ((1 - 2 * p : ℝ) : ℂ)
    have hsplit : vecInner ψ (reflSubspace S ψ) =
        (∑ i ∈ S, star (ψ i) * (-ψ i)) + (∑ i ∈ Sᶜ, star (ψ i) * ψ i) := by
      unfold vecInner reflSubspace
      rw [← Finset.sum_add_sum_compl S]
      congr 1
      · apply Finset.sum_congr rfl; intro i hi; simp [hi]
      · apply Finset.sum_congr rfl; intro i hi; simp [Finset.mem_compl.mp hi]
    have hnorm_split : (vecNormSq ψ : ℂ) =
        (∑ i ∈ S, star (ψ i) * ψ i) + (∑ i ∈ Sᶜ, star (ψ i) * ψ i) := by
      rw [← vecInner_self]
      unfold vecInner
      rw [← Finset.sum_add_sum_compl S]
    have hp_eq : (p : ℂ) = ∑ i ∈ S, star (ψ i) * ψ i := by
      change (vecNormSq (projSubspace S ψ) : ℂ) = _
      rw [← vecInner_self]
      unfold vecInner projSubspace
      rw [← Finset.sum_add_sum_compl S]
      have hz : ∑ x ∈ Sᶜ, star (if x ∈ S then ψ x else 0) * (if x ∈ S then ψ x else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x hx; simp [Finset.mem_compl.mp hx]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl; intro x hx; simp [hx]
    have hneg : ∑ i ∈ S, star (ψ i) * (-ψ i) = -(∑ i ∈ S, star (ψ i) * ψ i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsplit, hneg]
    push_cast
    rw [hp_eq]
    have h1 : (1 : ℂ) = (vecNormSq ψ : ℂ) := by rw [hψ_norm]; norm_num
    rw [h1, hnorm_split]
    ring
  have hstep : groverStep U v₀ S = fun i =>
      if i ∈ S then ((3 - 4 * p : ℝ) : ℂ) * ψ i else ((1 - 4 * p : ℝ) : ℂ) * ψ i := by
    unfold groverStep reflVec
    rw [hinner_refl, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
    ext i
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, reflSubspace]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; push_cast; ring
    · simp only [hi, ↓reduceIte]; push_cast; ring
  have hproj : projSubspace S (groverStep U v₀ S) = ((3 - 4 * p : ℝ) : ℂ) • projSubspace S ψ := by
    rw [hstep]
    ext i
    unfold projSubspace
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hproj]
  unfold vecNormSq groverBoost
  have hsum : ∑ i : Fin D, ‖(((3 - 4 * p : ℝ) : ℂ) • projSubspace S ψ) i‖ ^ 2 =
      (3 - 4 * p) ^ 2 * ∑ i : Fin D, ‖projSubspace S ψ i‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  rw [hsum]
  change (3 - 4 * p) ^ 2 * p = p * (3 - 4 * p) ^ 2
  ring

private lemma swap_test_calibration {D : ℕ} (ψ₁ ψ₂ : Fin D → ℂ)
    (h₁ : vecNormSq ψ₁ = 1) (_h₂ : vecNormSq ψ₂ = 1) :
    (ψ₁ = ψ₂ → groverBoost (swapTrialProb ψ₁ ψ₂) = 0) ∧
    (vecInner ψ₁ ψ₂ = 0 → groverBoost (swapTrialProb ψ₁ ψ₂) = 1) := by
  constructor
  · rintro rfl
    unfold swapTrialProb groverBoost
    rw [vecInner_self, h₁]
    norm_num
  · intro horth
    unfold swapTrialProb groverBoost
    rw [horth]
    norm_num

public theorem t02_flagged_uniform_grover_and_swap_test :
    (∀ (N w b : ℕ),
      1 ≤ N → 1 ≤ b → N ≤ 2 ^ w → ((N = 1 ∧ w = 0) ∨ 2 ^ (w - 1) < N) →
      1 - ((2 : ℝ)⁻¹) ^ b ≤ flaggedUniformMass N w b ∧
      flaggedUniformMass N w b ≤ 1 ∧
      ∃ m : ℤ, flaggedUniformMassQ N w b / (N : ℚ) = (m : ℚ) / (2 : ℚ) ^ (b * w)) ∧
    groverBoost 0 = 0 ∧
    groverBoost (1 / 4) = 1 ∧
    (∀ θ : ℝ, groverBoost (Real.sin θ ^ 2) = Real.sin (3 * θ) ^ 2) ∧
    (∀ {D : ℕ} (U : Matrix (Fin D) (Fin D) ℂ) (v₀ : Fin D → ℂ) (S : Finset (Fin D)),
      U.conjTranspose * U = 1 →
      U * U.conjTranspose = 1 →
      vecNormSq v₀ = 1 →
      vecNormSq (projSubspace S (groverStep U v₀ S)) =
        groverBoost (vecNormSq (projSubspace S (U.mulVec v₀)))) ∧
    (∀ {D : ℕ} (ψ₁ ψ₂ : Fin D → ℂ),
      vecNormSq ψ₁ = 1 →
      vecNormSq ψ₂ = 1 →
      (ψ₁ = ψ₂ → groverBoost (swapTrialProb ψ₁ ψ₂) = 0) ∧
      (vecInner ψ₁ ψ₂ = 0 → groverBoost (swapTrialProb ψ₁ ψ₂) = 1)) :=
  ⟨flagged_uniform_bounds, by norm_num [groverBoost], by norm_num [groverBoost],
    groverBoost_sin_sq, @grover_operator_identity, @swap_test_calibration⟩

end FixedGateEQP
