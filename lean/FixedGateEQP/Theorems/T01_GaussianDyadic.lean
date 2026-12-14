-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.Basic
import Mathlib.Tactic

/-!
# Proof of Target 1: Eighth-Root Phase and Gaussian-Dyadic `G_red` Reduction (Lemma 2.1, Appendix A)
-/

namespace FixedGateEQP

open scoped BigOperators

private lemma ePhase_one_eighth :
    ePhase (1 / 8) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 8 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  field_simp [hsq]
  push_cast
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination ((1 + Complex.I) / 2) * h2

private lemma ePhase_neg_one_eighth :
    ePhase (-1 / 8) = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-1 / 8 : ℝ) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  field_simp [hsq]
  push_cast
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination ((1 - Complex.I) / 2) * h2

private lemma gRed_formula :
    G_red = (1 + Complex.I)⁻¹ • Matrix.of ![![1, 1], ![1, -1]] := by
  unfold G_red H_gate
  rw [ePhase_neg_one_eighth, smul_smul]
  congr 1
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  have h1i : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp [hsq, h1i]
  linear_combination -h2 - Complex.I_sq

private lemma hGate_unitary : H_gate.conjTranspose * H_gate = 1 := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H_gate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    field_simp [hsq] <;>
    linear_combination -h2

private lemma sGate_unitary : S_gate.conjTranspose * S_gate = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S_gate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma gRed_unitary : G_red.conjTranspose * G_red = 1 := by
  rw [gRed_formula]
  have h1i : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h1ic : (1 - Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    field_simp [h1i, h1ic] <;>
    try rw [div_eq_iff (show (1 + -Complex.I : ℂ) ≠ 0 by simpa [sub_eq_add_neg] using h1ic)]
  all_goals ring_nf
  all_goals try simp [Complex.I_sq]
  all_goals norm_num

private lemma hs_cube_eq :
    (H_gate * S_gate) ^ 3 = ePhase (1 / 8) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [ePhase_one_eighth, pow_succ, pow_succ, pow_one]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H_gate, S_gate, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hsq] <;>
    ring_nf <;>
    simp only [Complex.I_sq, Complex.I_pow_three] <;>
    ring_nf <;>
    try linear_combination -(1 + Complex.I) * h2

private lemma gauss_norm_eq (a : GaussianInt) : a.norm = a.re * a.re + a.im * a.im := by
  simp [Zsqrtd.norm_def]

private lemma gaussOnePlusI_dvd_iff (a : GaussianInt) :
    gaussOnePlusI ∣ a ↔ a.norm % 2 = 0 := by
  rw [gauss_norm_eq]
  constructor
  · rintro ⟨q, hq⟩
    have hre : a.re = q.re - q.im := by
      have := congrArg Zsqrtd.re hq
      simp [gaussOnePlusI] at this
      omega
    have him : a.im = q.re + q.im := by
      have := congrArg Zsqrtd.im hq
      simp [gaussOnePlusI] at this
      omega
    rw [hre, him]
    have hcalc : (q.re - q.im) * (q.re - q.im) + (q.re + q.im) * (q.re + q.im) =
        2 * (q.re * q.re + q.im * q.im) := by ring
    rw [hcalc]
    omega
  · intro hmod
    have hpar : (a.re + a.im) % 2 = 0 := by
      have h1 : a.re * a.re % 2 = a.re % 2 := by
        rcases Int.emod_two_eq_zero_or_one a.re with h | h <;>
          simp [Int.mul_emod, h]
      have h2 : a.im * a.im % 2 = a.im % 2 := by
        rcases Int.emod_two_eq_zero_or_one a.im with h | h <;>
          simp [Int.mul_emod, h]
      omega
    refine ⟨⟨(a.re + a.im) / 2, (a.im - a.re) / 2⟩, ?_⟩
    ext
    · simp [gaussOnePlusI]
      omega
    · simp [gaussOnePlusI]
      omega

private lemma not_gaussOnePlusI_dvd_iff (a : GaussianInt) :
    ¬ (gaussOnePlusI ∣ a) ↔ a.norm % 2 = 1 := by
  rw [gaussOnePlusI_dvd_iff]
  rcases Int.emod_two_eq_zero_or_one a.norm with h | h <;> simp [h]

private lemma odd_count_even (M k : ℕ) (a : Fin M → GaussianInt) (hk : 1 ≤ k)
    (hsum : (∑ j : Fin M, (a j).norm) = (2 : ℤ) ^ k) :
    Even (Finset.univ.filter (fun j : Fin M => (a j).norm % 2 = 1)).card := by
  have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ k := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ]
    exact dvd_mul_left 2 _
  have hsum_mod : (∑ j : Fin M, (a j).norm) % 2 = 0 := by
    rw [hsum]
    exact Int.emod_eq_zero_of_dvd h2dvd
  have hcard_mod :
      ((Finset.univ.filter (fun j : Fin M => (a j).norm % 2 = 1)).card : ℤ) % 2 =
        (∑ j : Fin M, (a j).norm) % 2 := by
    have h1 : (∑ j : Fin M, (a j).norm) % 2 = (∑ j : Fin M, ((a j).norm % 2)) % 2 := by
      rw [Finset.sum_int_mod]
    rw [h1]
    have h2 : (∑ j : Fin M, ((a j).norm % 2)) =
        ((Finset.univ.filter (fun j : Fin M => (a j).norm % 2 = 1)).card : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M => (a j).norm % 2 = 1)]
      have hzero : ∑ x ∈ Finset.univ.filter (fun j : Fin M => ¬ (a j).norm % 2 = 1),
          (a x).norm % 2 = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases Int.emod_two_eq_zero_or_one (a x).norm with h | h
        · exact h
        · exact absurd h hx
      rw [hzero, add_zero]
      calc
        ∑ x ∈ Finset.univ.filter (fun j : Fin M => (a j).norm % 2 = 1), (a x).norm % 2
            = ∑ _x ∈ Finset.univ.filter (fun j : Fin M => (a j).norm % 2 = 1), (1 : ℤ) := by
              apply Finset.sum_congr rfl
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact hx
        _ = ((Finset.univ.filter (fun j : Fin M => (a j).norm % 2 = 1)).card : ℤ) := by
              simp
    rw [h2]
  rw [hsum_mod] at hcard_mod
  have hnat : (Finset.univ.filter (fun j : Fin M => (a j).norm % 2 = 1)).card % 2 = 0 := by
    omega
  exact Nat.even_iff.mpr hnat

private lemma gaussOnePlusI_sq_dvd_of_even_parts (z : GaussianInt)
    (hre : z.re % 2 = 0) (him : z.im % 2 = 0) : gaussOnePlusI ^ 2 ∣ z := by
  refine ⟨⟨z.im / 2, -(z.re / 2)⟩, ?_⟩
  have hsq : gaussOnePlusI ^ 2 = ⟨0, 2⟩ := by
    rw [sq]
    ext <;> simp [gaussOnePlusI]
  rw [hsq]
  ext
  · simp; omega
  · simp; omega

private lemma gauss_odd_pairing (a₁ a₂ : GaussianInt)
    (h₁ : ¬ (gaussOnePlusI ∣ a₁)) (h₂ : ¬ (gaussOnePlusI ∣ a₂)) :
    ∃ s : Fin 2,
      gaussOnePlusI ^ 2 ∣ (a₁ + gaussI ^ s.val * a₂) ∧
      gaussOnePlusI ^ 2 ∣ (a₁ - gaussI ^ s.val * a₂) := by
  have hm₁ : (a₁.re + a₁.im) % 2 = 1 := by
    have hn := (not_gaussOnePlusI_dvd_iff a₁).mp h₁
    rw [gauss_norm_eq] at hn
    have hr : a₁.re * a₁.re % 2 = a₁.re % 2 := by
      rcases Int.emod_two_eq_zero_or_one a₁.re with h | h <;> simp [Int.mul_emod, h]
    have hi : a₁.im * a₁.im % 2 = a₁.im % 2 := by
      rcases Int.emod_two_eq_zero_or_one a₁.im with h | h <;> simp [Int.mul_emod, h]
    omega
  have hm₂ : (a₂.re + a₂.im) % 2 = 1 := by
    have hn := (not_gaussOnePlusI_dvd_iff a₂).mp h₂
    rw [gauss_norm_eq] at hn
    have hr : a₂.re * a₂.re % 2 = a₂.re % 2 := by
      rcases Int.emod_two_eq_zero_or_one a₂.re with h | h <;> simp [Int.mul_emod, h]
    have hi : a₂.im * a₂.im % 2 = a₂.im % 2 := by
      rcases Int.emod_two_eq_zero_or_one a₂.im with h | h <;> simp [Int.mul_emod, h]
    omega
  by_cases hre : a₁.re % 2 = a₂.re % 2
  · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
    · simp only [pow_zero, one_mul]
      apply gaussOnePlusI_sq_dvd_of_even_parts <;> simp <;> omega
    · simp only [pow_zero, one_mul]
      apply gaussOnePlusI_sq_dvd_of_even_parts <;> simp <;> omega
  · refine ⟨⟨1, by decide⟩, ?_, ?_⟩
    · simp only [pow_one]
      apply gaussOnePlusI_sq_dvd_of_even_parts
      · simp [gaussI]; omega
      · simp [gaussI]; omega
    · simp only [pow_one]
      apply gaussOnePlusI_sq_dvd_of_even_parts
      · simp [gaussI]; omega
      · simp [gaussI]; omega

public theorem t01_eighth_root_phase_and_gred_reduction :
    H_gate.conjTranspose * H_gate = 1 ∧
    S_gate.conjTranspose * S_gate = 1 ∧
    G_red.conjTranspose * G_red = 1 ∧
    (H_gate * S_gate) ^ 3 = ePhase (1 / 8) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    G_red = (1 + Complex.I)⁻¹ • Matrix.of ![![1, 1], ![1, -1]] ∧
    (∀ a : GaussianInt, ¬ (gaussOnePlusI ∣ a) ↔ a.norm % 2 = 1) ∧
    (∀ (M k : ℕ) (a : Fin M → GaussianInt),
      1 ≤ k →
      (∑ j : Fin M, (a j).norm) = (2 : ℤ) ^ k →
      Even (Finset.univ.filter (fun j : Fin M => (a j).norm % 2 = 1)).card) ∧
    (∀ (a₁ a₂ : GaussianInt),
      ¬ (gaussOnePlusI ∣ a₁) →
      ¬ (gaussOnePlusI ∣ a₂) →
      ∃ s : Fin 2,
        gaussOnePlusI ^ 2 ∣ (a₁ + gaussI ^ s.val * a₂) ∧
        gaussOnePlusI ^ 2 ∣ (a₁ - gaussI ^ s.val * a₂)) :=
  ⟨hGate_unitary, sGate_unitary, gRed_unitary, hs_cube_eq, gRed_formula,
    not_gaussOnePlusI_dvd_iff, odd_count_even, gauss_odd_pairing⟩

end FixedGateEQP
