-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.Basic
import Mathlib.Tactic

/-!
# Proof of Target 3: Exact Joint Dyadic Fourier Block and LCU Correction (Theorem 3.1)
-/

namespace FixedGateEQP

open scoped BigOperators

private lemma norm_ePhase (z : ℝ) : ‖ePhase z‖ = 1 := by
  unfold ePhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) = ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_charPhase (p : ℕ) (t : ZMod p) : ‖charPhase p t‖ = 1 :=
  norm_ePhase _

private lemma sum_charPhase_eq_zero (p : ℕ) [hp : Fact p.Prime] :
    (∑ s : ZMod p, charPhase p s) = 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  let ω : ℂ := ePhase (1 / (p : ℝ))
  have hω_pow : ∀ k : ℕ, ePhase ((k : ℝ) / (p : ℝ)) = ω ^ k := by
    intro k
    unfold ω ePhase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum_eq : (∑ s : ZMod p, charPhase p s) = ∑ k ∈ Finset.range p, ω ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
    rw [← Fin.sum_univ_eq_sum_range (fun k => ω ^ k) (m + 1)]
    apply Finset.sum_congr rfl
    intro s _
    exact hω_pow s.val
  rw [hsum_eq]
  have hω_ne : ω ≠ 1 := by
    intro h
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 / (p : ℝ) : ℝ) : ℂ) =
        ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hre : Real.cos (2 * Real.pi / (p : ℝ)) = 1 := by
      have h1 : Complex.re ω = 1 := by rw [h]; simp
      unfold ω ePhase at h1
      rw [harg, Complex.exp_ofReal_mul_I_re] at h1
      exact h1
    have hlt1 : 0 < 2 * Real.pi / (p : ℝ) := by positivity
    have hlt2 : 2 * Real.pi / (p : ℝ) < 2 * Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi / (p : ℝ)) < 1 := by
      by_cases hle : 2 * Real.pi / (p : ℝ) ≤ Real.pi
      · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hlt1.le, hle⟩ hlt1
        simpa using this
      · push Not at hle
        have hsym : Real.cos (2 * Real.pi / (p : ℝ)) = Real.cos (2 * Real.pi - 2 * Real.pi / (p : ℝ)) := by
          rw [Real.cos_two_pi_sub]
        rw [hsym]
        have hpos' : 0 < 2 * Real.pi - 2 * Real.pi / (p : ℝ) := by linarith
        have hle' : 2 * Real.pi - 2 * Real.pi / (p : ℝ) ≤ Real.pi := by linarith
        have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hpos'.le, hle'⟩ hpos'
        simpa using this
    linarith
  have hωp : ω ^ p = 1 := by
    rw [← hω_pow p]
    unfold ePhase
    rw [div_self hp0]
    have : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  have hgeom := geom_sum_mul ω p
  rw [hωp, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

private lemma zeroMeanShift_props (p : ℕ) [Fact p.Prime] (P : ZMod p → ℂ) :
    (∑ t : ZMod p, zeroMeanShift P t) = 0 ∧
    ∀ (ε : ℝ), 0 ≤ ε →
      (∀ t : ZMod p, ‖P t - charPhase p t‖ ≤ ε) →
      ∀ t : ZMod p, ‖zeroMeanShift P t - charPhase p t‖ ≤ ((p : ℝ) + 1) * ε := by
  constructor
  · unfold zeroMeanShift
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod p),
        (if x = 0 then P 0 - ∑ s : ZMod p, P s else P x) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), P x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [Finset.ne_of_mem_erase hx]
    rw [hrest]
    have htot := Finset.add_sum_erase Finset.univ P (Finset.mem_univ (0 : ZMod p))
    linear_combination htot
  · intro ε hε hP t
    unfold zeroMeanShift
    by_cases ht : t = 0
    · subst ht
      simp only [↓reduceIte]
      have hrew : P 0 - (∑ s : ZMod p, P s) - charPhase p 0 =
          (P 0 - charPhase p 0) - ∑ s : ZMod p, (P s - charPhase p s) := by
        rw [Finset.sum_sub_distrib, sum_charPhase_eq_zero p, sub_zero]
        ring
      rw [hrew]
      calc
        ‖(P 0 - charPhase p 0) - ∑ s : ZMod p, (P s - charPhase p s)‖
            ≤ ‖P 0 - charPhase p 0‖ + ‖∑ s : ZMod p, (P s - charPhase p s)‖ := norm_sub_le _ _
        _ ≤ ε + ∑ s : ZMod p, ‖P s - charPhase p s‖ := by
              gcongr
              · exact hP 0
              · exact norm_sum_le _ _
        _ ≤ ε + ∑ _s : ZMod p, ε := by
              gcongr with s _
              exact hP s
        _ = ((p : ℝ) + 1) * ε := by
              simp [ZMod.card]; ring
    · simp only [ht, ↓reduceIte]
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
      calc
        ‖P t - charPhase p t‖ ≤ ε := hP t
        _ ≤ ((p : ℝ) + 1) * ε := by nlinarith

private lemma lcu_bounds (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (hd : 1 ≤ d)
    (δ L α : ℝ) (φ : ZMod p → ℂ) (B : (Fin d → ZMod p) → (Fin d → ZMod p) → ℂ)
    (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hL : ((p ^ d : ℕ) : ℝ) ≤ L) (hα0 : 0 < α)
    (hα : |α - (1 - δ) / Real.sqrt ((p ^ d : ℕ) : ℝ)| ≤
      min (δ / (100 * L)) (δ ^ 2 / Real.sqrt ((p ^ d : ℕ) : ℝ)))
    (hφ : ∀ t : ZMod p, ‖φ t - charPhase p t‖ ≤ min ((δ / (100 * L)) / 2) (δ ^ 2))
    (hB : ∀ x y : Fin d → ZMod p,
      ‖B y x - (Real.sqrt ((p ^ d : ℕ) : ℝ))⁻¹ * charPhase p (dotProduct y x)‖ ≤
        δ / (100 * L)) :
    let N : ℕ := p ^ d
    (∀ x y : Fin d → ZMod p,
      ((1 - δ : ℝ) : ℂ) * B y x + (δ : ℂ) * lcuCorrectionEntry δ α φ B y x =
        jointFourierEntry α φ y x) ∧
    (∀ x y : Fin d → ZMod p,
      ‖(L : ℂ) * lcuCorrectionEntry δ α φ B y x‖ ≤ 1) ∧
    (∀ x y : Fin d → ZMod p,
      (1 - 2 * δ) / Real.sqrt (N : ℝ) ≤ ‖jointFourierEntry α φ y x‖ ∧
      ‖jointFourierEntry α φ y x‖ ≤ 1 / Real.sqrt (N : ℝ)) ∧
    (p : ℝ) * (1 - 2 * δ ^ 2) ≤ ∑ t : ZMod p, ‖φ t‖ ^ 2 := by
  set N : ℕ := p ^ d
  set η : ℝ := δ / (100 * L)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    have hp2 : 2 ≤ p := hp.out.two_le
    have : 2 ≤ p ^ d := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ d := Nat.pow_le_pow_right (by omega) hd
    exact_mod_cast this
  have hsqN_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith
    simpa using Real.sqrt_le_sqrt this
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := by linarith
  have hL_pos : 0 < L := by linarith
  have hη_pos : 0 < η := by unfold η; positivity
  have hη_le : η ≤ 1 / 800 := by
    unfold η
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hδ0)
  have hα_η : |α - (1 - δ) / Real.sqrt (N : ℝ)| ≤ η := le_trans hα (min_le_left _ _)
  have hα_δ2 : |α - (1 - δ) / Real.sqrt (N : ℝ)| ≤ δ ^ 2 / Real.sqrt (N : ℝ) :=
    le_trans hα (min_le_right _ _)
  have hφ_η : ∀ t, ‖φ t - charPhase p t‖ ≤ η / 2 := fun t => le_trans (hφ t) (min_le_left _ _)
  have hφ_δ2 : ∀ t, ‖φ t - charPhase p t‖ ≤ δ ^ 2 := fun t => le_trans (hφ t) (min_le_right _ _)
  have hφ_norm_bounds : ∀ t, 1 - δ ^ 2 ≤ ‖φ t‖ ∧ ‖φ t‖ ≤ 1 + δ ^ 2 := by
    intro t
    have h1 := hφ_δ2 t
    have hch := norm_charPhase p t
    constructor
    · have := norm_sub_norm_le (charPhase p t) (φ t)
      rw [hch, norm_sub_rev] at this
      linarith
    · have := norm_sub_norm_le (φ t) (charPhase p t)
      rw [hch] at this
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold lcuCorrectionEntry
    field_simp [hδC]
    ring
  · intro x y
    unfold lcuCorrectionEntry jointFourierEntry
    have hrew : (α : ℂ) * φ (dotProduct y x) - ((1 - δ : ℝ) : ℂ) * B y x =
        ((α - (1 - δ) / Real.sqrt (N : ℝ) : ℝ) : ℂ) * φ (dotProduct y x) +
        (((1 - δ) / Real.sqrt (N : ℝ) : ℝ) : ℂ) * (φ (dotProduct y x) - charPhase p (dotProduct y x)) +
        ((1 - δ : ℝ) : ℂ) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * charPhase p (dotProduct y x) - B y x) := by
      push_cast
      ring
    have hdiff_le : ‖(α : ℂ) * φ (dotProduct y x) - ((1 - δ : ℝ) : ℂ) * B y x‖ ≤ 3 * η := by
      rw [hrew]
      have htri :
          ‖((α - (1 - δ) / Real.sqrt (N : ℝ) : ℝ) : ℂ) * φ (dotProduct y x) +
            (((1 - δ) / Real.sqrt (N : ℝ) : ℝ) : ℂ) * (φ (dotProduct y x) - charPhase p (dotProduct y x)) +
            ((1 - δ : ℝ) : ℂ) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * charPhase p (dotProduct y x) - B y x)‖ ≤
          |α - (1 - δ) / Real.sqrt (N : ℝ)| * ‖φ (dotProduct y x)‖ +
          ((1 - δ) / Real.sqrt (N : ℝ)) * ‖φ (dotProduct y x) - charPhase p (dotProduct y x)‖ +
          (1 - δ) * ‖(Real.sqrt (N : ℝ) : ℂ)⁻¹ * charPhase p (dotProduct y x) - B y x‖ := by
        have h1 := norm_add_le
          (((α - (1 - δ) / Real.sqrt (N : ℝ) : ℝ) : ℂ) * φ (dotProduct y x) +
            (((1 - δ) / Real.sqrt (N : ℝ) : ℝ) : ℂ) * (φ (dotProduct y x) - charPhase p (dotProduct y x)))
          (((1 - δ : ℝ) : ℂ) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * charPhase p (dotProduct y x) - B y x))
        have h2 := norm_add_le
          (((α - (1 - δ) / Real.sqrt (N : ℝ) : ℝ) : ℂ) * φ (dotProduct y x))
          ((((1 - δ) / Real.sqrt (N : ℝ) : ℝ) : ℂ) * (φ (dotProduct y x) - charPhase p (dotProduct y x)))
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (show 0 ≤ 1 - δ by linarith) hsqN_pos.le),
          abs_of_nonneg (show 0 ≤ 1 - δ by linarith)] at h1 h2
        linarith
      have hφ_le_η : ‖φ (dotProduct y x)‖ ≤ 1 + η / 2 := by
        have := norm_sub_norm_le (φ (dotProduct y x)) (charPhase p (dotProduct y x))
        rw [norm_charPhase] at this
        linarith [hφ_η (dotProduct y x)]
      have hterm1 : |α - (1 - δ) / Real.sqrt (N : ℝ)| * ‖φ (dotProduct y x)‖ ≤ η * (1 + η / 2) :=
        mul_le_mul hα_η hφ_le_η (norm_nonneg _) hη_pos.le
      have hterm2 : ((1 - δ) / Real.sqrt (N : ℝ)) * ‖φ (dotProduct y x) - charPhase p (dotProduct y x)‖ ≤
          η / 2 := by
        have hcoef : (1 - δ) / Real.sqrt (N : ℝ) ≤ 1 := by
          rw [div_le_one hsqN_pos]; linarith
        calc
          ((1 - δ) / Real.sqrt (N : ℝ)) * ‖φ (dotProduct y x) - charPhase p (dotProduct y x)‖
              ≤ 1 * (η / 2) := mul_le_mul hcoef (hφ_η _) (norm_nonneg _) zero_le_one
          _ = η / 2 := one_mul _
      have hterm3 : (1 - δ) * ‖(Real.sqrt (N : ℝ) : ℂ)⁻¹ * charPhase p (dotProduct y x) - B y x‖ ≤ η := by
        have hB' : ‖(Real.sqrt (N : ℝ) : ℂ)⁻¹ * charPhase p (dotProduct y x) - B y x‖ ≤ η := by
          rw [norm_sub_rev]
          simpa using hB x y
        nlinarith [norm_nonneg ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * charPhase p (dotProduct y x) - B y x)]
      nlinarith
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL_pos, abs_of_pos hδ0]
    rw [mul_div_assoc', div_le_one hδ0]
    have h3η : L * (3 * η) ≤ δ := by
      unfold η
      field_simp [ne_of_gt hL_pos]
      linarith
    nlinarith
  · intro x y
    unfold jointFourierEntry
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0]
    have hα_lo : (1 - δ - δ ^ 2) / Real.sqrt (N : ℝ) ≤ α := by
      have := (abs_le.mp hα_δ2).1
      linarith [show (1 - δ) / Real.sqrt (N : ℝ) - δ ^ 2 / Real.sqrt (N : ℝ) =
        (1 - δ - δ ^ 2) / Real.sqrt (N : ℝ) by ring]
    have hα_hi : α ≤ (1 - δ + δ ^ 2) / Real.sqrt (N : ℝ) := by
      have := (abs_le.mp hα_δ2).2
      linarith [show (1 - δ) / Real.sqrt (N : ℝ) + δ ^ 2 / Real.sqrt (N : ℝ) =
        (1 - δ + δ ^ 2) / Real.sqrt (N : ℝ) by ring]
    have ⟨hφ_lo, hφ_hi⟩ := hφ_norm_bounds (dotProduct y x)
    constructor
    · have hprod : (1 - 2 * δ) ≤ (1 - δ - δ ^ 2) * (1 - δ ^ 2) := by nlinarith
      have hmul : ((1 - δ - δ ^ 2) / Real.sqrt (N : ℝ)) * (1 - δ ^ 2) ≤ α * ‖φ (dotProduct y x)‖ :=
        mul_le_mul hα_lo hφ_lo (by nlinarith) hα0.le
      calc
        (1 - 2 * δ) / Real.sqrt (N : ℝ)
            ≤ ((1 - δ - δ ^ 2) * (1 - δ ^ 2)) / Real.sqrt (N : ℝ) := by
              exact div_le_div_of_nonneg_right hprod hsqN_pos.le
        _ = ((1 - δ - δ ^ 2) / Real.sqrt (N : ℝ)) * (1 - δ ^ 2) := by ring
        _ ≤ α * ‖φ (dotProduct y x)‖ := hmul
    · have hprod : (1 - δ + δ ^ 2) * (1 + δ ^ 2) ≤ 1 := by
        have h1 : 0 ≤ δ ^ 2 * (1 - δ) := mul_nonneg (sq_nonneg δ) (by linarith)
        have h2 : 0 ≤ δ * (1 - 2 * δ) := mul_nonneg hδ0.le (by linarith)
        nlinarith
      have hmul : α * ‖φ (dotProduct y x)‖ ≤ ((1 - δ + δ ^ 2) / Real.sqrt (N : ℝ)) * (1 + δ ^ 2) :=
        mul_le_mul hα_hi hφ_hi (norm_nonneg _) (div_nonneg (by nlinarith) hsqN_pos.le)
      calc
        α * ‖φ (dotProduct y x)‖
            ≤ ((1 - δ + δ ^ 2) / Real.sqrt (N : ℝ)) * (1 + δ ^ 2) := hmul
        _ = ((1 - δ + δ ^ 2) * (1 + δ ^ 2)) / Real.sqrt (N : ℝ) := by ring
        _ ≤ 1 / Real.sqrt (N : ℝ) := div_le_div_of_nonneg_right hprod hsqN_pos.le
  · calc
      (p : ℝ) * (1 - 2 * δ ^ 2) = ∑ _t : ZMod p, (1 - 2 * δ ^ 2) := by
        simp [ZMod.card]; ring
      _ ≤ ∑ t : ZMod p, ‖φ t‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro t _
        have hlo := (hφ_norm_bounds t).1
        nlinarith

public theorem t03_joint_fourier_block_zero_mean_and_lcu :
    (∀ (p : ℕ) [Fact p.Prime] (P : ZMod p → ℂ),
      (∑ t : ZMod p, zeroMeanShift P t) = 0 ∧
      ∀ (ε : ℝ), 0 ≤ ε →
        (∀ t : ZMod p, ‖P t - charPhase p t‖ ≤ ε) →
        ∀ t : ZMod p, ‖zeroMeanShift P t - charPhase p t‖ ≤ ((p : ℝ) + 1) * ε) ∧
    (∀ (p : ℕ) [Fact p.Prime] (d : ℕ), 1 ≤ d →
      ∀ (δ L α : ℝ) (φ : ZMod p → ℂ) (B : (Fin d → ZMod p) → (Fin d → ZMod p) → ℂ),
      let N : ℕ := p ^ d
      let η : ℝ := δ / (100 * L)
      0 < δ → δ ≤ 1 / 8 → (N : ℝ) ≤ L → 0 < α →
      |α - (1 - δ) / Real.sqrt (N : ℝ)| ≤ min η (δ ^ 2 / Real.sqrt (N : ℝ)) →
      (∀ t : ZMod p, ‖φ t - charPhase p t‖ ≤ min (η / 2) (δ ^ 2)) →
      (∀ x y : Fin d → ZMod p,
        ‖B y x - (Real.sqrt (N : ℝ))⁻¹ * charPhase p (dotProduct y x)‖ ≤ η) →
      (∀ x y : Fin d → ZMod p,
        ((1 - δ : ℝ) : ℂ) * B y x + (δ : ℂ) * lcuCorrectionEntry δ α φ B y x =
          jointFourierEntry α φ y x) ∧
      (∀ x y : Fin d → ZMod p,
        ‖(L : ℂ) * lcuCorrectionEntry δ α φ B y x‖ ≤ 1) ∧
      (∀ x y : Fin d → ZMod p,
        (1 - 2 * δ) / Real.sqrt (N : ℝ) ≤ ‖jointFourierEntry α φ y x‖ ∧
        ‖jointFourierEntry α φ y x‖ ≤ 1 / Real.sqrt (N : ℝ)) ∧
      (p : ℝ) * (1 - 2 * δ ^ 2) ≤ ∑ t : ZMod p, ‖φ t‖ ^ 2) :=
  ⟨fun p _ P => zeroMeanShift_props p P,
    fun p _ d hd δ L α φ B hδ0 hδ8 hL hα0 hα hφ hB =>
      lcu_bounds p d hd δ L α φ B hδ0 hδ8 hL hα0 hα hφ hB⟩

end FixedGateEQP
