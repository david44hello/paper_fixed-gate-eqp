-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T07 — Non-Abelian Controlled Group Shear Decoupling and Cumulative Success Mass
-/

@[expose] public section

namespace FixedGateEQP

open scoped BigOperators

private lemma t07_coord_one {G : Type*} [Group G] {J K : Subgroup G} {p : ℕ}
    (step : PrimeCyclicStep G J K p) : step.coord 1 = 0 := by
  have h := step.coord_mul 1 1
  rw [mul_one] at h
  have h2 := congrArg (· - step.coord 1) h
  simpa using h2.symm

private lemma t07_coord_inv {G : Type*} [Group G] {J K : Subgroup G} {p : ℕ}
    (step : PrimeCyclicStep G J K p) (a : K) : step.coord a⁻¹ = -step.coord a := by
  have h := step.coord_mul a a⁻¹
  rw [mul_inv_cancel, t07_coord_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma t07_coord_pow {G : Type*} [Group G] {J K : Subgroup G} {p : ℕ}
    (step : PrimeCyclicStep G J K p) (a : K) (n : ℕ) :
    step.coord (a ^ n) = (n : ZMod p) * step.coord a := by
  induction n with
  | zero => simp [t07_coord_one]
  | succ n ih =>
    rw [pow_succ, step.coord_mul, ih, Nat.cast_succ, add_mul, one_mul]

private lemma t07_coord_list_prod {G : Type*} [Group G] {J K : Subgroup G} {p : ℕ}
    (step : PrimeCyclicStep G J K p) (l : List K) :
    step.coord l.prod = (l.map step.coord).sum := by
  induction l with
  | nil => simp [t07_coord_one]
  | cons a t ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, step.coord_mul, ih]

private lemma t07_shearWord_update_last {K : Type*} [Group K] {p s : ℕ}
    (y : Fin (s + 1) → ZMod p) (h : Fin (s + 1) → K) (x : K) :
    shearWord y (Function.update h (Fin.last s) x) = shearWord y h := by
  unfold shearWord
  congr 1
  apply List.map_congr_left
  intro j _
  rw [Function.update_of_ne (Fin.castSucc_ne_last j)]

private lemma t07_coord_shearWord {G : Type*} [Group G] {J K : Subgroup G} {p s : ℕ}
    [Fact p.Prime] (step : PrimeCyclicStep G J K p)
    (y : Fin (s + 1) → ZMod p) (h : Fin (s + 1) → K) :
    step.coord (shearWord y h) = ∑ j : Fin s, shearCoeff y j * step.coord (h j.castSucc) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold shearWord
  rw [t07_coord_list_prod, List.map_map, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, t07_coord_pow, ZMod.natCast_zmod_val]

private lemma t07_step_prob_lb (p s : ℕ) (δ u α phiZeroSq sigmaPhi : ℝ)
    (hδ1 : δ ≤ 1 / 64)
    (hp : 2 ≤ p) (hs : 2 ≤ s)
    (hu : 1 - δ ≤ u)
    (hα : 1 - 4 * δ ≤ α ^ 2 * (p : ℝ) ^ s)
    (hp0 : 1 - δ ≤ phiZeroSq)
    (hsp : (p : ℝ) * (1 - δ) ≤ sigmaPhi) :
    1 - 6 * δ ≤ polycyclicStepProb p s u α phiZeroSq sigmaPhi := by
  unfold polycyclicStepProb
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set P : ℝ := (p : ℝ) ^ s
  have hP_pos : 0 < P := pow_pos hp_pos s
  have hP_ge1 : (1 : ℝ) ≤ P := one_le_pow₀ (by linarith only [hp_ge2])
  have hp_pow : (p : ℝ) ^ (s - 1) * (p : ℝ) = P := by
    dsimp only [P]
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hinner : P ^ 2 * (1 - δ) ≤ P * phiZeroSq + (P - 1) * (p : ℝ) ^ (s - 1) * sigmaPhi := by
    have h1 : P * (1 - δ) ≤ P * phiZeroSq := mul_le_mul_of_nonneg_left hp0 (le_of_lt hP_pos)
    have h2 : (P - 1) * (p : ℝ) ^ (s - 1) * ((p : ℝ) * (1 - δ)) ≤
        (P - 1) * (p : ℝ) ^ (s - 1) * sigmaPhi :=
      mul_le_mul_of_nonneg_left hsp (mul_nonneg (by linarith only [hP_ge1]) (by positivity))
    have h3 : (P - 1) * (p : ℝ) ^ (s - 1) * ((p : ℝ) * (1 - δ)) = (P - 1) * P * (1 - δ) := by
      have : (P - 1) * ((p : ℝ) ^ (s - 1) * (p : ℝ)) * (1 - δ) = (P - 1) * P * (1 - δ) := by
        rw [hp_pow]
      linarith only [this]
    nlinarith only [h1, h2, h3]
  have hu_nn : 0 ≤ u := by linarith only [hu, hδ1]
  have hpre_nn : 0 ≤ u / P * α ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hinner hpre_nn
  have hsimp : u / P * α ^ 2 * (P ^ 2 * (1 - δ)) = u * (α ^ 2 * P) * (1 - δ) := by
    field_simp [ne_of_gt hP_pos]
  rw [hsimp] at hmul
  have h1m4 : 0 ≤ 1 - 4 * δ := by linarith only [hδ1]
  have h1m1 : 0 ≤ 1 - δ := by linarith only [hδ1]
  have hαP_nn : 0 ≤ α ^ 2 * P := by positivity
  have hprod1 : (1 - δ) * (1 - 4 * δ) ≤ u * (α ^ 2 * P) :=
    mul_le_mul hu hα h1m4 hu_nn
  have hprod2 : (1 - δ) * (1 - 4 * δ) * (1 - δ) ≤ u * (α ^ 2 * P) * (1 - δ) :=
    mul_le_mul_of_nonneg_right hprod1 h1m1
  have hpoly : 1 - 6 * δ ≤ (1 - δ) * (1 - 4 * δ) * (1 - δ) := by
    have h1 : (1 - δ) * (1 - 4 * δ) * (1 - δ) - (1 - 6 * δ) = δ ^ 2 * (9 - 4 * δ) := by ring
    have h2 : 0 ≤ δ ^ 2 * (9 - 4 * δ) := mul_nonneg (sq_nonneg δ) (by linarith only [hδ1])
    linarith only [h1, h2]
  linarith only [hpoly, hprod2, hmul]

theorem t07_polycyclic_controlled_shear_decoupling :
    (∀ {G : Type*} [Group G] {J K : Subgroup G} {p : ℕ} [Fact p.Prime]
      (step : PrimeCyclicStep G J K p) (s : ℕ) (y : Fin (s + 1) → ZMod p) (φ : ZMod p → ℂ),
      y (Fin.last s) ≠ 0 →
      (∀ h : Fin (s + 1) → K,
        controlledShearInv y (controlledShear y h) = h ∧
        controlledShear y (controlledShearInv y h) = h) ∧
      (∀ h : Fin (s + 1) → K,
        step.coord (controlledShear y h (Fin.last s)) =
          step.coord (h (Fin.last s)) +
            ∑ j : Fin s, shearCoeff y j * step.coord (h j.castSucc)) ∧
      (∀ h' : Fin (s + 1) → K,
        polycyclicCosetAmp step φ y (controlledShearInv y h') =
          φ (y (Fin.last s) * step.coord (h' (Fin.last s))))) ∧
    (∀ (h : ℕ) (δ : ℝ) (p s : Fin h → ℕ) (u α phiZeroSq sigmaPhi : Fin h → ℝ),
      1 ≤ h → 0 < δ → δ ≤ 1 / (32 * ((h : ℝ) + 1)) →
      (∀ i : Fin h,
        2 ≤ p i ∧ 2 ≤ s i ∧
        1 - δ ≤ u i ∧
        1 - 4 * δ ≤ (α i) ^ 2 * (p i : ℝ) ^ (s i) ∧
        1 - δ ≤ phiZeroSq i ∧
        (p i : ℝ) * (1 - δ) ≤ sigmaPhi i) →
      (∀ i : Fin h,
        1 - 6 * δ ≤ polycyclicStepProb (p i) (s i) (u i) (α i) (phiZeroSq i) (sigmaPhi i)) ∧
      (3 / 4 : ℝ) < 13 / 16 ∧
      (13 / 16 : ℝ) ≤
        ∏ i : Fin h,
          polycyclicStepProb (p i) (s i) (u i) (α i) (phiZeroSq i) (sigmaPhi i)) := by
  constructor
  · intro G _ J K p _ step s y φ hy
    refine ⟨?_, ?_, ?_⟩
    · intro h
      constructor
      · funext i
        unfold controlledShearInv controlledShear
        rw [t07_shearWord_update_last]
        by_cases hi : i = Fin.last s
        · subst hi; simp [mul_inv_cancel_right]
        · simp [Function.update_of_ne hi]
      · funext i
        unfold controlledShear controlledShearInv
        rw [t07_shearWord_update_last]
        by_cases hi : i = Fin.last s
        · subst hi; simp [inv_mul_cancel_right]
        · simp [Function.update_of_ne hi]
    · intro h
      unfold controlledShear
      rw [Function.update_self, step.coord_mul, t07_coord_shearWord]
    · intro h'
      unfold polycyclicCosetAmp dotProduct controlledShearInv
      congr 1
      rw [Fin.sum_univ_castSucc]
      have hcast : ∑ j : Fin s, y j.castSucc *
          step.coord (Function.update h' (Fin.last s) (h' (Fin.last s) * (shearWord y h')⁻¹) j.castSucc) =
          ∑ j : Fin s, y j.castSucc * step.coord (h' j.castSucc) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Function.update_of_ne (Fin.castSucc_ne_last j)]
      rw [hcast]
      dsimp only
      rw [Function.update_self, step.coord_mul, t07_coord_inv, t07_coord_shearWord]
      rw [mul_add, mul_neg, Finset.mul_sum]
      have hterm : ∑ j : Fin s, y (Fin.last s) * (shearCoeff y j * step.coord (h' j.castSucc)) =
          ∑ j : Fin s, y j.castSucc * step.coord (h' j.castSucc) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold shearCoeff
        calc y (Fin.last s) * (y j.castSucc * (y (Fin.last s))⁻¹ * step.coord (h' j.castSucc))
            = (y (Fin.last s) * (y (Fin.last s))⁻¹) * (y j.castSucc * step.coord (h' j.castSucc)) := by ring
          _ = 1 * (y j.castSucc * step.coord (h' j.castSucc)) := by rw [mul_inv_cancel₀ hy]
          _ = y j.castSucc * step.coord (h' j.castSucc) := one_mul _
      rw [hterm]
      ring
  · intro h δ p s u α phiZeroSq sigmaPhi hh hδ0 hδ_le hcond
    have hh_r : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hδ64 : δ ≤ 1 / 64 := by
      have h1 : (64 : ℝ) ≤ 32 * ((h : ℝ) + 1) := by linarith only [hh_r]
      have h2 : (1 : ℝ) / (32 * ((h : ℝ) + 1)) ≤ 1 / 64 :=
        one_div_le_one_div_of_le (by norm_num) h1
      linarith only [hδ_le, h2]
    have hstep : ∀ i : Fin h,
        1 - 6 * δ ≤ polycyclicStepProb (p i) (s i) (u i) (α i) (phiZeroSq i) (sigmaPhi i) := by
      intro i
      rcases hcond i with ⟨hp, hs, hu, hα, hp0, hsp⟩
      exact t07_step_prob_lb (p i) (s i) δ (u i) (α i) (phiZeroSq i) (sigmaPhi i)
        hδ64 hp hs hu hα hp0 hsp
    refine ⟨hstep, by norm_num, ?_⟩
    have h1m6_nn : 0 ≤ 1 - 6 * δ := by linarith only [hδ64]
    have hprod_ge : (1 - 6 * δ) ^ h ≤
        ∏ i : Fin h, polycyclicStepProb (p i) (s i) (u i) (α i) (phiZeroSq i) (sigmaPhi i) := by
      have hgen : ∀ (S : Finset (Fin h)),
          (1 - 6 * δ) ^ S.card ≤
            ∏ i ∈ S, polycyclicStepProb (p i) (s i) (u i) (α i) (phiZeroSq i) (sigmaPhi i) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
          exact mul_le_mul (hstep a) ih (pow_nonneg h1m6_nn _) (le_trans h1m6_nn (hstep a))
      simpa using hgen Finset.univ
    have hbern : 1 - (h : ℝ) * (6 * δ) ≤ (1 - 6 * δ) ^ h := by
      have h := one_add_mul_le_pow (a := -(6 * δ)) (by linarith only [hδ64]) h
      rw [show (1 : ℝ) + -(6 * δ) = 1 - 6 * δ by ring] at h
      linarith only [h]
    have h6hδ : (h : ℝ) * (6 * δ) ≤ 3 / 16 := by
      have hpos : (0 : ℝ) < 32 * ((h : ℝ) + 1) := by linarith only [hh_r]
      have h1 : 32 * ((h : ℝ) + 1) * δ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hδ_le (le_of_lt hpos)
        rwa [mul_one_div_cancel (ne_of_gt hpos)] at this
      nlinarith only [h1, hh_r, hδ0]
    linarith only [hprod_ge, hbern, h6hδ]

end FixedGateEQP
