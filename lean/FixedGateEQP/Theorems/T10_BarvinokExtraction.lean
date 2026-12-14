-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
# Proof of T10 — Moment-Curve Direction, Truncated Exponential Extraction, and Nilpotent Inversion
-/

@[expose] public section

namespace FixedGateEQP

open scoped BigOperators

private lemma t10_eval_momentPoly (d : ℕ) (v : Fin d → ℤ) (k : ℤ) :
    Polynomial.eval k (∑ j : Fin d, Polynomial.C (v j) * Polynomial.X ^ j.val) =
      dotProduct (momentCurve d k) v := by
  unfold dotProduct momentCurve
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

private lemma t10_momentPoly_ne_zero {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) :
    (∑ j : Fin d, Polynomial.C (v j) * Polynomial.X ^ j.val) ≠ 0 := by
  intro hzero
  apply hv
  funext j₀
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff j₀.val) hzero
  simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hcoeff
  rw [Finset.sum_eq_single j₀] at hcoeff
  · simpa using hcoeff
  · intro j _ hj
    have hne : j₀.val ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ j₀) h

private lemma t10_momentPoly_natDegree_le (d : ℕ) (hd : 1 ≤ d) (v : Fin d → ℤ) :
    (∑ j : Fin d, Polynomial.C (v j) * Polynomial.X ^ j.val).natDegree ≤ d - 1 := by
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ => ?_⟩
  simp only [Function.comp_apply]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_X_pow_le j.val) ?_
  omega

private lemma t10_coeff_linear_pow (γ c : ℚ) (k : ℕ) :
    (∀ n, k < n → Polynomial.coeff ((Polynomial.C γ + Polynomial.C c * Polynomial.X) ^ k) n = 0) ∧
    Polynomial.coeff ((Polynomial.C γ + Polynomial.C c * Polynomial.X) ^ k) k = c ^ k := by
  induction k with
  | zero =>
    constructor
    · intro n hn; simp [Polynomial.coeff_one, Nat.ne_of_gt hn]
    · simp
  | succ k ih =>
    have hmul_eq : (Polynomial.C γ + Polynomial.C c * Polynomial.X) ^ (k + 1) =
        Polynomial.C γ * (Polynomial.C γ + Polynomial.C c * Polynomial.X) ^ k +
        Polynomial.C c * (Polynomial.X * (Polynomial.C γ + Polynomial.C c * Polynomial.X) ^ k) := by
      rw [pow_succ]; ring
    constructor
    · intro n hn
      cases n with
      | zero => omega
      | succ m =>
        rw [hmul_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
        rw [ih.1 (m + 1) (by omega), ih.1 m (by omega)]
        ring
    · rw [hmul_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
      rw [ih.1 (k + 1) (by omega), ih.2]
      rw [pow_succ']
      ring

private lemma t10_geom_telescoping {A : Type*} [CommRing A] (u : A) (N : ℕ) :
    (1 + u) * (∑ j ∈ Finset.range N, (-u) ^ j) = 1 - (-u) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem t10_barvinok_moment_curve_and_nilpotent_extraction :
    (∀ (d m : ℕ) (v : Fin m → Fin d → ℤ),
      1 ≤ d →
      (∀ i : Fin m, v i ≠ 0) →
      ∃ k : Fin ((d - 1) * m + 1),
        ∀ i : Fin m, dotProduct (momentCurve d (k.val : ℤ)) (v i) ≠ 0) ∧
    (∀ (d r D : ℕ) (S : Finset (Fin d → ℤ))
      (γ c₀ : Fin d → ℤ) (c : Fin r → Fin d → ℤ)
      (β₀ : ℚ) (β : Fin r → ℚ) (q : Polynomial ℚ),
      q.natDegree ≤ D →
      let F : PowerSeries (Polynomial ℚ) :=
        ∑ a ∈ S,
          PowerSeries.X ^ r *
            PowerSeries.C (Polynomial.C (∏ j : Fin r, (dotProductQ (c j) a + β j))) *
            expPolySeries (dotProductQ γ a) (dotProductQ c₀ a + β₀)
      (∀ k : ℕ,
        Polynomial.coeff (PowerSeries.coeff (k + r) F) k =
          ((k.factorial : ℚ)⁻¹) *
            ∑ a ∈ S, (∏ j : Fin r, (dotProductQ (c j) a + β j)) *
              (dotProductQ c₀ a + β₀) ^ k) ∧
      (∑ k ∈ Finset.range (D + 1),
        (k.factorial : ℚ) * q.coeff k * Polynomial.coeff (PowerSeries.coeff (k + r) F) k) =
        ∑ a ∈ S, (∏ j : Fin r, (dotProductQ (c j) a + β j)) *
          q.eval (dotProductQ c₀ a + β₀)) ∧
    (∀ {A : Type*} [CommRing A] [Algebra ℚ A] (lam : ℚ) (ω : A) (N : ℕ),
      lam ≠ 0 →
      ω ^ N = 0 →
      let x : A := algebraMap ℚ A lam + ω
      x * (algebraMap ℚ A lam⁻¹ *
        ∑ j ∈ Finset.range N, (-(algebraMap ℚ A lam⁻¹ * ω)) ^ j) = 1 ∧
      PowerSeries.constantCoeff (oneSubExpFactor x) = 1 ∧
      IsUnit (oneSubExpFactor x) ∧
      (1 : PowerSeries A) - expAlgSeries x =
        -(PowerSeries.X * PowerSeries.C x * oneSubExpFactor x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d m v hd hv
    let P : Fin m → Polynomial ℤ := fun i => ∑ j : Fin d, Polynomial.C (v i j) * Polynomial.X ^ j.val
    let bad : Finset (Fin ((d - 1) * m + 1)) :=
      Finset.univ.biUnion fun i : Fin m =>
        Finset.univ.filter fun k : Fin ((d - 1) * m + 1) => (P i).eval (k.val : ℤ) = 0
    have hbad_card : bad.card ≤ (d - 1) * m := by
      calc bad.card
          ≤ ∑ i : Fin m, (Finset.univ.filter fun k : Fin ((d - 1) * m + 1) =>
              (P i).eval (k.val : ℤ) = 0).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin m, (d - 1) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hPi_ne : P i ≠ 0 := t10_momentPoly_ne_zero (hv i)
            have hmap : ((Finset.univ.filter fun k : Fin ((d - 1) * m + 1) =>
                (P i).eval (k.val : ℤ) = 0).image (fun k => (k.val : ℤ))) ⊆ (P i).roots.toFinset := by
              intro z hz
              rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hPi_ne, Polynomial.IsRoot.def]
              exact (Finset.mem_filter.mp hk).2
            have hinj : Set.InjOn (fun k : Fin ((d - 1) * m + 1) => (k.val : ℤ))
                (Finset.univ.filter fun k : Fin ((d - 1) * m + 1) => (P i).eval (k.val : ℤ) = 0) := by
              intro k₁ _ k₂ _ heq
              exact Fin.ext (Int.ofNat.inj heq)
            calc (Finset.univ.filter fun k : Fin ((d - 1) * m + 1) =>
                    (P i).eval (k.val : ℤ) = 0).card
                = ((Finset.univ.filter fun k : Fin ((d - 1) * m + 1) =>
                    (P i).eval (k.val : ℤ) = 0).image (fun k => (k.val : ℤ))).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (P i).roots.toFinset.card := Finset.card_le_card hmap
              _ ≤ (P i).roots.card := Multiset.toFinset_card_le _
              _ ≤ (P i).natDegree := Polynomial.card_roots' (P i)
              _ ≤ d - 1 := t10_momentPoly_natDegree_le d hd (v i)
        _ = (d - 1) * m := by simp [mul_comm]
    have hlt : bad.card < (Finset.univ : Finset (Fin ((d - 1) * m + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨k, _, hk⟩
    refine ⟨k, fun i hdot => hk ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩⟩
    rw [t10_eval_momentPoly]
    exact hdot
  · intro d r D S γ c₀ c β₀ β q hqD
    dsimp only
    set F : PowerSeries (Polynomial ℚ) :=
      ∑ a ∈ S,
        PowerSeries.X ^ r *
          PowerSeries.C (Polynomial.C (∏ j : Fin r, (dotProductQ (c j) a + β j))) *
          expPolySeries (dotProductQ γ a) (dotProductQ c₀ a + β₀)
    have hcoeff : ∀ k : ℕ,
        Polynomial.coeff (PowerSeries.coeff (k + r) F) k =
          ((k.factorial : ℚ)⁻¹) *
            ∑ a ∈ S, (∏ j : Fin r, (dotProductQ (c j) a + β j)) *
              (dotProductQ c₀ a + β₀) ^ k := by
      intro k
      dsimp only [F]
      rw [map_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul]
      unfold expPolySeries
      rw [PowerSeries.coeff_mk, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        (t10_coeff_linear_pow (dotProductQ γ a) (dotProductQ c₀ a + β₀) k).2]
      ring
    refine ⟨hcoeff, ?_⟩
    have hsum : ∑ k ∈ Finset.range (D + 1),
        (k.factorial : ℚ) * q.coeff k * Polynomial.coeff (PowerSeries.coeff (k + r) F) k =
        ∑ k ∈ Finset.range (D + 1), ∑ a ∈ S,
          (∏ j : Fin r, (dotProductQ (c j) a + β j)) *
            (q.coeff k * (dotProductQ c₀ a + β₀) ^ k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcoeff k, ← mul_assoc, Finset.mul_sum]
      have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      refine Finset.sum_congr rfl fun a _ => ?_
      calc (k.factorial : ℚ) * q.coeff k * (k.factorial : ℚ)⁻¹ *
              ((∏ j : Fin r, (dotProductQ (c j) a + β j)) *
                (dotProductQ c₀ a + β₀) ^ k)
          = ((k.factorial : ℚ) * (k.factorial : ℚ)⁻¹) *
              ((∏ j : Fin r, (dotProductQ (c j) a + β j)) *
                (q.coeff k * (dotProductQ c₀ a + β₀) ^ k)) := by ring
        _ = (∏ j : Fin r, (dotProductQ (c j) a + β j)) *
              (q.coeff k * (dotProductQ c₀ a + β₀) ^ k) := by rw [mul_inv_cancel₀ hfac, one_mul]
    rw [hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hqD)]
  · intro A _ _ lam ω N hlam hωN
    dsimp only
    set x : A := algebraMap ℚ A lam + ω
    have hinv : x * (algebraMap ℚ A lam⁻¹ *
        ∑ j ∈ Finset.range N, (-(algebraMap ℚ A lam⁻¹ * ω)) ^ j) = 1 := by
      set u : A := algebraMap ℚ A lam⁻¹ * ω
      have hx_eq : x * algebraMap ℚ A lam⁻¹ = 1 + u := by
        dsimp only [x, u]
        rw [add_mul, ← map_mul, mul_inv_cancel₀ hlam, map_one, mul_comm ω]
      have huN : (-u) ^ N = 0 := by
        rw [neg_pow, show u ^ N = (algebraMap ℚ A lam⁻¹) ^ N * ω ^ N from mul_pow _ _ _,
          hωN, mul_zero, mul_zero]
      calc x * (algebraMap ℚ A lam⁻¹ * ∑ j ∈ Finset.range N, (-u) ^ j)
          = (x * algebraMap ℚ A lam⁻¹) * ∑ j ∈ Finset.range N, (-u) ^ j := by ring
        _ = (1 + u) * ∑ j ∈ Finset.range N, (-u) ^ j := by rw [hx_eq]
        _ = 1 - (-u) ^ N := t10_geom_telescoping u N
        _ = 1 := by rw [huN, sub_zero]
    have hconst : PowerSeries.constantCoeff (oneSubExpFactor x) = 1 := by
      unfold oneSubExpFactor
      simp
    have hunit : IsUnit (oneSubExpFactor x) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hconst]; exact isUnit_one)
    have hfac : (1 : PowerSeries A) - expAlgSeries x =
        -(PowerSeries.X * PowerSeries.C x * oneSubExpFactor x) := by
      ext n
      cases n with
      | zero =>
        simp [expAlgSeries, oneSubExpFactor]
      | succ n =>
        simp only [map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_sub,
          map_neg, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
        unfold expAlgSeries oneSubExpFactor
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ']
        ring
    exact ⟨hinv, hconst, hunit, hfac⟩

end FixedGateEQP
