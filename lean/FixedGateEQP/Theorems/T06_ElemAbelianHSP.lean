-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.Basic
import Mathlib.Tactic

/-!
# Proof of Target 6: Elementary Abelian HSP Coset Cancellation, Mass, Batch Bound, and Totient Bound
-/

namespace FixedGateEQP

open scoped BigOperators

private lemma elem_abelian_hsp_coset (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (_hk : 1 ≤ k)
    (H : Submodule (ZMod p) (Fin k → ZMod p)) [Fintype H]
    (φ : ZMod p → ℂ) (hφ0 : (∑ t : ZMod p, φ t) = 0) :
    (∀ (y : Fin k → ZMod p), ¬ inOrthComp H y →
      ∀ x₀ : Fin k → ZMod p, (∑ h : H, φ (dotProduct y (x₀ + h.1))) = 0) ∧
    (∀ (y : Fin k → ZMod p), inOrthComp H y → y ≠ 0 →
      (∑ x : Fin k → ZMod p, ‖∑ h : H, φ (dotProduct y (x + h.1))‖ ^ 2) =
        ((Fintype.card H : ℝ) ^ 2 * (p : ℝ) ^ (k - 1)) * ∑ t : ZMod p, ‖φ t‖ ^ 2) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  constructor
  · intro y hnot x₀
    unfold inOrthComp at hnot
    push Not at hnot
    obtain ⟨h₁, hh₁, hyh₁⟩ := hnot
    let u : H := ⟨(dotProduct y h₁)⁻¹ • h₁, H.smul_mem _ hh₁⟩
    have hyu : dotProduct y u.1 = 1 := by
      simp only [u, dotProduct_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hyh₁
    -- Double-sum trick: ∑ t : ZMod p, ∑ h : H, φ(y · (x₀ + h)) = p * S,
    -- while shifting h ↦ h + t • u makes the inner sum over t vanish identically!
    have hshift : ∀ t : ZMod p,
        (∑ h : H, φ (dotProduct y (x₀ + h.1))) =
        ∑ h : H, φ (dotProduct y (x₀ + h.1) + t) := by
      intro t
      let e : H ≃ H := Equiv.addRight (t • u)
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro h _
      congr 1
      have hval : (e h).1 = h.1 + t • u.1 := rfl
      rw [hval, ← add_assoc, dotProduct_add, dotProduct_smul, smul_eq_mul, hyu, mul_one]
    have hpS : (p : ℂ) * (∑ h : H, φ (dotProduct y (x₀ + h.1))) = 0 := by
      calc
        (p : ℂ) * (∑ h : H, φ (dotProduct y (x₀ + h.1)))
            = ∑ _t : ZMod p, (∑ h : H, φ (dotProduct y (x₀ + h.1))) := by
              simp [ZMod.card]
        _ = ∑ t : ZMod p, ∑ h : H, φ (dotProduct y (x₀ + h.1) + t) := by
              apply Finset.sum_congr rfl; intro t _; exact hshift t
        _ = ∑ h : H, ∑ t : ZMod p, φ (dotProduct y (x₀ + h.1) + t) := Finset.sum_comm
        _ = ∑ h : H, (0 : ℂ) := by
              apply Finset.sum_congr rfl
              intro h _
              change ∑ t : ZMod p, φ (Equiv.addLeft (dotProduct y (x₀ + h.1)) t) = 0
              rw [Equiv.sum_comp (Equiv.addLeft (dotProduct y (x₀ + h.1))) φ]
              exact hφ0
        _ = 0 := Finset.sum_const_zero
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    exact (mul_eq_zero.mp hpS).resolve_left hpC
  · intro y hy hy0
    have hinner : ∀ x : Fin k → ZMod p,
        ‖∑ h : H, φ (dotProduct y (x + h.1))‖ ^ 2 =
        (Fintype.card H : ℝ) ^ 2 * ‖φ (dotProduct y x)‖ ^ 2 := by
      intro x
      have hconst : (∑ h : H, φ (dotProduct y (x + h.1))) = (Fintype.card H : ℂ) * φ (dotProduct y x) := by
        calc
          (∑ h : H, φ (dotProduct y (x + h.1)))
              = ∑ _h : H, φ (dotProduct y x) := by
                apply Finset.sum_congr rfl
                intro h _
                rw [dotProduct_add, hy h.1 h.2, add_zero]
          _ = (Fintype.card H : ℂ) * φ (dotProduct y x) := by simp
      rw [hconst, norm_mul, Complex.norm_natCast, mul_pow]
    simp_rw [hinner, ← Finset.mul_sum]
    -- Show ∑ x : Fin k → ZMod p, ‖φ (y · x)‖^2 = p^(k-1) * ∑ t, ‖φ t‖^2
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, y i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hy0 (funext h)
    let eCoord : (Fin k → ZMod p) ≃ (Fin k → ZMod p) :=
      { toFun := fun x => Function.update x i₀ (dotProduct y x)
        invFun := fun z => Function.update z i₀
          ((y i₀)⁻¹ * (z i₀ - ∑ j ∈ Finset.univ.erase i₀, y j * z j))
        left_inv := by
          intro x
          ext j
          by_cases hj : j = i₀
          · subst hj
            simp only [Function.update_self]
            have hrest : ∑ l ∈ Finset.univ.erase j, y l * Function.update x j (dotProduct y x) l =
                ∑ l ∈ Finset.univ.erase j, y l * x l := by
              apply Finset.sum_congr rfl
              intro l hl
              simp [Finset.ne_of_mem_erase hl]
            rw [hrest]
            have hdot : dotProduct y x = y j * x j + ∑ l ∈ Finset.univ.erase j, y l * x l := by
              unfold dotProduct
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            rw [hdot, add_sub_cancel_right, inv_mul_cancel_left₀ hi₀]
          · simp [hj]
        right_inv := by
          intro z
          ext j
          by_cases hj : j = i₀
          · subst hj
            simp only [Function.update_self]
            unfold dotProduct
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            simp only [Function.update_self]
            have hrest : ∑ l ∈ Finset.univ.erase j,
                y l * Function.update z j ((y j)⁻¹ * (z j - ∑ m ∈ Finset.univ.erase j, y m * z m)) l =
                ∑ l ∈ Finset.univ.erase j, y l * z l := by
              apply Finset.sum_congr rfl
              intro l hl
              simp [Finset.ne_of_mem_erase hl]
            rw [hrest, mul_inv_cancel_left₀ hi₀, sub_add_cancel]
          · simp [hj] }
    have hsum_dot : (∑ x : Fin k → ZMod p, ‖φ (dotProduct y x)‖ ^ 2) =
        (p : ℝ) ^ (k - 1) * ∑ t : ZMod p, ‖φ t‖ ^ 2 := by
      have h1 : (∑ x : Fin k → ZMod p, ‖φ (dotProduct y x)‖ ^ 2) =
          ∑ z : Fin k → ZMod p, ‖φ (z i₀)‖ ^ 2 := by
        rw [← Equiv.sum_comp eCoord.symm]
        apply Finset.sum_congr rfl
        intro z _
        have hdot : dotProduct y (eCoord.symm z) = z i₀ := by
          have h := eCoord.apply_symm_apply z
          have hi := congrFun h i₀
          simpa [eCoord] using hi
        rw [hdot]
      rw [h1]
      -- Split Fin k → ZMod p into coordinate i₀ and the remaining k - 1 coordinates
      let eSplit : (Fin k → ZMod p) ≃ ZMod p × ({j : Fin k // j ≠ i₀} → ZMod p) :=
        { toFun := fun z => (z i₀, fun j => z j.1)
          invFun := fun p => fun j => if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
          left_inv := fun z => by ext j; by_cases h : j = i₀ <;> simp [h]
          right_inv := fun ⟨a, b⟩ => by
            ext
            · simp
            · rename_i j; simp [j.2] }
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
      have hcard : Fintype.card ({j : Fin k // j ≠ i₀} → ZMod p) = p ^ (k - 1) := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique]
      simp only [eSplit, Equiv.coe_fn_symm_mk, ↓reduceDIte, Finset.sum_const, Finset.card_univ,
        hcard, nsmul_eq_mul, Nat.cast_pow]
      rw [← Finset.mul_sum]
    rw [hsum_dot]
    ring

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, f i ≤ 1 := fun i hi => hf1 i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg ht0
    have hih := ih ht0 ht1
    have hmul : (1 - f a) * (1 - ∑ i ∈ t, f i) ≤ (1 - f a) * ∏ i ∈ t, (1 - f i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private lemma elem_hsp_batch_bound (p r a : ℕ) (q u α sigmaPhi : ℝ)
    (hp : 2 ≤ p) (hr : 1 ≤ r) (hq0 : 0 < q) (_hq1 : q ≤ 1)
    (hu : 15 / 16 ≤ u)
    (hα : 239 / 256 ≤ α * Real.sqrt ((p : ℝ) ^ (r + 1)))
    (hSigma : (p : ℝ) * (255 / 256 : ℝ) ^ 2 ≤ sigmaPhi)
    (ha : 8 * ((r : ℝ) + 1) / q ≤ (a : ℝ))
    (hprob1 : ∀ j ∈ Finset.range r,
      ((p : ℝ) ^ r - (p : ℝ) ^ j) * (u * q * α ^ 2 * sigmaPhi) ≤ 1) :
    let c_H : ℝ := u * q * α ^ 2 * sigmaPhi
    (3 / 4 : ℝ) * q < (p : ℝ) ^ r * c_H ∧
    (∀ j ∈ Finset.range r, q / 4 < ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H) ∧
    (1 / 2 : ℝ) <
      ∏ j ∈ Finset.range r, (1 - (1 - ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H) ^ a) := by
  set c_H : ℝ := u * q * α ^ 2 * sigmaPhi
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpr1_pos : (0 : ℝ) < (p : ℝ) ^ (r + 1) := by positivity
  have hα2 : (239 / 256 : ℝ) ^ 2 ≤ α ^ 2 * (p : ℝ) ^ (r + 1) := by
    have h1 := mul_self_le_mul_self (by norm_num) hα
    have hsq : (α * Real.sqrt ((p : ℝ) ^ (r + 1))) * (α * Real.sqrt ((p : ℝ) ^ (r + 1))) =
        α ^ 2 * (p : ℝ) ^ (r + 1) := by
      have := Real.mul_self_sqrt hpr1_pos.le
      nlinarith
    linarith
  have hpr_cH : (3 / 4 : ℝ) * q < (p : ℝ) ^ r * c_H := by
    have hrew : (p : ℝ) ^ r * c_H = u * q * (α ^ 2 * (p : ℝ) ^ (r + 1)) * (sigmaPhi / (p : ℝ)) := by
      unfold c_H
      rw [pow_succ]
      field_simp [ne_of_gt hp_pos]
      ring
    rw [hrew]
    have hSigmaDiv : (255 / 256 : ℝ) ^ 2 ≤ sigmaPhi / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]; linarith [hSigma]
    have h1 : (15 / 16 : ℝ) * q ≤ u * q := mul_le_mul_of_nonneg_right hu hq0.le
    have h2 : (15 / 16 : ℝ) * q * (239 / 256 : ℝ) ^ 2 ≤
        (u * q) * (α ^ 2 * (p : ℝ) ^ (r + 1)) :=
      mul_le_mul h1 hα2 (by positivity) (by nlinarith)
    have h3 : (15 / 16 : ℝ) * q * (239 / 256 : ℝ) ^ 2 * (255 / 256 : ℝ) ^ 2 ≤
        u * q * (α ^ 2 * (p : ℝ) ^ (r + 1)) * (sigmaPhi / (p : ℝ)) :=
      mul_le_mul h2 hSigmaDiv (by positivity) (by nlinarith)
    have hnum : (3 / 4 : ℝ) < (15 / 16 : ℝ) * (239 / 256 : ℝ) ^ 2 * (255 / 256 : ℝ) ^ 2 := by
      norm_num
    nlinarith
  have hγ : ∀ j ∈ Finset.range r, q / 4 < ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H := by
    intro j hj
    have hjlt : j < r := Finset.mem_range.mp hj
    have hpow_le : (p : ℝ) ^ j * 2 ≤ (p : ℝ) ^ r := by
      calc
        (p : ℝ) ^ j * 2 ≤ (p : ℝ) ^ j * (p : ℝ) := by gcongr
        _ = (p : ℝ) ^ (j + 1) := (pow_succ _ _).symm
        _ ≤ (p : ℝ) ^ r := pow_le_pow_right₀ (by linarith) hjlt
    have hhalf : (p : ℝ) ^ r / 2 ≤ (p : ℝ) ^ r - (p : ℝ) ^ j := by nlinarith
    have hcH_pos : 0 < c_H := by
      have : 0 < (p : ℝ) ^ r * c_H := by linarith
      exact pos_of_mul_pos_right this (by positivity)
    calc
      q / 4 < (1 / 2 : ℝ) * ((3 / 4 : ℝ) * q) := by linarith
      _ < (1 / 2 : ℝ) * ((p : ℝ) ^ r * c_H) := mul_lt_mul_of_pos_left hpr_cH (by norm_num)
      _ = ((p : ℝ) ^ r / 2) * c_H := by ring
      _ ≤ ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H := mul_le_mul_of_nonneg_right hhalf hcH_pos.le
  refine ⟨hpr_cH, hγ, ?_⟩
  have hterm_le : ∀ j ∈ Finset.range r,
      (1 - ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H) ^ a < 1 / (2 * ((r : ℝ) + 1)) := by
    intro j hj
    have hγj := hγ j hj
    have h1j := hprob1 j hj
    have hnn : 0 ≤ 1 - ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H := by linarith
    have hle_exp : 1 - ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H ≤ Real.exp (-(q / 4)) := by
      calc
        1 - ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H ≤ 1 - q / 4 := by linarith
        _ = -(q / 4) + 1 := by ring
        _ ≤ Real.exp (-(q / 4)) := Real.add_one_le_exp _
    have hpow_exp : (1 - ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H) ^ a ≤ Real.exp (-(2 * ((r : ℝ) + 1))) := by
      calc
        (1 - ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H) ^ a
            ≤ (Real.exp (-(q / 4))) ^ a := pow_le_pow_left₀ hnn hle_exp a
        _ = Real.exp ((a : ℝ) * (-(q / 4))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-(2 * ((r : ℝ) + 1))) := by
              apply Real.exp_le_exp.mpr
              have hqa : 8 * ((r : ℝ) + 1) ≤ (a : ℝ) * q := (div_le_iff₀ hq0).mp ha
              linarith
    have hexp_lt : Real.exp (-(2 * ((r : ℝ) + 1))) < 1 / (2 * ((r : ℝ) + 1)) := by
      rw [Real.exp_neg, one_div]
      apply inv_strictAnti₀ (by positivity)
      have h := Real.add_one_le_exp (2 * ((r : ℝ) + 1))
      linarith
    linarith
  have hprod_ge := prod_one_sub_ge_one_sub_sum (Finset.range r)
    (fun j => (1 - ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H) ^ a)
    (fun j hj => pow_nonneg (by linarith [hprob1 j hj]) a)
    (fun j hj => pow_le_one₀ (by linarith [hprob1 j hj]) (by linarith [hγ j hj]))
  have hsum_lt : (∑ j ∈ Finset.range r, (1 - ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H) ^ a) <
      (r : ℝ) / (2 * ((r : ℝ) + 1)) := by
    have hne : (Finset.range r).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    calc
      (∑ j ∈ Finset.range r, (1 - ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H) ^ a)
          < ∑ _j ∈ Finset.range r, (1 / (2 * ((r : ℝ) + 1))) :=
            Finset.sum_lt_sum_of_nonempty hne hterm_le
      _ = (r : ℝ) / (2 * ((r : ℝ) + 1)) := by simp [div_eq_mul_inv]
  have hhalf_lt : (r : ℝ) / (2 * ((r : ℝ) + 1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

private lemma totient_div_ge_inv_log (r n : ℕ) (hr : 2 ≤ r) (hrn : r < 2 ^ n) :
    (1 : ℝ) / (n : ℝ) ≤ (Nat.totient r : ℝ) / (r : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hn_pos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hrn
    omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  -- Express φ(r)/r = ∏_{p ∈ r.primeFactors} (1 - 1/p)
  let S : Finset ℕ := r.primeFactors
  let t : ℕ := S.card
  -- Sort prime factors of r as p_0 < p_1 < ... < p_{t-1}
  let e : Fin t ≃o S := S.orderIsoOfFin rfl
  have hp_ge : ∀ i : Fin t, i.val + 2 ≤ (e i).1 := by
    intro i
    induction h : i.val using Nat.strong_induction_on generalizing i with
    | h m ih =>
      rcases m with _ | m'
      · have hprime : ((e i).1).Prime := Nat.prime_of_mem_primeFactors (e i).2
        have := hprime.two_le
        omega
      · let i' : Fin t := ⟨m', by omega⟩
        have hi'_val : i'.val = m' := rfl
        have hlt : i' < i := by show i'.val < i.val; omega
        have hstrict : (e i').1 < (e i).1 := e.strictMono hlt
        have hih := ih m' (by omega) i' hi'_val
        omega
  -- Prove 2^t ≤ ∏_{p ∈ S} p ≤ r < 2^n, hence t ≤ n - 1
  have h2t_le_r : 2 ^ t ≤ r := by
    have hprod_le : ∏ p ∈ S, p ≤ r := by
      have hdvd : (∏ p ∈ S, p) ∣ r := Nat.prod_primeFactors_dvd r
      exact Nat.le_of_dvd (by omega) hdvd
    have h2t_le : 2 ^ t ≤ ∏ p ∈ S, p := by
      calc
        2 ^ t = ∏ _p ∈ S, 2 := by simp [t]
        _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    exact le_trans h2t_le hprod_le
  have ht_lt_n : t < n := by
    by_contra h
    push Not at h
    have : 2 ^ n ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h
    omega
  -- Telescoping product: ∏_{i : Fin t} (1 - 1/(i+2)) = 1 / (t + 1)
  have htelescope : ∀ m : ℕ,
      (∏ i : Fin m, (1 - (1 : ℝ) / ((i.val : ℝ) + 2))) = 1 / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      push_cast
      field_simp [hm1, hm2]
      ring
  -- Connect Nat.totient r / r to ∏_{p ∈ S} (1 - 1/p)
  have htot_eq : (Nat.totient r : ℝ) / (r : ℝ) = ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hq : ((Nat.totient r : ℚ) / (r : ℚ)) = ∏ p ∈ r.primeFactors, (1 - (1 : ℚ) / (p : ℚ)) := by
      rw [Nat.totient_eq_mul_prod_factors r]
      have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr0
      field_simp [hrq]
    have hreal := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at hreal
    exact hreal
  rw [htot_eq]
  have hprod_ge : 1 / ((t : ℝ) + 1) ≤ ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [← htelescope t]
    have hrew : (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) =
        ∏ i : Fin t, (1 - (1 : ℝ) / ((e i).1 : ℝ)) := by
      rw [← Finset.prod_attach S]
      exact (Equiv.prod_comp e.toEquiv (fun x : S => 1 - (1 : ℝ) / (x.1 : ℝ))).symm
    rw [hrew]
    have hprod_le : ∀ {ι : Type} (s : Finset ι) (f g : ι → ℝ),
        (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
      intro ι s f g
      classical
      induction s using Finset.induction_on with
      | empty => intros; simp
      | @insert a s ha ih =>
        intro hf hfg
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
        have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
        have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
        have hsg : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
        exact mul_le_mul hag (ih hs0 hsg) (Finset.prod_nonneg hs0) (le_trans ha0 hag)
    apply hprod_le Finset.univ
    · intro i _
      have hi : (1 : ℝ) ≤ (i.val : ℝ) + 2 := by
        have hnn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
        linarith
      have : (1 : ℝ) / ((i.val : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr hi
      linarith
    · intro i _
      have hge : ((i.val : ℝ) + 2) ≤ ((e i).1 : ℝ) := by exact_mod_cast hp_ge i
      have hinv : (1 : ℝ) / ((e i).1 : ℝ) ≤ 1 / ((i.val : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) hge
      linarith
  have hinv_le : (1 : ℝ) / (n : ℝ) ≤ 1 / ((t : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show t + 1 ≤ n by omega)
  linarith

public theorem t06_elem_abelian_hsp_and_totient_bound :
    (∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k →
      ∀ (H : Submodule (ZMod p) (Fin k → ZMod p)) [Fintype H]
        (φ : ZMod p → ℂ),
      (∑ t : ZMod p, φ t) = 0 →
      (∀ (y : Fin k → ZMod p), ¬ inOrthComp H y →
        ∀ x₀ : Fin k → ZMod p, (∑ h : H, φ (dotProduct y (x₀ + h.1))) = 0) ∧
      (∀ (y : Fin k → ZMod p), inOrthComp H y → y ≠ 0 →
        (∑ x : Fin k → ZMod p, ‖∑ h : H, φ (dotProduct y (x + h.1))‖ ^ 2) =
          ((Fintype.card H : ℝ) ^ 2 * (p : ℝ) ^ (k - 1)) * ∑ t : ZMod p, ‖φ t‖ ^ 2)) ∧
    (∀ (p r a : ℕ) (q u α sigmaPhi : ℝ),
      2 ≤ p → 1 ≤ r → 0 < q → q ≤ 1 →
      15 / 16 ≤ u →
      239 / 256 ≤ α * Real.sqrt ((p : ℝ) ^ (r + 1)) →
      (p : ℝ) * (255 / 256 : ℝ) ^ 2 ≤ sigmaPhi →
      let c_H : ℝ := u * q * α ^ 2 * sigmaPhi
      8 * ((r : ℝ) + 1) / q ≤ (a : ℝ) →
      (∀ j ∈ Finset.range r, ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H ≤ 1) →
      (3 / 4 : ℝ) * q < (p : ℝ) ^ r * c_H ∧
      (∀ j ∈ Finset.range r, q / 4 < ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H) ∧
      (1 / 2 : ℝ) <
        ∏ j ∈ Finset.range r, (1 - (1 - ((p : ℝ) ^ r - (p : ℝ) ^ j) * c_H) ^ a)) ∧
    (∀ (r n : ℕ), 2 ≤ r → r < 2 ^ n →
      (1 : ℝ) / (n : ℝ) ≤ (Nat.totient r : ℝ) / (r : ℝ)) :=
  ⟨fun p _ k hk H _ φ hφ0 => elem_abelian_hsp_coset p k hk H φ hφ0,
    elem_hsp_batch_bound, totient_div_ge_inv_log⟩

end FixedGateEQP
