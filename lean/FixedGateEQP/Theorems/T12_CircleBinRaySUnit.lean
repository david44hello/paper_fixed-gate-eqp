-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T12 — Circle-Bin Overlap Partition, Relation Product Bound, and Ray/S-Unit Exact Sequences
-/

@[expose] public section

namespace FixedGateEQP

open scoped BigOperators

private lemma t12_sum_fin_zmod_ite {B : ℕ} (hB : 1 ≤ B) (c : ZMod B) (v : ℝ) :
    ∑ b' : Fin B, (if (b'.val : ZMod B) = c then v else 0) = v := by
  have : NeZero B := ⟨by omega⟩
  let b₀ : Fin B := ⟨c.val, c.val_lt⟩
  rw [Finset.sum_eq_single b₀]
  · simp [b₀]
  · intro b _ hb
    have hne : (b.val : ZMod B) ≠ c := by
      intro heq
      apply hb
      apply Fin.ext
      have := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt b.isLt] at this
      exact this
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ b₀) h

private lemma t12_tail_prod_lb :
    ∀ n : ℕ, 1 ≤ n →
      (3 / 4 : ℝ) + ((2 : ℝ)⁻¹) ^ (n + 2) ≤
        ∏ k ∈ Finset.Icc 3 (n + 2), (1 - ((2 : ℝ)⁻¹) ^ k) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · norm_num
    · have ihm := ih (by omega)
      have hsplit : Finset.Icc 3 (m + 1 + 1 + 2) =
          insert (m + 4) (Finset.Icc 3 (m + 3)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      have hpow_pos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (m + 4) := by positivity
      have hpow_le : ((2 : ℝ)⁻¹) ^ (m + 4) ≤ 1 / 16 := by
        have h1 : ((2 : ℝ)⁻¹) ^ (m + 4) ≤ ((2 : ℝ)⁻¹) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith only [h1, show ((2 : ℝ)⁻¹ : ℝ) ^ 4 = 1 / 16 by norm_num]
      have h1mp_nn : 0 ≤ 1 - ((2 : ℝ)⁻¹) ^ (m + 4) := by linarith only [hpow_le]
      have hmul := mul_le_mul_of_nonneg_left ihm h1mp_nn
      have hstep : ((2 : ℝ)⁻¹) ^ (m + 3) = 2 * ((2 : ℝ)⁻¹) ^ (m + 4) := by
        rw [pow_succ]; ring
      have hge : (3 / 4 : ℝ) + ((2 : ℝ)⁻¹) ^ (m + 4) ≤
          (1 - ((2 : ℝ)⁻¹) ^ (m + 4)) * ((3 / 4 : ℝ) + ((2 : ℝ)⁻¹) ^ (m + 3)) := by
        rw [hstep]
        nlinarith only [hpow_pos, hpow_le]
      have heq_idx : m + 1 + 2 = m + 3 := by omega
      rw [heq_idx] at ihm hmul
      linarith only [hge, hmul]

theorem t12_circle_bin_partition_and_ray_sunit_exact_sequences :
    (∀ (B : ℕ) (u : ℝ), 1 ≤ B →
      (∀ b b' : Fin B, 0 ≤ circleBinOverlap B u b b') ∧
      (∀ b b' : Fin B, circleBinOverlap B u b b' = circleBinOverlap B (-u) b' b) ∧
      ((B : ℝ)⁻¹ * ∑ b : Fin B, ∑ b' : Fin B, circleBinOverlap B u b b') = 1) ∧
    (∀ (r : ℕ) (δ : ℝ),
      1 ≤ r → 0 ≤ δ → δ ≤ 1 / (100 * ((r : ℝ) + 1)) →
      (1 / 8 : ℝ) <
        (1 - 5 * δ) ^ r * ∏ k ∈ Finset.Icc 1 r, (1 - ((2 : ℝ)⁻¹) ^ k)) ∧
    (∀ {M U G_m : Type*} [AddCommGroup M] [AddCommGroup U] [AddCommGroup G_m]
      (α : M →+ G_m) (ι : U →+ G_m) (v : M),
      v ∈ AddSubgroup.map (AddMonoidHom.fst M U) (rayCombinedHom α ι).ker ↔
        ∃ u : U, α v + ι u = 0) ∧
    (∀ {G_Su G_val Cl : Type*} [CommGroup G_Su] [CommGroup G_val] [CommGroup Cl]
      (val : G_Su →* G_val) (cl : G_val →* Cl),
      val.range = cl.ker →
      Nonempty ((G_Su ⧸ val.ker) ≃* cl.ker)) ∧
    (∀ {R : Type*} [CommRing R] (D I : Ideal R),
      D ⊔ I = ⊤ →
      ∃ d ∈ D, Ideal.Quotient.mk I d = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B u hB
    refine ⟨?_, ?_, ?_⟩
    · intro b b'
      unfold circleBinOverlap
      have hf0 : 0 ≤ Int.fract u := Int.fract_nonneg u
      have hf1 : Int.fract u < 1 := Int.fract_lt_one u
      have h1 : 0 ≤ if (b'.val : ZMod B) = (b.val : ZMod B) - (⌊u⌋ : ZMod B) then 1 - Int.fract u else 0 := by
        split_ifs <;> linarith only [hf1]
      have h2 : 0 ≤ if (b'.val : ZMod B) = (b.val : ZMod B) - (⌊u⌋ : ZMod B) - 1 then Int.fract u else 0 := by
        split_ifs <;> linarith only [hf0]
      linarith only [h1, h2]
    · intro b b'
      unfold circleBinOverlap
      by_cases hf : Int.fract u = 0
      · set n : ℤ := ⌊u⌋
        have hu_eq : u = (n : ℝ) := by
          have := Int.fract_add_floor u
          dsimp only [n]; linarith only [this, hf]
        have hfl_neg : ⌊-u⌋ = -n := by
          rw [hu_eq, ← Int.cast_neg, Int.floor_intCast]
        have hfr_neg : Int.fract (-u) = 0 := by
          unfold Int.fract
          rw [hfl_neg, hu_eq]; push_cast; ring
        rw [hf, hfl_neg, hfr_neg]
        simp only [sub_zero, ite_self, add_zero, Int.cast_neg, sub_neg_eq_add]
        have hiff : ((b'.val : ZMod B) = (b.val : ZMod B) - (n : ZMod B)) ↔
            ((b.val : ZMod B) = (b'.val : ZMod B) + (n : ZMod B)) := by
          constructor <;> intro h
          · rw [h, sub_add_cancel]
          · rw [h, add_sub_cancel_right]
        exact if_congr hiff rfl rfl
      · have hf_pos : 0 < Int.fract u := lt_of_le_of_ne (Int.fract_nonneg u) (Ne.symm hf)
        have hf_lt1 : Int.fract u < 1 := Int.fract_lt_one u
        have hfl_neg : ⌊-u⌋ = -⌊u⌋ - 1 := by
          rw [Int.floor_eq_iff]
          have huf := Int.fract_add_floor u
          push_cast
          constructor <;> linarith only [huf, hf_pos, hf_lt1]
        have hfr_neg : Int.fract (-u) = 1 - Int.fract u := by
          unfold Int.fract
          rw [hfl_neg]
          push_cast
          ring
        rw [hfl_neg, hfr_neg, show 1 - (1 - Int.fract u) = Int.fract u by ring]
        push_cast
        have hiff1 : ((b'.val : ZMod B) = (b.val : ZMod B) - (⌊u⌋ : ZMod B)) ↔
            ((b.val : ZMod B) = (b'.val : ZMod B) - (-(⌊u⌋ : ZMod B) - 1) - 1) := by
          constructor <;> intro h
          · rw [h]; ring
          · rw [h]; ring
        have hiff2 : ((b'.val : ZMod B) = (b.val : ZMod B) - (⌊u⌋ : ZMod B) - 1) ↔
            ((b.val : ZMod B) = (b'.val : ZMod B) - (-(⌊u⌋ : ZMod B) - 1)) := by
          constructor <;> intro h
          · rw [h]; ring
          · rw [h]; ring
        rw [add_comm]
        congr 1
        · exact if_congr hiff2 rfl rfl
        · exact if_congr hiff1 rfl rfl
    · have hinner : ∀ b : Fin B, ∑ b' : Fin B, circleBinOverlap B u b b' = 1 := by
        intro b
        unfold circleBinOverlap
        rw [Finset.sum_add_distrib,
          t12_sum_fin_zmod_ite hB ((b.val : ZMod B) - (⌊u⌋ : ZMod B)) (1 - Int.fract u),
          t12_sum_fin_zmod_ite hB ((b.val : ZMod B) - (⌊u⌋ : ZMod B) - 1) (Int.fract u)]
        ring
      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hB_ne : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
      exact inv_mul_cancel₀ hB_ne
  · intro r δ hr hδ0 hδ_le
    have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hδ_small : 5 * (r : ℝ) * δ ≤ 1 / 20 := by
      have hpos : (0 : ℝ) < 100 * ((r : ℝ) + 1) := by linarith only [hr_r]
      have h1 : 100 * ((r : ℝ) + 1) * δ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hδ_le (le_of_lt hpos)
        rwa [mul_one_div_cancel (ne_of_gt hpos)] at this
      nlinarith only [h1, hr_r, hδ0]
    have h5δ_le : 5 * δ ≤ 1 / 20 := by nlinarith only [hδ_small, hr_r, hδ0]
    have hbern : 19 / 20 ≤ (1 - 5 * δ) ^ r := by
      have h := one_add_mul_le_pow (a := -(5 * δ)) (by linarith only [h5δ_le]) r
      rw [show (1 : ℝ) + -(5 * δ) = 1 - 5 * δ by ring] at h
      linarith only [h, hδ_small]
    have hprod_lb : (9 / 32 : ℝ) < ∏ k ∈ Finset.Icc 1 r, (1 - ((2 : ℝ)⁻¹) ^ k) := by
      by_cases hr1 : r = 1
      · subst hr1; norm_num
      · by_cases hr2 : r = 2
        · subst hr2
          have : Finset.Icc 1 2 = {1, 2} := by decide
          rw [this]; norm_num
        · have hr3 : 3 ≤ r := by omega
          have hsplit : Finset.Icc 1 r = insert 1 (insert 2 (Finset.Icc 3 r)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
          have htail := t12_tail_prod_lb (r - 2) (by omega)
          rw [show r - 2 + 2 = r by omega] at htail
          have hpow_pos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ r := by positivity
          have h12 : (1 - ((2 : ℝ)⁻¹ : ℝ) ^ 1) * (1 - ((2 : ℝ)⁻¹ : ℝ) ^ 2) = 3 / 8 := by norm_num
          nlinarith only [htail, hpow_pos, h12]
    nlinarith only [hbern, hprod_lb]
  · intro M U G_m _ _ _ α ι v
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker, AddMonoidHom.coe_fst, rayCombinedHom,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.exists]
    constructor
    · rintro ⟨v', u, h, rfl⟩; exact ⟨u, h⟩
    · rintro ⟨u, h⟩; exact ⟨v, u, h, rfl⟩
  · intro G_Su G_val Cl _ _ _ val cl hEq
    exact ⟨(QuotientGroup.quotientKerEquivRange val).trans (MulEquiv.subgroupCongr hEq)⟩
  · intro R _ D I hDI
    have h1 : (1 : R) ∈ D ⊔ I := by rw [hDI]; trivial
    rcases Submodule.mem_sup.mp h1 with ⟨d, hd, e, he, hde⟩
    refine ⟨d, hd, ?_⟩
    have he0 : Ideal.Quotient.mk I e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
    have hmap := congrArg (Ideal.Quotient.mk I) hde
    rw [map_add, map_one, he0, add_zero] at hmap
    exact hmap

end FixedGateEQP
