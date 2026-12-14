-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proof of T08 — Polycyclic Normal Form, Subgroup Uniform Overlap, and Solvable Derived Bound
-/

@[expose] public section

namespace FixedGateEQP

open scoped BigOperators

private lemma t08_coord_one {G : Type*} [Group G] {J K : Subgroup G} {p : ℕ}
    (step : PrimeCyclicStep G J K p) : step.coord 1 = 0 := by
  have h := step.coord_mul 1 1
  rw [mul_one] at h
  have h2 := congrArg (· - step.coord 1) h
  simpa using h2.symm

private lemma t08_coord_inv {G : Type*} [Group G] {J K : Subgroup G} {p : ℕ}
    (step : PrimeCyclicStep G J K p) (a : K) : step.coord a⁻¹ = -step.coord a := by
  have h := step.coord_mul a a⁻¹
  rw [mul_inv_cancel, t08_coord_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma t08_coord_pow {G : Type*} [Group G] {J K : Subgroup G} {p : ℕ}
    (step : PrimeCyclicStep G J K p) (a : K) (n : ℕ) :
    step.coord (a ^ n) = (n : ZMod p) * step.coord a := by
  induction n with
  | zero => simp [t08_coord_one]
  | succ n ih =>
    rw [pow_succ, step.coord_mul, ih, Nat.cast_succ, add_mul, one_mul]

private def t08_initChain {G : Type*} [Group G] {h : ℕ}
    (chain : PrimePolycyclicChain G (h + 1)) : PrimePolycyclicChain G h where
  tower i := chain.tower i.castSucc
  bot_eq := chain.bot_eq
  primeIdx i := chain.primeIdx i.castSucc
  step i := chain.step i.castSucc

private lemma t08_finRange_reverse_succ (h : ℕ) :
    (List.finRange (h + 1)).reverse =
      Fin.last h :: ((List.finRange h).reverse.map Fin.castSucc) := by
  rw [List.finRange_succ_last, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.map_reverse]

private lemma t08_polycyclicWord_succ {G : Type*} [Group G] {h : ℕ}
    (chain : PrimePolycyclicChain G (h + 1))
    (e : ∀ i : Fin (h + 1), Fin (chain.primeIdx i)) :
    polycyclicWord chain e =
      ((chain.step (Fin.last h)).lift : G) ^ (e (Fin.last h)).val *
        polycyclicWord (t08_initChain chain) (fun i => e i.castSucc) := by
  unfold polycyclicWord t08_initChain
  rw [t08_finRange_reverse_succ, List.map_cons, List.prod_cons, List.map_map]
  rfl

private lemma t08_polycyclic_normal_form :
    ∀ {h : ℕ} {G : Type*} [Group G] (chain : PrimePolycyclicChain G h),
      (∀ e : ∀ i : Fin h, Fin (chain.primeIdx i),
        polycyclicWord chain e ∈ chain.tower (Fin.last h)) ∧
      (∀ z ∈ chain.tower (Fin.last h),
        ∃! e : ∀ i : Fin h, Fin (chain.primeIdx i), polycyclicWord chain e = z) := by
  intro h
  induction h with
  | zero =>
    intro G _ chain
    have hbot : chain.tower (Fin.last 0) = ⊥ := chain.bot_eq
    constructor
    · intro e
      rw [hbot]
      unfold polycyclicWord
      simp
    · intro z hz
      rw [hbot, Subgroup.mem_bot] at hz
      subst hz
      refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
      · unfold polycyclicWord; simp
      · intro e' _; funext i; exact Fin.elim0 i
  | succ h ih =>
    intro G _ chain
    have hih := ih (t08_initChain chain)
    set st := chain.step (Fin.last h)
    have : NeZero (chain.primeIdx (Fin.last h)) := ⟨st.hPrime.ne_zero⟩
    have hlast_eq : (Fin.last h).succ = Fin.last (h + 1) := rfl
    have hcast_eq : (Fin.last h).castSucc = Fin.castSucc (Fin.last h) := rfl
    have hmem_all : ∀ e : ∀ i : Fin (h + 1), Fin (chain.primeIdx i),
        polycyclicWord chain e ∈ chain.tower (Fin.last (h + 1)) := by
      intro e
      rw [t08_polycyclicWord_succ]
      have h1 : ((st.lift : G) ^ (e (Fin.last h)).val) ∈ chain.tower (Fin.last (h + 1)) :=
        Subgroup.pow_mem _ st.lift.2 _
      have h2 : polycyclicWord (t08_initChain chain) (fun i => e i.castSucc) ∈
          chain.tower (Fin.last h).castSucc := hih.1 (fun i => e i.castSucc)
      exact Subgroup.mul_mem _ h1 (st.hJK h2)
    refine ⟨hmem_all, ?_⟩
    intro z hz
    let zK : chain.tower (Fin.last h).succ := ⟨z, hz⟩
    let k0 : Fin (chain.primeIdx (Fin.last h)) :=
      ⟨(st.coord zK).val, (st.coord zK).val_lt⟩
    let yK : chain.tower (Fin.last h).succ := (st.lift ^ k0.val)⁻¹ * zK
    have hy_coord : st.coord yK = 0 := by
      dsimp only [yK]
      rw [st.coord_mul, t08_coord_inv, t08_coord_pow, st.coord_lift, mul_one]
      dsimp only [k0]
      rw [ZMod.natCast_zmod_val, neg_add_cancel]
    have hy_mem : (yK : G) ∈ (t08_initChain chain).tower (Fin.last h) :=
      (st.coord_eq_zero_iff yK).mp hy_coord
    rcases hih.2 (yK : G) hy_mem with ⟨e0, he0_eq, he0_uniq⟩
    let e0' : ∀ i : Fin h, Fin (chain.primeIdx i.castSucc) := e0
    let eFull : ∀ i : Fin (h + 1), Fin (chain.primeIdx i) :=
      Fin.lastCases k0 e0'
    refine ⟨eFull, ?_, ?_⟩
    · dsimp only
      rw [t08_polycyclicWord_succ]
      have hlast : eFull (Fin.last h) = k0 := Fin.lastCases_last
      have hcast : (fun i : Fin h => eFull i.castSucc) = e0 := by
        funext i; exact Fin.lastCases_castSucc i
      rw [hlast, hcast, he0_eq]
      change ((st.lift : G) ^ k0.val) * (((st.lift : G) ^ k0.val)⁻¹ * z) = z
      exact mul_inv_cancel_left _ _
    · intro e' he'
      have hsub_mem : polycyclicWord (t08_initChain chain) (fun i => e' i.castSucc) ∈
          chain.tower (Fin.last h).castSucc := hih.1 (fun i => e' i.castSucc)
      let y' : chain.tower (Fin.last h).succ :=
        ⟨polycyclicWord (t08_initChain chain) (fun i => e' i.castSucc), st.hJK hsub_mem⟩
      have hy'_coord : st.coord y' = 0 := (st.coord_eq_zero_iff y').mpr hsub_mem
      have hzK_eq : zK = st.lift ^ (e' (Fin.last h)).val * y' := by
        apply Subtype.ext
        change z = ((st.lift : G) ^ (e' (Fin.last h)).val) *
          polycyclicWord (t08_initChain chain) (fun i => e' i.castSucc)
        rw [← he', t08_polycyclicWord_succ]
      have hcoord_eq : st.coord zK = ((e' (Fin.last h)).val : ZMod (chain.primeIdx (Fin.last h))) := by
        rw [hzK_eq, st.coord_mul, t08_coord_pow, st.coord_lift, mul_one, hy'_coord, add_zero]
      have hk_eq : e' (Fin.last h) = k0 := by
        apply Fin.ext
        dsimp only [k0]
        rw [hcoord_eq, ZMod.val_natCast_of_lt (e' (Fin.last h)).isLt]
      have hy'_eq : polycyclicWord (t08_initChain chain) (fun i => e' i.castSucc) = (yK : G) := by
        have h1 : (st.lift : G) ^ k0.val *
            polycyclicWord (t08_initChain chain) (fun i => e' i.castSucc) = z := by
          rw [← hk_eq, ← t08_polycyclicWord_succ, he']
        calc polycyclicWord (t08_initChain chain) (fun i => e' i.castSucc)
            = ((st.lift : G) ^ k0.val)⁻¹ * ((st.lift : G) ^ k0.val *
                polycyclicWord (t08_initChain chain) (fun i => e' i.castSucc)) :=
              (inv_mul_cancel_left _ _).symm
          _ = ((st.lift : G) ^ k0.val)⁻¹ * z := by rw [h1]
          _ = (yK : G) := rfl
      have he0_eq' : (fun i : Fin h => e' i.castSucc) = e0 := he0_uniq _ hy'_eq
      funext i
      refine Fin.lastCases ?_ ?_ i
      · change e' (Fin.last h) = Fin.lastCases k0 e0' (Fin.last h)
        rw [hk_eq, Fin.lastCases_last]
      · intro j
        change e' j.castSucc = Fin.lastCases k0 e0' j.castSucc
        rw [Fin.lastCases_castSucc]
        exact congrFun he0_eq' j

private lemma t08_derivedSeries_bot_of_eq_succ {G : Type*} [Group G] (hsol : Group.IsSolvable G)
    (k : ℕ) (heq : derivedSeries G (k + 1) = derivedSeries G k) :
    derivedSeries G k = ⊥ := by
  have hconst : ∀ m : ℕ, derivedSeries G (k + m) = derivedSeries G k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show k + (m + 1) = (k + m) + 1 by omega, derivedSeries_succ, ih, ← derivedSeries_succ, heq]
  rcases hsol.solvable with ⟨n, hn⟩
  have hle : derivedSeries G (k + n) ≤ derivedSeries G n :=
    derivedSeries_antitone G (Nat.le_add_left n k)
  rw [hconst n, hn] at hle
  exact le_bot_iff.mp hle

private lemma t08_card_derivedSeries_step {G : Type*} [Group G] [Fintype G]
    (hsol : Group.IsSolvable G) (k : ℕ) (hne : derivedSeries G k ≠ ⊥) :
    2 * Nat.card (derivedSeries G (k + 1)) ≤ Nat.card (derivedSeries G k) := by
  have hle : derivedSeries G (k + 1) ≤ derivedSeries G k := derivedSeries_antitone G (Nat.le_succ k)
  have hne_step : derivedSeries G (k + 1) ≠ derivedSeries G k := fun h =>
    hne (t08_derivedSeries_bot_of_eq_succ hsol k h)
  have hlt : derivedSeries G (k + 1) < derivedSeries G k := lt_of_le_of_ne hle hne_step
  have hdvd : Nat.card (derivedSeries G (k + 1)) ∣ Nat.card (derivedSeries G k) :=
    Subgroup.card_dvd_of_le hle
  have hcard_lt : Nat.card (derivedSeries G (k + 1)) < Nat.card (derivedSeries G k) := by
    classical
    simp only [Nat.card_eq_fintype_card]
    exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hlt)
  rcases hdvd with ⟨q, hq⟩
  have hpos : 0 < Nat.card (derivedSeries G (k + 1)) := Nat.card_pos
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt2
    have hq01 : q = 0 ∨ q = 1 := by omega
    rcases hq01 with rfl | rfl <;> omega
  nlinarith

private lemma t08_card_derivedSeries_bound {G : Type*} [Group G] [Fintype G]
    (hsol : Group.IsSolvable G) :
    ∀ k : ℕ, derivedSeries G k ≠ ⊥ →
      2 ^ k * Nat.card (derivedSeries G k) ≤ Nat.card G := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [pow_zero, one_mul, derivedSeries_zero]
    exact le_of_eq (Nat.card_congr Subgroup.topEquiv.toEquiv)
  | succ k ih =>
    intro hne
    have hne_k : derivedSeries G k ≠ ⊥ := by
      intro hbot
      apply hne
      have hle : derivedSeries G (k + 1) ≤ derivedSeries G k := derivedSeries_antitone G (Nat.le_succ k)
      rw [hbot] at hle
      exact le_bot_iff.mp hle
    have h1 := t08_card_derivedSeries_step hsol k hne_k
    have h2 := ih hne_k
    have hpow : 2 ^ (k + 1) * Nat.card (derivedSeries G (k + 1)) =
        2 ^ k * (2 * Nat.card (derivedSeries G (k + 1))) := by ring
    rw [hpow]
    exact le_trans (Nat.mul_le_mul_left (2 ^ k) h1) h2

theorem t08_polycyclic_normal_form_and_solvable_derived_bound :
    (∀ {G : Type*} [Group G] {h : ℕ} (chain : PrimePolycyclicChain G h),
      (∀ e : ∀ i : Fin h, Fin (chain.primeIdx i),
        polycyclicWord chain e ∈ chain.tower (Fin.last h)) ∧
      (∀ z ∈ chain.tower (Fin.last h),
        ∃! e : ∀ i : Fin h, Fin (chain.primeIdx i), polycyclicWord chain e = z)) ∧
    (∀ {G : Type*} [Group G] [Fintype G] {h : ℕ} (chain : PrimePolycyclicChain G h)
      [Fintype (chain.tower (Fin.last h))],
      Fintype.card (chain.tower (Fin.last h)) = ∏ i : Fin h, chain.primeIdx i) ∧
    (∀ {G : Type*} [Group G] [Fintype G] (K : Subgroup G)
      [DecidablePred (· ∈ K)] [Fintype K] (z : G) (q_K : ℝ),
      groupVecInner (subgroupUniformState K) (leftMulState z (subgroupUniformState K)) =
        (if z ∈ K then (1 : ℂ) else 0) ∧
      ((3 / 4 : ℝ) < q_K → (1 / 2 : ℝ) < 9 / 16 ∧ (9 / 16 : ℝ) < q_K ^ 2)) ∧
    (∀ {G : Type*} [Group G] [Fintype G] (ℓ : ℕ),
      Group.IsSolvable G → Fintype.card G ≤ 2 ^ ℓ → derivedSeries G ℓ = ⊥) ∧
    (∀ {G : Type*} [Group G] (J : Subgroup G) [J.Normal] (L : Set G) (w : G),
      (∀ u ∈ L, w * u * w⁻¹ * u⁻¹ ∈ J) →
      let K : Subgroup G := J ⊔ Subgroup.closure L
      ∀ k ∈ K, w * k * w⁻¹ ∈ K ∧ w⁻¹ * k * w ∈ K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ h chain
    exact t08_polycyclic_normal_form chain
  · intro G _ _ h chain _
    have hnf := t08_polycyclic_normal_form chain
    let f : (∀ i : Fin h, Fin (chain.primeIdx i)) → chain.tower (Fin.last h) :=
      fun e => ⟨polycyclicWord chain e, hnf.1 e⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro e₁ e₂ heq
        have hval : polycyclicWord chain e₁ = polycyclicWord chain e₂ := congrArg Subtype.val heq
        rcases hnf.2 (polycyclicWord chain e₂) (hnf.1 e₂) with ⟨e0, _, huniq⟩
        exact (huniq e₁ hval).trans (huniq e₂ rfl).symm
      · rintro ⟨z, hz⟩
        rcases hnf.2 z hz with ⟨e, he, _⟩
        exact ⟨e, Subtype.ext he⟩
    have hcard := Fintype.card_of_bijective hbij
    rw [← hcard, Fintype.card_pi]
    simp [Fintype.card_fin]
  · intro G _ _ K _ _ z q_K
    constructor
    · unfold groupVecInner leftMulState subgroupUniformState
      have hcard_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := K)
      have hsqrt_ne : (Real.sqrt (Fintype.card K : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hcard_pos))
      have hstar : star ((Real.sqrt (Fintype.card K : ℝ) : ℂ)⁻¹) =
          ((Real.sqrt (Fintype.card K : ℝ) : ℂ)⁻¹) := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (Fintype.card K : ℝ) : ℂ)⁻¹) *
          ((Real.sqrt (Fintype.card K : ℝ) : ℂ)⁻¹) = ((Fintype.card K : ℂ)⁻¹) := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hcard_pos),
          Complex.ofReal_natCast]
      by_cases hz : z ∈ K
      · simp only [hz, ↓reduceIte]
        have hmem_iff : ∀ x : G, z⁻¹ * x ∈ K ↔ x ∈ K := fun x => by
          constructor
          · intro h
            have := K.mul_mem hz h
            rwa [mul_inv_cancel_left] at this
          · intro h
            exact K.mul_mem (K.inv_mem hz) h
        have hsum : ∑ x : G, star (if x ∈ K then (Real.sqrt (Fintype.card K : ℝ) : ℂ)⁻¹ else 0) *
            (if z⁻¹ * x ∈ K then (Real.sqrt (Fintype.card K : ℝ) : ℂ)⁻¹ else 0) =
            ∑ x : G, if x ∈ K then ((Fintype.card K : ℂ)⁻¹) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ K
          · simp only [hx, (hmem_iff x).mpr hx, ↓reduceIte, hstar, hsq]
          · simp only [hx, ↓reduceIte, star_zero, zero_mul]
        rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hfilt : (Finset.univ.filter (· ∈ K)).card = Fintype.card K := by
          rw [← Fintype.card_subtype]
        rw [hfilt]
        exact mul_inv_cancel₀ (by exact_mod_cast (ne_of_gt (Fintype.card_pos (α := K))))
      · simp only [hz, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x ∈ K
        · have hzx : z⁻¹ * x ∉ K := by
            intro h
            apply hz
            have h1 := K.mul_mem hx (K.inv_mem h)
            simpa [mul_assoc] using h1
          simp only [hx, hzx, ↓reduceIte, mul_zero]
        · simp only [hx, ↓reduceIte, star_zero, zero_mul]
    · intro hq
      constructor <;> nlinarith
  · intro G _ _ ℓ hsol hcard
    by_contra hne
    have h1 := t08_card_derivedSeries_bound hsol ℓ hne
    have hgt1 : 1 < Nat.card (derivedSeries G ℓ) := by
      classical
      simp only [Nat.card_eq_fintype_card]
      by_contra hle1
      have hcard1 : Fintype.card (derivedSeries G ℓ) = 1 :=
        le_antisymm (not_lt.mp hle1) Fintype.card_pos
      apply hne
      rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      have : Subsingleton (derivedSeries G ℓ) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : derivedSeries G ℓ) 1)
    have h2 : 2 ^ ℓ * 2 ≤ Nat.card G := le_trans (Nat.mul_le_mul_left (2 ^ ℓ) hgt1) h1
    rw [Nat.card_eq_fintype_card] at h2
    have hpow_pos : 0 < 2 ^ ℓ := pow_pos (by norm_num) ℓ
    omega
  · intro G _ J hJ L w hcomm
    dsimp only
    set K : Subgroup G := J ⊔ Subgroup.closure L
    let S : Subgroup G :=
      { carrier := { k : G | w * k * w⁻¹ ∈ K ∧ w⁻¹ * k * w ∈ K }
        one_mem' := by simp [K.one_mem]
        mul_mem' := by
          intro a b ha hb
          constructor
          · have : w * (a * b) * w⁻¹ = (w * a * w⁻¹) * (w * b * w⁻¹) := by group
            rw [this]; exact K.mul_mem ha.1 hb.1
          · have : w⁻¹ * (a * b) * w = (w⁻¹ * a * w) * (w⁻¹ * b * w) := by group
            rw [this]; exact K.mul_mem ha.2 hb.2
        inv_mem' := by
          intro a ha
          constructor
          · have : w * a⁻¹ * w⁻¹ = (w * a * w⁻¹)⁻¹ := by group
            rw [this]; exact K.inv_mem ha.1
          · have : w⁻¹ * a⁻¹ * w = (w⁻¹ * a * w)⁻¹ := by group
            rw [this]; exact K.inv_mem ha.2 }
    have hKS : K ≤ S := by
      refine sup_le ?_ ?_
      · intro j hj
        exact ⟨(le_sup_left : J ≤ K) (hJ.conj_mem j hj w), (le_sup_left : J ≤ K) (hJ.conj_mem' j hj w)⟩
      · rw [Subgroup.closure_le]
        intro u hu
        have hc : w * u * w⁻¹ * u⁻¹ ∈ J := hcomm u hu
        have huK : u ∈ K := (le_sup_right : Subgroup.closure L ≤ K) (Subgroup.subset_closure hu)
        constructor
        · have heq : w * u * w⁻¹ = (w * u * w⁻¹ * u⁻¹) * u := by group
          rw [heq]
          exact K.mul_mem ((le_sup_left : J ≤ K) hc) huK
        · have hj' : w⁻¹ * (w * u * w⁻¹ * u⁻¹)⁻¹ * w ∈ J :=
            hJ.conj_mem' _ (J.inv_mem hc) w
          have heq : w⁻¹ * u * w = (w⁻¹ * (w * u * w⁻¹ * u⁻¹)⁻¹ * w) * u := by group
          rw [heq]
          exact K.mul_mem ((le_sup_left : J ≤ K) hj') huK
    intro k hk
    exact hKS hk

end FixedGateEQP
