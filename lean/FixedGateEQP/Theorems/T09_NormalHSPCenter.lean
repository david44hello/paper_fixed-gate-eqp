-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FixedGateEQP.Core.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Proof of T09 — Prime-Index Normal HSP Structural Split and Exact Center Presentation
-/

@[expose] public section

namespace FixedGateEQP

open scoped BigOperators

private lemma t09_eq_top_of_gt_prime_index {B : Type*} [Group B] {A M : Subgroup B} {p : ℕ}
    (hp : p.Prime) (hidx : A.index = p) (hAM : A < M) : M = ⊤ := by
  have hmul : A.relIndex M * M.index = A.index := Subgroup.relIndex_mul_index (le_of_lt hAM)
  rw [hidx] at hmul
  have hrel_ne1 : A.relIndex M ≠ 1 := by
    intro h1
    have hMA : M ≤ A := Subgroup.relIndex_eq_one.mp h1
    exact not_le_of_gt hAM hMA
  rcases (Nat.dvd_prime hp).mp ⟨M.index, hmul.symm⟩ with h1 | hp_eq
  · exact absurd h1 hrel_ne1
  · rw [hp_eq] at hmul
    have hM1 : M.index = 1 := by
      have hp0 : 0 < p := hp.pos
      nlinarith
    exact Subgroup.index_eq_one.mp hM1

private lemma t09_mem_mul_normal {B : Type*} [Group B] (A H : Subgroup B) [hA : A.Normal]
    (hsup : A ⊔ H = ⊤) (b : B) : ∃ a ∈ A, ∃ h ∈ H, b = a * h := by
  have hb : b ∈ ((H ⊔ A : Subgroup B) : Set B) := by rw [sup_comm, hsup]; trivial
  rw [Subgroup.mul_normal H A] at hb
  rcases hb with ⟨h, hh, a, ha, hab⟩
  have ha' : h * a * h⁻¹ ∈ A := hA.conj_mem a ha h
  refine ⟨h * a * h⁻¹, ha', h, hh, ?_⟩
  rw [← hab]; group

private lemma t09_step_card_bound {Q : Type*} [Group Q] [Fintype Q]
    (H : Subgroup Q) (g : Q) (q : ℕ) (hq : 1 ≤ q)
    (hconj1 : ∀ x ∈ H, g * x * g⁻¹ ∈ H)
    (hconj2 : ∀ x ∈ H, g⁻¹ * x * g ∈ H)
    (hpow : g ^ q ∈ H) :
    Nat.card (H ⊔ Subgroup.zpowers g : Subgroup Q) ≤ q * Nat.card H := by
  have hconj_pow : ∀ (n : ℕ) (x : Q), x ∈ H → g ^ n * x * (g ^ n)⁻¹ ∈ H := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      have heq : g ^ (n + 1) * x * (g ^ (n + 1))⁻¹ = g * (g ^ n * x * (g ^ n)⁻¹) * g⁻¹ := by
        rw [pow_succ']; group
      rw [heq]
      exact hconj1 _ (ih x hx)
  have hconj_inv_pow : ∀ (n : ℕ) (x : Q), x ∈ H → (g ^ n)⁻¹ * x * g ^ n ∈ H := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      have heq : (g ^ (n + 1))⁻¹ * x * g ^ (n + 1) = (g ^ n)⁻¹ * (g⁻¹ * x * g) * g ^ n := by
        rw [pow_succ']; group
      rw [heq]
      exact ih _ (hconj2 x hx)
  let S : Subgroup Q :=
    { carrier := { x : Q | ∃ (e : Fin q) (y : Q), y ∈ H ∧ x = g ^ e.val * y }
      one_mem' := ⟨⟨0, by omega⟩, 1, H.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨e₁, y₁, hy₁, rfl⟩ ⟨e₂, y₂, hy₂, rfl⟩
        let d := (e₁.val + e₂.val) / q
        let r := (e₁.val + e₂.val) % q
        have hr_lt : r < q := Nat.mod_lt _ (by omega)
        have hdiv : q * d + r = e₁.val + e₂.val := Nat.div_add_mod (e₁.val + e₂.val) q
        have hconj_y₁ : (g ^ e₂.val)⁻¹ * y₁ * g ^ e₂.val ∈ H := hconj_inv_pow e₂.val y₁ hy₁
        have hgd : (g ^ q) ^ d ∈ H := H.pow_mem hpow d
        refine ⟨⟨r, hr_lt⟩, (g ^ q) ^ d * ((g ^ e₂.val)⁻¹ * y₁ * g ^ e₂.val) * y₂,
          H.mul_mem (H.mul_mem hgd hconj_y₁) hy₂, ?_⟩
        have hgr : g ^ e₁.val * g ^ e₂.val = g ^ r * (g ^ q) ^ d := by
          rw [← pow_add, ← pow_mul, ← pow_add, add_comm r (q * d), hdiv]
        calc g ^ e₁.val * y₁ * (g ^ e₂.val * y₂)
            = (g ^ e₁.val * g ^ e₂.val) * ((g ^ e₂.val)⁻¹ * y₁ * g ^ e₂.val) * y₂ := by group
          _ = (g ^ r * (g ^ q) ^ d) * ((g ^ e₂.val)⁻¹ * y₁ * g ^ e₂.val) * y₂ := by rw [hgr]
          _ = g ^ r * ((g ^ q) ^ d * ((g ^ e₂.val)⁻¹ * y₁ * g ^ e₂.val) * y₂) := by group
      inv_mem' := by
        rintro _ ⟨e, y, hy, rfl⟩
        by_cases he : e.val = 0
        · refine ⟨⟨0, by omega⟩, y⁻¹, H.inv_mem hy, ?_⟩
          simp [he]
        · have he_lt : e.val < q := e.isLt
          have hrem_lt : q - e.val < q := by omega
          have hy' : g ^ e.val * y⁻¹ * (g ^ e.val)⁻¹ ∈ H := hconj_pow e.val y⁻¹ (H.inv_mem hy)
          refine ⟨⟨q - e.val, hrem_lt⟩, (g ^ q)⁻¹ * (g ^ e.val * y⁻¹ * (g ^ e.val)⁻¹),
            H.mul_mem (H.inv_mem hpow) hy', ?_⟩
          have hginv : (g ^ e.val)⁻¹ = g ^ (q - e.val) * (g ^ q)⁻¹ := by
            have hsum : q - e.val + e.val = q := Nat.sub_add_cancel (le_of_lt he_lt)
            have hmul : g ^ (q - e.val) * g ^ e.val = g ^ q := by rw [← pow_add, hsum]
            calc (g ^ e.val)⁻¹ = g ^ (q - e.val) * (g ^ (q - e.val) * g ^ e.val)⁻¹ := by group
              _ = g ^ (q - e.val) * (g ^ q)⁻¹ := by rw [hmul]
          calc (g ^ e.val * y)⁻¹
              = (g ^ e.val)⁻¹ * (g ^ e.val * y⁻¹ * (g ^ e.val)⁻¹) := by group
            _ = g ^ (q - e.val) * ((g ^ q)⁻¹ * (g ^ e.val * y⁻¹ * (g ^ e.val)⁻¹)) := by
                rw [hginv]; group }
  have hle_S : H ⊔ Subgroup.zpowers g ≤ S := by
    refine sup_le ?_ ?_
    · intro y hy; exact ⟨⟨0, by omega⟩, y, hy, by simp⟩
    · rw [Subgroup.zpowers_le]
      by_cases hq1 : q = 1
      · refine ⟨⟨0, by omega⟩, g, ?_, by simp⟩
        simpa [hq1] using hpow
      · exact ⟨⟨1, by omega⟩, 1, H.one_mem, by simp⟩
  classical
  let f : Fin q × H → Q := fun p => g ^ p.1.val * p.2.1
  have hsub : (H ⊔ Subgroup.zpowers g : Subgroup Q).carrier ⊆ Set.range f := by
    intro x hx
    rcases hle_S hx with ⟨e, y, hy, rfl⟩
    exact ⟨⟨e, ⟨y, hy⟩⟩, rfl⟩
  let gmap : (H ⊔ Subgroup.zpowers g : Subgroup Q) → Fin q × H := fun x =>
    Classical.choose (hsub x.2)
  have hgmap_inj : Function.Injective gmap := by
    intro x₁ x₂ heq
    apply Subtype.ext
    have h1 : f (gmap x₁) = x₁.1 := Classical.choose_spec (hsub x₁.2)
    have h2 : f (gmap x₂) = x₂.1 := Classical.choose_spec (hsub x₂.2)
    rw [← h1, ← h2, heq]
  have hcard_le := Fintype.card_le_of_injective gmap hgmap_inj
  simp only [Nat.card_eq_fintype_card]
  simpa [Fintype.card_prod, Fintype.card_fin] using hcard_le

theorem t09_normal_hsp_structural_split_and_center_presentation :
    (∀ {B : Type*} [Group B] [Fintype B] (A L : Subgroup B)
      [A.Normal] [L.Normal] [Fintype L]
      (p : ℕ) [Fact p.Prime] (t : B),
      A.index = p →
      A ⊓ L = ⊥ →
      t ∉ A →
      L ≤ Subgroup.centralizer (A : Set B) ∧
      (L = ⊥ ∨
        (Fintype.card L = p ∧
         ∃ a ∈ A,
           (∀ x ∈ A, t * x * t⁻¹ = a * x * a⁻¹) ∧
           L ≤ Subgroup.closure
             ({a⁻¹ * t} ∪ (((Subgroup.center A).map A.subtype : Subgroup B) : Set B)))) ∧
      (∀ z : B, z ∈ Subgroup.centralizer (A : Set B) → z ∉ A →
        Subgroup.centralizer (A : Set B) =
          Subgroup.closure
            ({z} ∪ (((Subgroup.center A).map A.subtype : Subgroup B) : Set B)) ∧
        ∀ x ∈ Subgroup.centralizer (A : Set B),
          ∀ y ∈ Subgroup.centralizer (A : Set B), x * y = y * x)) ∧
    (∀ {A : Type*} [Group A] [Fintype A] (T : Set A)
      (r : ℕ) (I : Fin (r + 1) → Subgroup (MulAut A))
      (q : Fin r → ℕ) (u : Fin r → A) (lift : MulAut A → A)
      [Fintype (MulAut.conj (G := A)).range],
      let inn := MulAut.conj (G := A)
      Subgroup.closure T = ⊤ →
      I 0 = ⊥ →
      I (Fin.last r) = inn.range →
      (∀ i : Fin r, 1 ≤ q i) →
      (∀ i : Fin r, (inn (u i)) ^ (q i) ∈ I i.castSucc) →
      (∀ i j : Fin r, i < j →
        inn (u j) * inn (u i) * (inn (u j))⁻¹ ∈ I j.castSucc ∧
        (inn (u j))⁻¹ * inn (u i) * inn (u j) ∈ I j.castSucc) →
      (∀ γ ∈ inn.range, inn (lift γ) = γ) →
      (∀ (j : Fin (r + 1)) (γ : MulAut A), γ ∈ I j →
        lift γ ∈ Subgroup.closure { x : A | ∃ i : Fin r, i.castSucc < j ∧ x = u i }) →
      Fintype.card inn.range = ∏ i : Fin r, q i →
      Subgroup.closure (centerRelators T q u lift) = Subgroup.center A) := by
  constructor
  · intro B _ _ A L hAn hLn _ p hpF t hidx hinf htA
    have hp : p.Prime := hpF.out
    have hL_cent : L ≤ Subgroup.centralizer (A : Set B) := by
      intro l hl
      rw [Subgroup.mem_centralizer_iff]
      intro a ha
      have h1 : a * l * a⁻¹ * l⁻¹ ∈ A := by
        have : a * l * a⁻¹ * l⁻¹ = a * (l * a⁻¹ * l⁻¹) := by group
        rw [this]
        exact A.mul_mem ha (hAn.conj_mem a⁻¹ (A.inv_mem ha) l)
      have h2 : a * l * a⁻¹ * l⁻¹ ∈ L :=
        L.mul_mem (hLn.conj_mem l hl a) (L.inv_mem hl)
      have hbot : a * l * a⁻¹ * l⁻¹ ∈ A ⊓ L := ⟨h1, h2⟩
      rw [hinf, Subgroup.mem_bot] at hbot
      calc a * l = (a * l * a⁻¹ * l⁻¹) * (l * a) := by group
        _ = 1 * (l * a) := by rw [hbot]
        _ = l * a := one_mul _
    refine ⟨hL_cent, ?_, ?_⟩
    · by_cases hLA : L ≤ A
      · left
        rw [← inf_eq_right.mpr hLA, hinf]
      · right
        have hlt : A < A ⊔ L := lt_of_le_of_ne le_sup_left (fun heq => hLA (heq ▸ le_sup_right))
        have htop : A ⊔ L = ⊤ := t09_eq_top_of_gt_prime_index hp hidx hlt
        let φ : L →* B ⧸ A := (QuotientGroup.mk' A).comp L.subtype
        have hφ_inj : Function.Injective φ := by
          rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          intro ⟨l, hl⟩ hker
          apply Subtype.ext
          change l = 1
          have hlA : l ∈ A := (QuotientGroup.eq_one_iff l).mp hker
          have : l ∈ A ⊓ L := ⟨hlA, hl⟩
          rwa [hinf, Subgroup.mem_bot] at this
        have hφ_surj : Function.Surjective φ := by
          intro q
          rcases QuotientGroup.mk'_surjective A q with ⟨b, rfl⟩
          rcases t09_mem_mul_normal A L htop b with ⟨a, ha, l, hl, rfl⟩
          refine ⟨⟨l, hl⟩, ?_⟩
          change QuotientGroup.mk l = QuotientGroup.mk (a * l)
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a).mpr ha, one_mul]
        have hcardL : Fintype.card L = p := by
          classical
          have heq := Fintype.card_of_bijective ⟨hφ_inj, hφ_surj⟩
          rw [heq, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
        rcases t09_mem_mul_normal A L htop t with ⟨a, ha, l, hl, ht_eq⟩
        have hl_eq : l = a⁻¹ * t := by rw [ht_eq, inv_mul_cancel_left]
        have hl_ne1 : l ≠ 1 := by
          intro h1
          apply htA
          rw [ht_eq, h1, mul_one]
          exact ha
        have hconj_t : ∀ x ∈ A, t * x * t⁻¹ = a * x * a⁻¹ := by
          intro x hx
          have hlx : x * l = l * x := (Subgroup.mem_centralizer_iff.mp (hL_cent hl)) x hx
          calc t * x * t⁻¹ = a * (l * x) * l⁻¹ * a⁻¹ := by rw [ht_eq]; group
            _ = a * (x * l) * l⁻¹ * a⁻¹ := by rw [← hlx]
            _ = a * x * a⁻¹ := by group
        have hL_le : L ≤ Subgroup.zpowers l := by
          have hz_le : Subgroup.zpowers l ≤ L := Subgroup.zpowers_le.mpr hl
          have hcard_dvd : Nat.card (Subgroup.zpowers l) ∣ Nat.card L :=
            Subgroup.card_dvd_of_le hz_le
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardL] at hcard_dvd
          have hcard_gt1 : 1 < Nat.card (Subgroup.zpowers l) := by
            classical
            simp only [Nat.card_eq_fintype_card]
            by_contra hle1
            have h1 : Fintype.card (Subgroup.zpowers l) = 1 :=
              le_antisymm (not_lt.mp hle1) Fintype.card_pos
            have : Subsingleton (Subgroup.zpowers l) :=
              Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
            exact hl_ne1 (congrArg Subtype.val
              (Subsingleton.elim (⟨l, Subgroup.mem_zpowers l⟩ : Subgroup.zpowers l) 1))
          rw [Nat.card_eq_fintype_card] at hcard_gt1
          rcases (Nat.dvd_prime hp).mp hcard_dvd with h1 | hp_eq
          · omega
          · classical
            have hEq : Subgroup.zpowers l = L := by
              apply SetLike.ext'
              exact Set.eq_of_subset_of_card_le (SetLike.coe_subset_coe.mpr hz_le)
                (by simp [hp_eq, hcardL])
            exact le_of_eq hEq.symm
        refine ⟨hcardL, a, ha, hconj_t, le_trans hL_le ?_⟩
        rw [hl_eq, Subgroup.zpowers_le]
        exact Subgroup.subset_closure (Or.inl rfl)
    · intro z hzC hzA
      set C := Subgroup.centralizer (A : Set B)
      set ZA : Subgroup B := (Subgroup.center A).map A.subtype
      set S := Subgroup.closure ({z} ∪ (ZA : Set B))
      have hZA_le_C : ZA ≤ C := by
        rintro _ ⟨⟨a, haA⟩, haZ, rfl⟩
        rw [Subgroup.mem_centralizer_iff]
        intro x hxA
        have hcomm := Subgroup.mem_center_iff.mp haZ ⟨x, hxA⟩
        exact congrArg Subtype.val hcomm
      have hSC : S ≤ C := by
        rw [Subgroup.closure_le]
        exact Set.union_subset (Set.singleton_subset_iff.mpr hzC) hZA_le_C
      have hCS : C ≤ S := by
        have hlt : A < A ⊔ Subgroup.zpowers z :=
          lt_of_le_of_ne le_sup_left
            (fun heq => hzA (heq ▸ (le_sup_right : Subgroup.zpowers z ≤ _) (Subgroup.mem_zpowers z)))
        have htop : A ⊔ Subgroup.zpowers z = ⊤ := t09_eq_top_of_gt_prime_index hp hidx hlt
        intro c hc
        rcases t09_mem_mul_normal A (Subgroup.zpowers z) htop c with ⟨a, haA, w, hw, rfl⟩
        have hwC : w ∈ C := (Subgroup.zpowers_le.mpr hzC) hw
        have haC : a ∈ C := by
          have := C.mul_mem hc (C.inv_mem hwC)
          rwa [mul_inv_cancel_right] at this
        have haZA : a ∈ ZA := by
          refine ⟨⟨a, haA⟩, ?_, rfl⟩
          rw [SetLike.mem_coe, Subgroup.mem_center_iff]
          intro ⟨x, hxA⟩
          apply Subtype.ext
          exact (Subgroup.mem_centralizer_iff.mp haC) x hxA
        have haS : a ∈ S := Subgroup.subset_closure (Or.inr haZA)
        have hzS : z ∈ S := Subgroup.subset_closure (Or.inl rfl)
        have hwS : w ∈ S := (Subgroup.zpowers_le.mpr hzS) hw
        exact S.mul_mem haS hwS
      have hC_eq_S : C = S := le_antisymm hCS hSC
      refine ⟨hC_eq_S, ?_⟩
      have hgen_comm : ∀ g₁ ∈ ({z} ∪ (ZA : Set B)), ∀ g₂ ∈ ({z} ∪ (ZA : Set B)),
          g₁ * g₂ = g₂ * g₁ := by
        intro g₁ hg₁ g₂ hg₂
        rcases hg₁ with rfl | ⟨⟨a₁, ha₁A⟩, ha₁Z, rfl⟩
        · rcases hg₂ with rfl | ⟨⟨a₂, ha₂A⟩, _, rfl⟩
          · rfl
          · exact ((Subgroup.mem_centralizer_iff.mp hzC) a₂ ha₂A).symm
        · rcases hg₂ with rfl | ⟨⟨a₂, ha₂A⟩, _, rfl⟩
          · exact (Subgroup.mem_centralizer_iff.mp hzC) a₁ ha₁A
          · exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp ha₁Z ⟨a₂, ha₂A⟩)).symm
      have hcomm_gen : ∀ g₁ ∈ ({z} ∪ (ZA : Set B)), ∀ y ∈ S, g₁ * y = y * g₁ := by
        intro g₁ hg₁ y hy
        refine Subgroup.closure_induction
          (p := fun y _ => g₁ * y = y * g₁)
          (fun g₂ hg₂ => hgen_comm g₁ hg₁ g₂ hg₂)
          (by simp)
          (fun a b _ _ iha ihb => by calc g₁ * (a * b) = (g₁ * a) * b := (mul_assoc _ _ _).symm
            _ = (a * g₁) * b := by rw [iha]
            _ = a * (g₁ * b) := mul_assoc _ _ _
            _ = a * (b * g₁) := by rw [ihb]
            _ = (a * b) * g₁ := (mul_assoc _ _ _).symm)
          (fun a _ iha => by calc g₁ * a⁻¹ = a⁻¹ * (a * g₁) * a⁻¹ := by group
            _ = a⁻¹ * (g₁ * a) * a⁻¹ := by rw [← iha]
            _ = a⁻¹ * g₁ := by group)
          hy
      intro x hx y hy
      rw [hC_eq_S] at hx hy
      refine Subgroup.closure_induction
        (p := fun x _ => x * y = y * x)
        (fun g₁ hg₁ => hcomm_gen g₁ hg₁ y hy)
        (by simp)
        (fun a b _ _ iha ihb => by calc (a * b) * y = a * (b * y) := mul_assoc _ _ _
          _ = a * (y * b) := by rw [ihb]
          _ = (a * y) * b := (mul_assoc _ _ _).symm
          _ = (y * a) * b := by rw [iha]
          _ = y * (a * b) := mul_assoc _ _ _)
        (fun a _ iha => by calc a⁻¹ * y = a⁻¹ * (y * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * y) * a⁻¹ := by rw [← iha]
          _ = y * a⁻¹ := by group)
        hx
  · intro A _ _ T r I q u lift instR
    dsimp only
    let inn := MulAut.conj (G := A)
    intro hT hI0 hIr hq1 hpowI hconjI hlift_sec hlift_I hcard_inn
    set Z₀ : Subgroup A := Subgroup.closure (centerRelators T q u lift)
    have hinn_ker : ∀ x : A, inn x = 1 ↔ x ∈ Subgroup.center A := by
      intro x
      rw [Subgroup.mem_center_iff]
      constructor
      · intro h g
        have := congrArg (fun f : MulAut A => f g) h
        change x * g * x⁻¹ = g at this
        calc g * x = (x * g * x⁻¹) * x := by rw [this]
          _ = x * g := inv_mul_cancel_right _ _
      · intro h
        ext g
        change x * g * x⁻¹ = g
        rw [← h g, mul_inv_cancel_right]
    have hZ₀_le : Z₀ ≤ Subgroup.center A := by
      rw [Subgroup.closure_le]
      intro x hx
      rw [SetLike.mem_coe, ← hinn_ker]
      rcases hx with ((⟨i, rfl⟩ | ⟨i, j, _, rfl⟩) | ⟨i, j, _, rfl⟩) | ⟨a, _, rfl⟩
      · have hmem : inn (u i) ^ q i ∈ inn.range := ⟨u i ^ q i, map_pow inn (u i) (q i)⟩
        rw [map_mul, map_pow, map_inv, hlift_sec _ hmem, mul_inv_cancel]
      · have hmem : inn (u j) * inn (u i) * (inn (u j))⁻¹ ∈ inn.range :=
          ⟨u j * u i * (u j)⁻¹, by simp [map_mul, map_inv]⟩
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hlift_sec _ hmem, mul_inv_cancel]
      · have hmem : (inn (u j))⁻¹ * inn (u i) * inn (u j) ∈ inn.range :=
          ⟨(u j)⁻¹ * u i * u j, by simp [map_mul, map_inv]⟩
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hlift_sec _ hmem, mul_inv_cancel]
      · have hmem : inn a ∈ inn.range := ⟨a, rfl⟩
        rw [map_mul, map_inv, hlift_sec _ hmem, mul_inv_cancel]
    have hZ₀_norm : Z₀.Normal :=
      ⟨fun n hn g => by
        have hcomm := Subgroup.mem_center_iff.mp (hZ₀_le hn) g
        rw [hcomm, mul_inv_cancel_right]
        exact hn⟩
    let mk : A →* A ⧸ Z₀ := QuotientGroup.mk' Z₀
    let Q_sub : Fin (r + 1) → Subgroup (A ⧸ Z₀) := fun j =>
      Subgroup.closure (mk '' { x : A | ∃ i : Fin r, i.castSucc < j ∧ x = u i })
    have hmk_closure : ∀ j : Fin (r + 1),
        (Subgroup.closure { x : A | ∃ i : Fin r, i.castSucc < j ∧ x = u i }).map mk = Q_sub j := by
      intro j
      exact MonoidHom.map_closure mk _
    have hQ0 : Q_sub 0 = ⊥ := by
      dsimp only [Q_sub]
      have hempty : { x : A | ∃ i : Fin r, i.castSucc < (0 : Fin (r + 1)) ∧ x = u i } = ∅ := by
        ext x; simp
      rw [hempty, Set.image_empty, Subgroup.closure_empty]
    have hQr : Q_sub (Fin.last r) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      rcases QuotientGroup.mk'_surjective Z₀ y with ⟨x, rfl⟩
      have hxT : x ∈ Subgroup.closure T := by rw [hT]; trivial
      refine Subgroup.closure_induction
        (p := fun x _ => mk x ∈ Q_sub (Fin.last r))
        (fun a ha => ?_)
        (by simp [(Q_sub (Fin.last r)).one_mem])
        (fun a b _ _ iha ihb => by rw [map_mul]; exact (Q_sub (Fin.last r)).mul_mem iha ihb)
        (fun a _ iha => by rw [map_inv]; exact (Q_sub (Fin.last r)).inv_mem iha)
        hxT
      have hrel : a * (lift (inn a))⁻¹ ∈ Z₀ :=
        Subgroup.subset_closure (Or.inr ⟨a, ha, rfl⟩)
      have hmk_eq : mk a = mk (lift (inn a)) := by
        have h1 : mk (a * (lift (inn a))⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hrel
        rw [map_mul, map_inv] at h1
        exact eq_of_mul_inv_eq_one h1
      rw [hmk_eq, ← hmk_closure (Fin.last r)]
      exact Subgroup.mem_map_of_mem mk (hlift_I (Fin.last r) (inn a) (by rw [hIr]; exact ⟨a, rfl⟩))
    have hQ_step : ∀ j : Fin r,
        Q_sub j.succ = Q_sub j.castSucc ⊔ Subgroup.zpowers (mk (u j)) := by
      intro j
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro _ ⟨x, ⟨i, hi_lt, rfl⟩, rfl⟩
        have hle : i.val ≤ j.val := Nat.lt_succ_iff.mp hi_lt
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact (le_sup_left : Q_sub j.castSucc ≤ _) (Subgroup.subset_closure ⟨u i, ⟨i, hlt, rfl⟩, rfl⟩)
        · have hij : i = j := Fin.ext heq
          subst hij
          exact (le_sup_right : Subgroup.zpowers (mk (u i)) ≤ _) (Subgroup.mem_zpowers _)
      · refine sup_le ?_ ?_
        · rw [Subgroup.closure_le]
          rintro _ ⟨x, ⟨i, hi_lt, rfl⟩, rfl⟩
          exact Subgroup.subset_closure ⟨u i, ⟨i, lt_trans hi_lt Fin.castSucc_lt_succ, rfl⟩, rfl⟩
        · rw [Subgroup.zpowers_le]
          exact Subgroup.subset_closure ⟨u j, ⟨j, Fin.castSucc_lt_succ, rfl⟩, rfl⟩
    have hstep_card : ∀ j : Fin r,
        Nat.card (Q_sub j.succ) ≤ q j * Nat.card (Q_sub j.castSucc) := by
      classical
      intro j
      rw [hQ_step j]
      refine t09_step_card_bound (Q_sub j.castSucc) (mk (u j)) (q j) (hq1 j) ?_ ?_ ?_
      · intro x hx
        refine Subgroup.closure_induction
          (p := fun x _ => mk (u j) * x * (mk (u j))⁻¹ ∈ Q_sub j.castSucc)
          (?_)
          (by simp [(Q_sub j.castSucc).one_mem])
          (fun a b _ _ iha ihb => by
            have : mk (u j) * (a * b) * (mk (u j))⁻¹ =
                (mk (u j) * a * (mk (u j))⁻¹) * (mk (u j) * b * (mk (u j))⁻¹) := by group
            rw [this]; exact (Q_sub j.castSucc).mul_mem iha ihb)
          (fun a _ iha => by
            have : mk (u j) * a⁻¹ * (mk (u j))⁻¹ = (mk (u j) * a * (mk (u j))⁻¹)⁻¹ := by group
            rw [this]; exact (Q_sub j.castSucc).inv_mem iha)
          hx
        rintro _ ⟨x, ⟨i, hi_lt, rfl⟩, rfl⟩
        have hij : i < j := hi_lt
        have hrel : u j * u i * (u j)⁻¹ *
            (lift (inn (u j) * inn (u i) * (inn (u j))⁻¹))⁻¹ ∈ Z₀ :=
          Subgroup.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, j, hij, rfl⟩)))
        have hmk_eq : mk (u j) * mk (u i) * (mk (u j))⁻¹ =
            mk (lift (inn (u j) * inn (u i) * (inn (u j))⁻¹)) := by
          have h1 : mk (u j * u i * (u j)⁻¹ *
              (lift (inn (u j) * inn (u i) * (inn (u j))⁻¹))⁻¹) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hrel
          rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
          exact eq_of_mul_inv_eq_one h1
        rw [hmk_eq, ← hmk_closure j.castSucc]
        exact Subgroup.mem_map_of_mem mk (hlift_I j.castSucc _ (hconjI i j hij).1)
      · intro x hx
        refine Subgroup.closure_induction
          (p := fun x _ => (mk (u j))⁻¹ * x * mk (u j) ∈ Q_sub j.castSucc)
          (?_)
          (by simp [(Q_sub j.castSucc).one_mem])
          (fun a b _ _ iha ihb => by
            have : (mk (u j))⁻¹ * (a * b) * mk (u j) =
                ((mk (u j))⁻¹ * a * mk (u j)) * ((mk (u j))⁻¹ * b * mk (u j)) := by group
            rw [this]; exact (Q_sub j.castSucc).mul_mem iha ihb)
          (fun a _ iha => by
            have : (mk (u j))⁻¹ * a⁻¹ * mk (u j) = ((mk (u j))⁻¹ * a * mk (u j))⁻¹ := by group
            rw [this]; exact (Q_sub j.castSucc).inv_mem iha)
          hx
        rintro _ ⟨x, ⟨i, hi_lt, rfl⟩, rfl⟩
        have hij : i < j := hi_lt
        have hrel : (u j)⁻¹ * u i * u j *
            (lift ((inn (u j))⁻¹ * inn (u i) * inn (u j)))⁻¹ ∈ Z₀ :=
          Subgroup.subset_closure (Or.inl (Or.inr ⟨i, j, hij, rfl⟩))
        have hmk_eq : (mk (u j))⁻¹ * mk (u i) * mk (u j) =
            mk (lift ((inn (u j))⁻¹ * inn (u i) * inn (u j))) := by
          have h1 : mk ((u j)⁻¹ * u i * u j *
              (lift ((inn (u j))⁻¹ * inn (u i) * inn (u j)))⁻¹) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hrel
          rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
          exact eq_of_mul_inv_eq_one h1
        rw [hmk_eq, ← hmk_closure j.castSucc]
        exact Subgroup.mem_map_of_mem mk (hlift_I j.castSucc _ (hconjI i j hij).2)
      · have hrel : u j ^ q j * (lift (inn (u j) ^ q j))⁻¹ ∈ Z₀ :=
          Subgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))
        have hmk_eq : mk (u j) ^ q j = mk (lift (inn (u j) ^ q j)) := by
          have h1 : mk (u j ^ q j * (lift (inn (u j) ^ q j))⁻¹) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hrel
          rw [map_mul, map_pow, map_inv] at h1
          exact eq_of_mul_inv_eq_one h1
        rw [hmk_eq, ← hmk_closure j.castSucc]
        exact Subgroup.mem_map_of_mem mk (hlift_I j.castSucc _ (hpowI j))
    have hcard_prefix : ∀ n (hn : n ≤ r),
        Nat.card (Q_sub ⟨n, Nat.lt_succ_of_le hn⟩) ≤
          ∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val < n), q i := by
      intro n
      induction n with
      | zero =>
        intro _
        have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le r)⟩ : Fin (r + 1)) = 0 := rfl
        rw [h0, hQ0]
        simp
      | succ n ih =>
        intro hn
        let j : Fin r := ⟨n, hn⟩
        have hsucc_eq : (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (r + 1)) = j.succ := rfl
        have hcast_eq : (⟨n, Nat.lt_succ_of_le (Nat.le_of_lt hn)⟩ : Fin (r + 1)) = j.castSucc := rfl
        have hfilt : Finset.univ.filter (fun i : Fin r => i.val < n + 1) =
            insert j (Finset.univ.filter (fun i : Fin r => i.val < n)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          dsimp only [j]; omega
        rw [hsucc_eq, hfilt, Finset.prod_insert (by simp [j])]
        calc Nat.card (Q_sub j.succ)
            ≤ q j * Nat.card (Q_sub j.castSucc) := hstep_card j
          _ ≤ q j * ∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val < n), q i :=
              Nat.mul_le_mul_left (q j) (ih (Nat.le_of_lt hn))
    have hcard_Q_le : Nat.card (A ⧸ Z₀) ≤ Nat.card inn.range := by
      have hlast := hcard_prefix r le_rfl
      have hlast_eq : (⟨r, Nat.lt_succ_of_le le_rfl⟩ : Fin (r + 1)) = Fin.last r := rfl
      have hfilt_all : Finset.univ.filter (fun i : Fin r => i.val < r) = Finset.univ := by
        ext i; simp
      rw [hlast_eq, hQr, hfilt_all, ← hcard_inn] at hlast
      have hnat_inn : @Fintype.card (↥(MulAut.conj (G := A)).range) instR =
          Nat.card (MulAut.conj (G := A)).range :=
        (@Nat.card_eq_fintype_card (↥(MulAut.conj (G := A)).range) instR).symm
      rw [hnat_inn] at hlast
      rwa [Nat.card_congr Subgroup.topEquiv.toEquiv] at hlast
    have hker_eq : inn.ker = Subgroup.center A := by
      ext x; exact hinn_ker x
    have hcard_range_eq : Nat.card inn.range = Nat.card (A ⧸ Subgroup.center A) := by
      rw [← hker_eq]
      exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange inn).toEquiv).symm
    have hlag1 : Nat.card Z₀ * Nat.card (A ⧸ Z₀) = Nat.card A := by
      rw [mul_comm, ← Subgroup.index_eq_card]
      exact Subgroup.index_mul_card Z₀
    have hlag2 : Nat.card (Subgroup.center A) * Nat.card (A ⧸ Subgroup.center A) = Nat.card A := by
      rw [mul_comm, ← Subgroup.index_eq_card]
      exact Subgroup.index_mul_card (Subgroup.center A)
    have hcard_Z_le : Nat.card (Subgroup.center A) ≤ Nat.card Z₀ := by
      rw [hcard_range_eq] at hcard_Q_le
      have hpos : 0 < Nat.card (A ⧸ Z₀) := Nat.card_pos
      nlinarith
    classical
    have hsub : Finset.univ.filter (· ∈ Z₀) ⊆ Finset.univ.filter (· ∈ Subgroup.center A) :=
      fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hZ₀_le (Finset.mem_filter.mp hx).2⟩
    have hle_c : (Finset.univ.filter (· ∈ Subgroup.center A)).card ≤ (Finset.univ.filter (· ∈ Z₀)).card := by
      simpa only [← Fintype.card_subtype, ← Nat.card_eq_fintype_card] using hcard_Z_le
    have hfeq := Finset.eq_of_subset_of_card_le hsub hle_c
    ext x
    have := Finset.ext_iff.mp hfeq x
    simpa using this

end FixedGateEQP
