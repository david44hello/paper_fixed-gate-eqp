/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Gaussian-dyadic joint Fourier blocks with exact coset cancellation

Finite matrix existence and the sampling law from Theorem 3.1 and
Lemma 5.2. The unitary uses a finite auxiliary space with no size bound.
Uniform polynomial-time gate synthesis and algorithmic recovery are separate.
-/

@[expose] public section
noncomputable section
namespace DyadicFourier
open scoped Matrix Classical

abbrev Space (p d : ℕ) := Fin d → ZMod p

def dyadic (x : ℝ) : Prop := ∃ k : ℕ, ∃ a : ℤ, x * 2^k = (a : ℝ)

def gauss (z : ℂ) : Prop := dyadic z.re ∧ dyadic z.im

variable {p d : ℕ} [Fact p.Prime]

def phase (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (p : ℂ))

def pairing (y x : Space p d) : ZMod p := ∑ i, y i * x i

def block (α : ℝ) (φ : ZMod p → ℂ) (y x : Space p d) : ℂ :=
  (α : ℂ) * φ (pairing y x)

/-- Sum over all cosets for a normalized uniform input and orthogonal
coset labels. Each coset is counted once per member, hence the extra
factor of the subgroup size in the denominator. -/
def mass (α : ℝ) (φ : ZMod p → ℂ) (H : Submodule (ZMod p) (Space p d))
    (y : Space p d) : ℝ :=
  (∑ x : Space p d, ‖∑ h : H, block α φ y (x + h.val)‖ ^ 2) /
    ((p : ℝ)^d * Fintype.card H)

end DyadicFourier
end
end

noncomputable section
namespace DyadicFourier
open scoped Matrix Classical ComplexConjugate
open Filter Topology
variable {p d : ℕ} [Fact p.Prime]

/-! ## Arithmetic of the coefficient ring -/

theorem dyZero : dyadic 0 := ⟨0, 0, by simp⟩
theorem dyOne : dyadic 1 := ⟨0, 1, by simp⟩

theorem dyInv (k : ℕ) : dyadic ((2 : ℝ)⁻¹ ^ k) := by
  refine ⟨k, 1, ?_⟩
  rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  simp

theorem dyadic.add {x y : ℝ} (hx : dyadic x) (hy : dyadic y) : dyadic (x + y) := by
  obtain ⟨k, a, ha⟩ := hx
  obtain ⟨l, b, hb⟩ := hy
  refine ⟨k+l, a*2^l + b*2^k, ?_⟩
  push_cast
  rw [← ha, ← hb, pow_add]
  ring

theorem dyadic.neg {x : ℝ} (hx : dyadic x) : dyadic (-x) := by
  obtain ⟨k, a, ha⟩ := hx
  exact ⟨k, -a, by simp [ha]⟩

theorem dyadic.sub {x y : ℝ} (hx : dyadic x) (hy : dyadic y) : dyadic (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem dyadic.mul {x y : ℝ} (hx : dyadic x) (hy : dyadic y) : dyadic (x * y) := by
  obtain ⟨k, a, ha⟩ := hx
  obtain ⟨l, b, hb⟩ := hy
  refine ⟨k+l, a*b, ?_⟩
  rw [Int.cast_mul, ← ha, ← hb, pow_add]
  ring

theorem dyadic.quarter {x : ℝ} (hx : dyadic x) : dyadic (x / 4) := by
  rw [show x / 4 = x * (2 : ℝ)⁻¹ ^ 2 by ring]
  exact hx.mul (dyInv 2)

theorem dyadic.sum {ι : Type} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i, dyadic (f i)) :
    dyadic (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using dyZero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hf i).add ih

theorem dyadic.real {x : ℝ} (hx : dyadic x) : gauss x := ⟨hx, dyZero⟩

theorem gZero : gauss 0 := ⟨dyZero, dyZero⟩
theorem gOne : gauss 1 := ⟨dyOne, dyZero⟩
theorem gI : gauss Complex.I := ⟨dyZero, dyOne⟩

theorem gauss.neg {z : ℂ} (hz : gauss z) : gauss (-z) := ⟨hz.1.neg, hz.2.neg⟩
theorem gauss.sub {z w : ℂ} (hz : gauss z) (hw : gauss w) : gauss (z-w) :=
  ⟨hz.1.sub hw.1, hz.2.sub hw.2⟩
theorem gauss.add {z w : ℂ} (hz : gauss z) (hw : gauss w) : gauss (z+w) :=
  ⟨hz.1.add hw.1, hz.2.add hw.2⟩
theorem gauss.conjugate {z : ℂ} (hz : gauss z) : gauss (star z) := ⟨hz.1, hz.2.neg⟩
theorem gauss.mul {z w : ℂ} (hz : gauss z) (hw : gauss w) : gauss (z*w) := by
  rw [gauss, Complex.mul_re, Complex.mul_im]
  exact ⟨(hz.1.mul hw.1).sub (hz.2.mul hw.2), (hz.1.mul hw.2).add (hz.2.mul hw.1)⟩

theorem gauss.sq {z : ℂ} (hz : gauss z) : dyadic (‖z‖^2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  exact (hz.1.mul hz.1).add (hz.2.mul hz.2)

theorem gauss.sum {ι : Type} (s : Finset ι) {f : ι → ℂ} (hf : ∀ i, gauss (f i)) :
    gauss (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using gZero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hf i).add ih

/- Repetitions suffice since the size of the completion is unrestricted. -/
theorem squares {t : ℝ} (ht : dyadic t) (ht' : 0 ≤ t) :
    ∃ (m : ℕ) (r : ℝ), dyadic r ∧ (m : ℝ) * r^2 = t := by
  obtain ⟨k, a, ha⟩ := ht
  have hn : 0 ≤ a := by
    have : 0 ≤ (a : ℝ) := ha ▸ mul_nonneg ht' (by positivity)
    exact_mod_cast this
  refine ⟨a.toNat * 2^k, 2⁻¹ ^ k, dyInv k, ?_⟩
  have he : (a.toNat : ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg hn
  push_cast
  rw [he, ← ha, inv_pow]
  field_simp

/-! ## Finite Gram representations with Gaussian-dyadic rows -/
section Completion
variable {n m l : Type}

def Clean (A : Matrix m n ℂ) := ∀ i j, gauss (A i j)

theorem Clean.mul [Fintype m] {A : Matrix l m ℂ} {B : Matrix m n ℂ}
    (ha : Clean A) (hb : Clean B) : Clean (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact gauss.sum _ fun k => (ha i k).mul (hb k j)

theorem Clean.adj {A : Matrix m n ℂ} (ha : Clean A) : Clean Aᴴ :=
  fun i j => (ha j i).conjugate

theorem Clean.sub {A B : Matrix m n ℂ} (ha : Clean A) (hb : Clean B) :
    Clean (A - B) := fun i j => (ha i j).sub (hb i j)

theorem cleanOne [DecidableEq n] : Clean (1 : Matrix n n ℂ) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact gOne
  · exact gZero

def stack (A : Matrix m n ℂ) (B : Matrix l n ℂ) : Matrix (m ⊕ l) n ℂ :=
  Matrix.of (Sum.elim A B)

theorem Clean.stackRows {A : Matrix m n ℂ} {B : Matrix l n ℂ} (ha : Clean A)
    (hb : Clean B) : Clean (stack A B) := by
  rintro (i|i) j
  · exact ha i j
  · exact hb i j

theorem stack_eq [Fintype m] [Fintype l] (A : Matrix m n ℂ) (B : Matrix l n ℂ) :
    (stack A B)ᴴ * stack A B = Aᴴ * A + Bᴴ * B := by
  ext i j : 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  rfl

def Gram (P : Matrix n n ℂ) : Prop :=
  ∃ (m : Type) (_ : Fintype m) (A : Matrix m n ℂ), Clean A ∧ Aᴴ * A = P

theorem Gram.add {P Q : Matrix n n ℂ} (hp : Gram P) (hq : Gram Q) :
    Gram (P + Q) := by
  obtain ⟨m, fm, A, ha, rfl⟩ := hp
  obtain ⟨l, fl, B, hb, rfl⟩ := hq
  exact ⟨m ⊕ l, inferInstance, stack A B, ha.stackRows hb, stack_eq A B⟩

theorem Gram.sum {ι : Type} (s : Finset ι) {f : ι → Matrix n n ℂ}
    (hf : ∀ i, Gram (f i)) : Gram (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨Unit, inferInstance, 0, fun _ _ => gZero, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i).add ih

def outer (t : ℝ) (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => (t : ℂ) * conj (v i) * v j

theorem gramOuter {t : ℝ} (ht : dyadic t) (hn : 0 ≤ t)
    {v : n → ℂ} (hv : ∀ i, gauss (v i)) : Gram (outer t v) := by
  obtain ⟨k, r, hr, he⟩ := squares ht hn
  refine ⟨Fin k, inferInstance, Matrix.of (fun _ i => (r : ℂ) * v i),
    fun _ i => hr.real.mul (hv i), ?_⟩
  ext i j : 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
    map_mul, Complex.conj_ofReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, outer]
  rw [← he]
  push_cast
  ring

variable [DecidableEq n]

def basisRow (a i : n) : ℂ := if a = i then 1 else 0

theorem cleanBasis (a i : n) : gauss (basisRow a i) := cleanOne a i

theorem conjBasis (a i : n) : conj (basisRow a i) = basisRow a i := by
  simp [basisRow, apply_ite]

open Complex in
theorem four (k : ℝ) (z u v x y : ℂ) :
    (↑(k + z.re / 4) : ℂ) * (u + v) * (x + y) +
    (↑(k - z.re / 4) : ℂ) * (u - v) * (x - y) +
    (↑(k + z.im / 4) : ℂ) * (u - I * v) * (x + I * y) +
    (↑(k - z.im / 4) : ℂ) * (u + I * v) * (x - I * y) =
    4 * k * u * x + 4 * k * v * y + z / 2 * u * y + conj z / 2 * v * x := by
  apply Complex.ext <;>
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im,
      I_re, I_im, conj_re, conj_im, div_ofNat_re, div_ofNat_im, re_ofNat, im_ofNat] <;> ring

def tile (k : ℝ) (z : ℂ) (a b : n) : Matrix n n ℂ :=
  Matrix.of fun i j =>
    (4 * k : ℂ) * basisRow a i * basisRow a j +
    (4 * k : ℂ) * basisRow b i * basisRow b j +
    z / 2 * basisRow a i * basisRow b j +
    conj z / 2 * basisRow b i * basisRow a j

/- Four polarizations distribute the diagonal cost uniformly. The
identity also holds on the diagonal, where the two basis rows agree. -/
theorem gramTile {k : ℝ} (hk : dyadic k) {z : ℂ} (hz : gauss z)
    (hb : ‖z‖ ≤ k) (a b : n) : Gram (tile k z a b) := by
  have ⟨hr, hr'⟩ := abs_le.mp ((Complex.abs_re_le_norm z).trans hb)
  have ⟨hi, hi'⟩ := abs_le.mp ((Complex.abs_im_le_norm z).trans hb)
  have hk' := (norm_nonneg z).trans hb
  let u := basisRow a
  let v := basisRow b
  have hu : ∀ i, gauss (u i) := cleanBasis a
  have hv : ∀ i, gauss (v i) := cleanBasis b
  have h1 := gramOuter (hk.add hz.1.quarter) (by linarith)
    (v := fun i => u i + v i) fun i => (hu i).add (hv i)
  have h2 := gramOuter (hk.sub hz.1.quarter) (by linarith)
    (v := fun i => u i - v i) fun i => (hu i).sub (hv i)
  have h3 := gramOuter (hk.add hz.2.quarter) (by linarith)
    (v := fun i => u i + Complex.I * v i) fun i => (hu i).add (gI.mul (hv i))
  have h4 := gramOuter (hk.sub hz.2.quarter) (by linarith)
    (v := fun i => u i - Complex.I * v i) fun i => (hu i).sub (gI.mul (hv i))
  convert ((h1.add h2).add h3).add h4 using 1
  ext i j : 1
  simp only [Matrix.add_apply, outer, tile, Matrix.of_apply, u, v, map_add, map_sub,
    map_mul, conjBasis, Complex.conj_I, neg_mul, ← sub_eq_add_neg, sub_neg_eq_add]
  exact (four k z (u i) (v i) (u j) (v j)).symm

def scalar (n : Type) [DecidableEq n] (t : ℝ) : Matrix n n ℂ :=
  (t : ℂ) • (1 : Matrix n n ℂ)

theorem cleanScalar {t : ℝ} (ht : dyadic t) : Clean (scalar n t) :=
  fun i j => ht.real.mul (cleanOne i j)

variable [Fintype n]

theorem gramScalar {t : ℝ} (ht : dyadic t) (ht' : 0 ≤ t) : Gram (scalar n t) := by
  have he : scalar n t = ∑ a : n, outer t (basisRow a) := by
    ext i j : 1
    simp only [scalar, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.sum_apply,
      outer, Matrix.of_apply, basisRow, mul_ite, mul_one, mul_zero]
    simp [eq_comm]
  rw [he]
  exact Gram.sum _ fun a => gramOuter ht ht' (cleanBasis a)

theorem tileSum (k : ℝ) (Q : Matrix n n ℂ) (hq : Qᴴ = Q) :
    (∑ a : n, ∑ b : n, tile k (Q a b) a b) =
      scalar n (8 * Fintype.card n * k) + Q := by
  ext i j : 1
  have hs : conj (Q j i) = Q i j := congrArg (fun A : Matrix n n ℂ => A i j) hq
  simp only [Matrix.sum_apply, tile, Matrix.of_apply, Finset.sum_add_distrib,
    Matrix.add_apply, scalar, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    basisRow, mul_ite, mul_one, mul_zero]
  by_cases h : i = j
  · subst j
    simp [nsmul_eq_mul, hs]
    ring
  · simp [nsmul_eq_mul, h, Ne.symm h, hs]

theorem gramNear {t k : ℝ} (ht : dyadic t) (hk : dyadic k)
    (hcost : 8 * Fintype.card n * k ≤ t)
    {Q : Matrix n n ℂ} (hg : Clean Q) (hq : Qᴴ = Q) (hb : ∀ i j, ‖Q i j‖ ≤ k) :
    Gram (scalar n t + Q) := by
  have hc : dyadic (8 * Fintype.card n * k) := by
    have hn : dyadic (8 * (Fintype.card n : ℝ)) :=
      ⟨0, 8 * (Fintype.card n : ℤ), by simp⟩
    exact hn.mul hk
  have htiles : Gram (∑ a : n, ∑ b : n, tile k (Q a b) a b) :=
    Gram.sum _ fun a => Gram.sum _ fun b => gramTile hk (hg a b) (hb a b) a b
  rw [tileSum k Q hq] at htiles
  have h := (gramScalar (n := n) (ht.sub hc) (sub_nonneg.mpr hcost)).add htiles
  rw [← add_assoc, scalar, scalar, ← add_smul, ← Complex.ofReal_add, sub_add_cancel] at h
  exact h

/- Dilation by swapping the input with its isometric image and
fixing the orthogonal complement. -/
def swapImage [Fintype m] [DecidableEq m] (Y : Matrix m n ℂ) :
    Matrix (n ⊕ m) (n ⊕ m) ℂ :=
  Matrix.fromBlocks 0 Yᴴ Y (1 - Y * Yᴴ)

theorem swapUnit [Fintype m] [DecidableEq m] {Y : Matrix m n ℂ} (hy : Yᴴ * Y = 1) :
    (swapImage Y)ᴴ * swapImage Y = 1 ∧ swapImage Y * (swapImage Y)ᴴ = 1 := by
  have hs : (swapImage Y)ᴴ = swapImage Y := by
    simp [swapImage, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_mul]
  have hr : (1 - Y * Yᴴ) * Y = 0 := by rw [Matrix.sub_mul, Matrix.mul_assoc, hy]; simp
  have hl : Yᴴ * (1 - Y * Yᴴ) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, hy]; simp
  have hp : Y * Yᴴ + (1 - Y * Yᴴ) * (1 - Y * Yᴴ) = 1 := by
    rw [mul_sub, ← Matrix.mul_assoc, hr, Matrix.zero_mul, Matrix.mul_one, sub_zero,
      add_sub_cancel]
  rw [hs, swapImage, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, zero_add, zero_add, hr, hl, hy, hp, Matrix.fromBlocks_one]
  exact ⟨rfl, rfl⟩

omit [DecidableEq n] in
theorem cleanSwap [Fintype m] [DecidableEq m] {Y : Matrix m n ℂ} (hy : Clean Y) :
    Clean (swapImage Y) := by
  rintro (i|i) (j|j)
  · exact gZero
  · exact hy.adj i j
  · exact hy i j
  · exact cleanOne.sub (hy.mul hy.adj) i j

def Embeds (M : Matrix n n ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (U : Matrix ι ι ℂ) (src dst : n → ι),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Clean U ∧
    Function.Injective src ∧ Function.Injective dst ∧
    (∀ y x, U (dst y) (src x) = M y x)

theorem complete {s k : ℝ} (hs : dyadic s) (hk : dyadic k)
    (hcost : 8 * Fintype.card n * k ≤ 1 - s) (M : Matrix n n ℂ) (hm : Clean M)
    (hb : ∀ i j, ‖(scalar n s - Mᴴ * M) i j‖ ≤ k) : Embeds M := by
  have hq : (scalar n s - Mᴴ * M)ᴴ = scalar n s - Mᴴ * M := by
    simp [scalar, Matrix.conjTranspose_mul]
  have hp := gramNear (dyOne.sub hs) hk hcost ((cleanScalar hs).sub (hm.adj.mul hm)) hq hb
  have he : scalar n (1 - s) + (scalar n s - Mᴴ * M) = 1 - Mᴴ * M := by
    rw [← add_sub_assoc, scalar, scalar, ← add_smul, ← Complex.ofReal_add, sub_add_cancel]
    simp
  rw [he] at hp
  obtain ⟨m, fm, W, hw, hw'⟩ := hp
  have hy : (stack M W)ᴴ * stack M W = 1 := by rw [stack_eq, hw', add_sub_cancel]
  have hu := swapUnit hy
  exact ⟨n ⊕ (n ⊕ m), inferInstance, inferInstance, swapImage (stack M W), Sum.inl,
    Sum.inr ∘ Sum.inl, hu.1, hu.2, cleanSwap (hm.stackRows hw), Sum.inl_injective,
    Sum.inr_injective.comp Sum.inl_injective, fun _ _ => rfl⟩

end Completion

/-! ## Cancellation and uniformity for a nonconstant linear form -/

theorem sizeSpace (p d : ℕ) [Fact p.Prime] : Fintype.card (Space p d) = p^d := by
  simp [Space, ZMod.card]

theorem pairing_add (y x h : Space p d) : pairing y (x+h) = pairing y x + pairing y h := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

omit [Fact p.Prime] in
theorem pairing_symm (x y : Space p d) : pairing x y = pairing y x :=
  Fintype.sum_congr _ _ fun _ => mul_comm _ _

theorem pairing_smul (y h : Space p d) (r : ZMod p) :
    pairing y (r • h) = r * pairing y h := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun i => mul_left_comm _ _ _

theorem uniform {G K : Type} [AddGroup G] [Fintype G] [CommSemiring K]
    (L : G → ZMod p) (hL : ∀ t, ∃ h, ∀ x, L (x + h) = L x + t) (f : ZMod p → K) :
    (p : K) * (∑ x, f (L x)) = (Fintype.card G : K) * ∑ t, f t := by
  have he (t : ZMod p) : (∑ x, f (L x)) = ∑ x, f (L x + t) := by
    obtain ⟨h, hh⟩ := hL t
    symm
    exact Fintype.sum_equiv (Equiv.addRight h) _ _ fun x => congrArg f (hh x).symm
  calc
    _ = ∑ _t : ZMod p, ∑ x, f (L x) := by simp [ZMod.card, nsmul_eq_mul]
    _ = ∑ t : ZMod p, ∑ x, f (L x + t) := Fintype.sum_congr _ _ he
    _ = ∑ _x : G, ∑ t, f t := by
      rw [Finset.sum_comm]
      exact Fintype.sum_congr _ _ fun x => Equiv.sum_comp (Equiv.addLeft (L x)) f
    _ = _ := by simp [nsmul_eq_mul]

theorem uniformSpace {K : Type} [CommSemiring K] {y : Space p d} (hy : y ≠ 0)
    (f : ZMod p → K) :
    (p : K) * (∑ x, f (pairing y x)) = (p : K)^d * ∑ t, f t := by
  rw [← Nat.cast_pow, ← sizeSpace p d]
  apply uniform (pairing y) _ f
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  change y i ≠ 0 at hi
  intro t
  refine ⟨Pi.single i (t / y i), fun x => ?_⟩
  rw [pairing_add]
  simp [pairing, Pi.single_apply, mul_ite, mul_div_cancel₀ _ hi]

theorem noSignal {H : Submodule (ZMod p) (Space p d)} {y : Space p d}
    (hy : ¬ ∀ h : H, pairing y h.val = 0) {φ : ZMod p → ℂ} (hz : ∑ t, φ t = 0)
    (x : Space p d) : (∑ h : H, φ (pairing y (x + h.val))) = 0 := by
  obtain ⟨h, hh⟩ := not_forall.mp hy
  have he : ∀ t : ZMod p, ∃ v : H, ∀ w : H,
      pairing y (x + (w + v).val) = pairing y (x + w.val) + t := by
    intro t
    refine ⟨(t / pairing y h.val) • h, fun w => ?_⟩
    rw [Submodule.coe_add, ← add_assoc, pairing_add, Submodule.coe_smul, pairing_smul,
      div_mul_cancel₀ _ hh]
  have hu := uniform (fun w : H => pairing y (x + w.val)) he φ
  rw [hz, mul_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_left (by exact_mod_cast NeZero.ne p)

theorem phaseEq (t : ZMod p) : phase t = ZMod.stdAddChar t :=
  (ZMod.toCircle_apply t).symm

theorem phaseNorm (t : ZMod p) : ‖phase t‖ = 1 := by
  rw [phaseEq, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem phaseSum (p : ℕ) [Fact p.Prime] : ∑ t : ZMod p, phase t = 0 := by
  simpa [phaseEq, ZMod.card] using
    AddChar.sum_mulShift (1 : ZMod p) (ZMod.isPrimitive_stdAddChar p)

theorem phaseDiff (a b : ZMod p) : star (phase a) * phase b = phase (b - a) := by
  rw [phaseEq, phaseEq, phaseEq, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm,
    ZMod.stdAddChar_apply a, ZMod.stdAddChar_apply (-a), AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

theorem orthogonal (x z : Space p d) :
    (∑ y, star (phase (pairing y x)) * phase (pairing y z)) =
      (p : ℂ)^d * (1 : Matrix (Space p d) (Space p d) ℂ) x z := by
  have he (y : Space p d) : pairing y z - pairing y x = pairing (z-x) y := by
    rw [pairing_symm (z-x) y]
    simp [pairing, mul_sub, Finset.sum_sub_distrib]
  simp only [phaseDiff, he, Matrix.one_apply]
  split
  next h =>
    subst z
    simp [pairing, phase]
  next h =>
    have hu := uniformSpace (sub_ne_zero.mpr (Ne.symm h)) phase
    rw [phaseSum, mul_zero] at hu
    rw [mul_zero]
    exact (mul_eq_zero.mp hu).resolve_left (by exact_mod_cast NeZero.ne p)

/- The numerator sums a full coset amplitude once per member.
The second factor of the denominator removes this multiplicity. -/
theorem sampling {α : ℝ} (ha : 0 < α) {φ : ZMod p → ℂ}
    (hz : ∑ t, φ t = 0) (he : 0 < ∑ t, ‖φ t‖^2)
    (H : Submodule (ZMod p) (Space p d)) (y : Space p d) (hy : y ≠ 0) :
    ((∀ h : H, pairing y h.val = 0) →
      mass α φ H y = α^2 * Fintype.card H / p * (∑ t, ‖φ t‖^2) ∧ 0 < mass α φ H y) ∧
    (¬ (∀ h : H, pairing y h.val = 0) → mass α φ H y = 0) := by
  constructor
  · intro hyH
    have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    have hh : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
    have hu := uniformSpace hy (fun t => ‖φ t‖^2)
    have hv (x : Space p d) :
        ‖∑ h : H, block α φ y (x + h.val)‖^2 =
          ((Fintype.card H : ℝ) * α)^2 * ‖φ (pairing y x)‖^2 := by
      simp only [block, pairing_add, hyH, add_zero, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha, mul_assoc, mul_pow]
    have hm : mass α φ H y = α^2 * Fintype.card H / p * (∑ t, ‖φ t‖^2) := by
      unfold mass
      simp_rw [hv]
      rw [← Finset.mul_sum]
      field_simp
      nlinarith [hu]
    exact ⟨hm, hm.symm ▸ (by positivity : 0 < α^2 * Fintype.card H / p * (∑ t, ‖φ t‖^2))⟩
  · intro hn
    have hv (x : Space p d) : (∑ h : H, block α φ y (x + h.val)) = 0 := by
      simp only [block, ← Finset.mul_sum, noSignal hn hz x, mul_zero]
    simp [mass, hv]

/-! ## Approximation with exact cancellation

Fix the dimension throughout. We only need a finite denominator, so
entrywise convergence suffices both for the bounds on every entry
and for the Gram condition. -/

def roundDown (x : ℝ) (k : ℕ) : ℝ := (⌊x * 2^k⌋ : ℝ) / 2^k

theorem rounded (x : ℝ) (k : ℕ) : dyadic (roundDown x k) :=
  ⟨k, ⌊x * 2^k⌋, div_mul_cancel₀ _ (by positivity)⟩

theorem roundLimit (x : ℝ) : Tendsto (roundDown x) atTop (𝓝 x) := by
  have h : Tendsto (fun k => x - roundDown x k) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k => (2 : ℝ)⁻¹ ^ k) ?_ ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    · intro k
      exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < (2 : ℝ)^k)).mpr
        (Int.floor_le (x * 2^k)))
    · intro k
      rw [roundDown, inv_pow, ← one_div, sub_le_comm, le_div_iff₀ (by positivity),
        sub_mul, one_div_mul_cancel (by positivity)]
      exact (Int.sub_one_lt_floor _).le
  simpa using (tendsto_const_nhds (x := x)).sub h

def approxC (z : ℂ) (k : ℕ) : ℂ := roundDown z.re k + (roundDown z.im k : ℂ) * Complex.I

theorem cleanApprox (z : ℂ) (k : ℕ) : gauss (approxC z k) :=
  (rounded z.re k).real.add ((rounded z.im k).real.mul gI)

theorem approxLimit (z : ℂ) : Tendsto (approxC z) atTop (𝓝 z) := by
  have h (x : ℝ) := (Complex.continuous_ofReal.tendsto x).comp (roundLimit x)
  have he := (h z.re).add ((h z.im).mul (tendsto_const_nhds (x := Complex.I)))
  rw [Complex.re_add_im] at he
  exact he

/- The correction affects one residue only. Dividing the error by
p instead would in general take us out of the dyadic ring. -/
def corrected (p : ℕ) [Fact p.Prime] (k : ℕ) (t : ZMod p) : ℂ :=
  approxC (phase t) k - if t = 0 then ∑ u : ZMod p, approxC (phase u) k else 0

theorem correctedZero (p : ℕ) [Fact p.Prime] (k : ℕ) : ∑ t, corrected p k t = 0 := by
  simp [corrected, Finset.sum_sub_distrib]

theorem correctedClean (k : ℕ) (t : ZMod p) : gauss (corrected p k t) := by
  apply (cleanApprox _ k).sub
  split
  · exact gauss.sum _ fun u => cleanApprox (phase u) k
  · exact gZero

theorem correctedLimit (t : ZMod p) :
    Tendsto (fun k => corrected p k t) atTop (𝓝 (phase t)) := by
  have he : Tendsto (fun k => ∑ u : ZMod p, approxC (phase u) k) atTop (𝓝 0) := by
    rw [← phaseSum p]
    exact tendsto_finsetSum _ fun u _ => approxLimit (phase u)
  have hz : Tendsto (fun k => if t = 0 then ∑ u : ZMod p, approxC (phase u) k else 0)
      atTop (𝓝 0) := by
    by_cases ht : t = 0
    · simpa only [ht, ↓reduceIte] using he
    · simp only [ht, ↓reduceIte]; exact tendsto_const_nhds
  simpa only [corrected, sub_zero] using (approxLimit (phase t)).sub hz

theorem energyLimit (p : ℕ) [Fact p.Prime] :
    Tendsto (fun k => ∑ t, ‖corrected p k t‖^2) atTop (𝓝 (p : ℝ)) := by
  have he : (∑ t : ZMod p, ‖phase t‖^2) = (p : ℝ) := by simp [phaseNorm, ZMod.card]
  rw [← he]
  exact tendsto_finsetSum _ fun t _ => (correctedLimit t).norm.pow 2

def table (d : ℕ) (a : ℝ) (φ : ZMod p → ℂ) : Matrix (Space p d) (Space p d) ℂ :=
  Matrix.of (block a φ)

theorem ideal (a : ℝ) (x z : Space p d) :
    (∑ y, star (block a phase y x) * block a phase y z) =
      scalar (Space p d) (a^2 * p^d) x z := by
  calc
    _ = (a : ℂ)^2 * ∑ y, star (phase (pairing y x)) * phase (pairing y z) := by
      rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro y
      simp only [block, Complex.star_def, map_mul, Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [orthogonal, scalar, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring

def approxTable (p d : ℕ) [Fact p.Prime] (a : ℝ) (k : ℕ) :=
  table d (roundDown a k) (corrected p k)

theorem entryLimit (a : ℝ) (y x : Space p d) :
    Tendsto (fun k => approxTable p d a k y x) atTop (𝓝 (block a phase y x)) :=
  ((Complex.continuous_ofReal.tendsto a).comp (roundLimit a)).mul
    (correctedLimit (pairing y x))

theorem entryNormLimit {a : ℝ} (ha : 0 < a) (y x : Space p d) :
    Tendsto (fun k => ‖approxTable p d a k y x‖) atTop (𝓝 a) := by
  simpa only [block, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    phaseNorm, mul_one] using (entryLimit a y x).norm

theorem gramLimit (a : ℝ) (x z : Space p d) :
    Tendsto (fun k => ((approxTable p d a k)ᴴ * approxTable p d a k) x z)
      atTop (𝓝 (scalar (Space p d) (a^2 * p^d) x z)) := by
  rw [← ideal]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact tendsto_finsetSum _ fun y _ => (entryLimit a y x).star.mul (entryLimit a y z)

theorem eventuallyEmbed (p d : ℕ) [Fact p.Prime] {a s : ℝ}
    (he : a^2 * p^d = s) (hs : dyadic s) (hlt : s < 1) :
    ∀ᶠ k in atTop, Embeds (approxTable p d a k) := by
  have hcost : Tendsto (fun j : ℕ =>
      8 * (Fintype.card (Space p d) : ℝ) * (2 : ℝ)⁻¹ ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := 8 * (Fintype.card (Space p d) : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  obtain ⟨j, hj⟩ := (hcost.eventually_lt_const (sub_pos.mpr hlt)).exists
  have hb : ∀ᶠ k in atTop, ∀ x z : Space p d,
      ‖(scalar (Space p d) s - (approxTable p d a k)ᴴ * approxTable p d a k) x z‖ <
        (2 : ℝ)⁻¹ ^ j := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun z => ?_
    have hl := gramLimit a x z
    rw [he] at hl
    have hn := ((tendsto_const_nhds (x := scalar (Space p d) s x z)).sub hl).norm
    rw [sub_self, norm_zero] at hn
    exact hn.eventually_lt_const (by positivity)
  filter_upwards [hb] with k hk
  exact complete hs (dyInv j) hj.le _ (fun y x =>
    (rounded a k).real.mul (correctedClean k (pairing y x))) fun i l => (hk i l).le

end DyadicFourier
end

@[expose] public section
noncomputable section
namespace DyadicFourier
open scoped Matrix Classical
open Filter Topology

/-- A single exact unitary over Gaussian dyadics works simultaneously
for all hidden subspaces. Every nonzero annihilator frequency has
the same explicit positive mass and all other nonzero frequencies
have mass zero. -/
theorem joint_block (p d b : ℕ) [Fact p.Prime] (hd : 1 ≤ d) (hb : 3 ≤ b) :
    let δ := (2 : ℝ)⁻¹ ^ b
    let N := (p : ℝ)^d
    ∃ (α : ℝ) (φ : ZMod p → ℂ),
      0 < α ∧ dyadic α ∧ |α * Real.sqrt N - (1-δ)| ≤ δ^2 ∧
      (∀ t, gauss (φ t) ∧ ‖φ t - phase t‖ ≤ δ^2) ∧ (∑ t, φ t) = 0 ∧
      dyadic (∑ t, ‖φ t‖^2) ∧ (p : ℝ) * (1-2*δ^2) ≤ ∑ t, ‖φ t‖^2 ∧
      (∀ y x : Space p d, (1-2*δ) / Real.sqrt N ≤ ‖block α φ y x‖ ∧
        ‖block α φ y x‖ ≤ 1 / Real.sqrt N) ∧
      (∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (U : Matrix ι ι ℂ) (src dst : Space p d → ι),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i j, gauss (U i j)) ∧
        Function.Injective src ∧ Function.Injective dst ∧
        (∀ y x, U (dst y) (src x) = block α φ y x)) ∧
      ∀ (H : Submodule (ZMod p) (Space p d)) (y : Space p d), y ≠ 0 →
        ((∀ h : H, pairing y h.val = 0) →
          mass α φ H y = α^2 * Fintype.card H / p * (∑ t, ‖φ t‖^2) ∧
          0 < mass α φ H y) ∧
        (¬ (∀ h : H, pairing y h.val = 0) → mass α φ H y = 0) := by
  intro δ N
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp' : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hN : 0 < N := zero_lt_one.trans (one_lt_pow₀ hp (Nat.ne_of_gt hd))
  have hs := Real.sqrt_pos_of_pos hN
  have hδ : 0 < δ := by unfold δ; positivity
  have hb' : δ ≤ 1/8 := by
    calc
      δ ≤ (2 : ℝ)⁻¹ ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
      _ = _ := by norm_num
  have hsq := pow_pos hδ 2
  let a := (1-δ) / Real.sqrt N
  have ha : 0 < a := div_pos (by linarith) hs
  have hunit : ∀ᶠ k in atTop, Embeds (approxTable p d a k) := by
    apply eventuallyEmbed p d (a := a) (s := (1-δ)^2)
    · change a^2 * N = _
      unfold a
      rw [div_pow, Real.sq_sqrt hN.le, div_mul_cancel₀ _ hN.ne']
    · rw [sq]
      exact (dyOne.sub (dyInv b)).mul (dyOne.sub (dyInv b))
    · nlinarith
  have hadj : ∀ᶠ k in atTop, |roundDown a k * Real.sqrt N - (1-δ)| < δ^2 := by
    have h := (((roundLimit a).mul_const (Real.sqrt N)).sub_const (1-δ)).abs
    rw [show a * Real.sqrt N = 1-δ from div_mul_cancel₀ _ hs.ne', sub_self, abs_zero] at h
    exact h.eventually_lt_const hsq
  have hphase : ∀ᶠ k in atTop, ∀ t, ‖corrected p k t - phase t‖ < δ^2 := by
    refine eventually_all.mpr fun t => ?_
    have h := ((correctedLimit t).sub_const (phase t)).norm
    rw [sub_self, norm_zero] at h
    exact h.eventually_lt_const hsq
  have hbound : ∀ᶠ k in atTop, ∀ y x : Space p d,
      (1-2*δ) / Real.sqrt N < ‖approxTable p d a k y x‖ ∧
        ‖approxTable p d a k y x‖ < 1 / Real.sqrt N := by
    refine eventually_all.mpr fun y => eventually_all.mpr fun x => ?_
    have h := entryNormLimit ha y x
    exact (h.eventually_const_lt (div_lt_div_of_pos_right (by linarith) hs)).and
      (h.eventually_lt_const (div_lt_div_of_pos_right (by linarith) hs))
  have henergy : (p : ℝ) * (1-2*δ^2) < p := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left
      (show 1-2*δ^2 < 1 by linarith) hp'
  obtain ⟨k, hk, hU, had, hφ, hB, hE⟩ := ((roundLimit a).eventually_const_lt ha |>.and
    (hunit.and (hadj.and (hphase.and (hbound.and
      ((energyLimit p).eventually_const_lt henergy)))))).exists
  have hpos : 0 < (p : ℝ) * (1-2*δ^2) := mul_pos hp' (by nlinarith)
  exact ⟨roundDown a k, corrected p k, hk, rounded a k, had.le,
    fun t => ⟨correctedClean k t, (hφ t).le⟩, correctedZero p k,
    dyadic.sum _ (fun t => (correctedClean k t).sq), hE.le,
    fun y x => ⟨(hB y x).1.le, (hB y x).2.le⟩, hU,
    sampling hk (correctedZero p k) (hpos.trans hE)⟩

end DyadicFourier
