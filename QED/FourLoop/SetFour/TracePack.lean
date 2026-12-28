/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Int.NatAbs
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Polynomials with integer coefficients, packed into large integers

A check in the kernel evaluates a polynomial with integer coefficients at powers of two, modulo
`2 ^ N - 1`. This file proves when such a check shows that the polynomial is zero.

* `Dom p P`: the coefficients of `P` bound those of `p`. This is stable under sums, products and
  signs, so the same computation without signs gives a bound `P` for its result.
* `Dom.coeff_le`, `Dom.degree_le`, `Dom.degree_le_total`: the value of `P` at `1` bounds all
  coefficients of `p`, and values at a large number `z` bound the degrees.
* `eq_zero_of_digits`: digits smaller than the field are determined by the number modulo
  `2 ^ N - 1`.
* `eq_zero_of_packed`: the same for polynomials, with some variables packed and some as keys.
-/

@[expose] public section

namespace QED.FourLoop.TracePack

open MvPolynomial Finset

variable {σ : Type*}

/-! ### Bounds for coefficients -/

/-- Every coefficient of `P` is at least the absolute value of the coefficient of `p`. -/
def Dom (p : MvPolynomial σ ℤ) (P : MvPolynomial σ ℕ) : Prop :=
  ∀ m, (p.coeff m).natAbs ≤ P.coeff m

namespace Dom

variable {p q : MvPolynomial σ ℤ} {P Q : MvPolynomial σ ℕ}

theorem zero : Dom (0 : MvPolynomial σ ℤ) 0 := fun m => by simp

theorem const (c : ℤ) : Dom (C c : MvPolynomial σ ℤ) (C c.natAbs) := fun m => by
  classical
  simp only [coeff_C]
  split <;> simp

theorem var (i : σ) : Dom (X i : MvPolynomial σ ℤ) (X i) := fun m => by
  classical
  simp only [coeff_X]
  split <;> simp

theorem add (h : Dom p P) (k : Dom q Q) : Dom (p + q) (P + Q) := fun m => by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h m) (k m))

theorem neg (h : Dom p P) : Dom (-p) P := fun m => by
  rw [coeff_neg, Int.natAbs_neg]
  exact h m

theorem sub (h : Dom p P) (k : Dom q Q) : Dom (p - q) (P + Q) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Dom p P) (k : Dom q Q) : Dom (p * q) (P * Q) := fun m => by
  classical
  rw [coeff_mul, coeff_mul]
  refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (h _) (k _)

theorem mono (h : Dom p P) (k : ∀ m, P.coeff m ≤ Q.coeff m) : Dom p Q :=
  fun m => (h m).trans (k m)

end Dom

/-- One term of a polynomial with natural coefficients is at most the value. -/
theorem term_le_eval (P : MvPolynomial σ ℕ) (z : σ → ℕ) (m : σ →₀ ℕ) :
    P.coeff m * (m.prod fun i e => z i ^ e) ≤ eval z P := by
  classical
  rw [eval_eq]
  by_cases hm : m ∈ P.support
  · exact single_le_sum (f := fun d => P.coeff d * ∏ i ∈ d.support, z i ^ d i)
      (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.1 hm, zero_mul]
    exact Nat.zero_le _

/-- **The value at the point `1` bounds every coefficient.** -/
theorem Dom.coeff_le {p : MvPolynomial σ ℤ} {P : MvPolynomial σ ℕ} (h : Dom p P) {b : ℕ}
    (hb : eval (fun _ => 1) P ≤ b) (m : σ →₀ ℕ) : (p.coeff m).natAbs ≤ b := by
  refine (h m).trans (le_trans ?_ hb)
  simpa using term_le_eval P (fun _ => 1) m

/-- **The value at `z` in one variable, `1` in the others, bounds the degree in this variable.** -/
theorem Dom.degree_le [DecidableEq σ] {p : MvPolynomial σ ℤ} {P : MvPolynomial σ ℕ} (h : Dom p P)
    {i : σ} {z d : ℕ} (hz : 1 < z) (hb : eval (fun j => if j = i then z else 1) P < z ^ (d + 1))
    {m : σ →₀ ℕ} (hm : p.coeff m ≠ 0) : m i ≤ d := by
  have h1 : 1 ≤ P.coeff m := (Int.natAbs_pos.2 hm).trans_le (h m)
  have h2 := term_le_eval P (fun j => if j = i then z else 1) m
  have h3 : (m.prod fun j e => (if j = i then z else 1) ^ e) = z ^ m i := by
    rw [Finsupp.prod]
    by_cases hi : i ∈ m.support
    · rw [prod_eq_single_of_mem i hi fun j _ hj => by simp [hj], ite_eq_left rfl]
    · rw [Finsupp.notMem_support_iff.1 hi, pow_zero]
      exact prod_eq_one fun j hj => by
        rw [ite_eq_right fun e : j = i => hi (e ▸ hj), one_pow]
  rw [h3] at h2
  exact Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right hz).1
    (((Nat.le_mul_of_pos_left _ h1).trans h2).trans_lt hb))

/-- **The value at `z` in all variables bounds the total degree**, so also every single degree. -/
theorem Dom.degree_le_total {p : MvPolynomial σ ℤ} {P : MvPolynomial σ ℕ} (h : Dom p P)
    {z d : ℕ} (hz : 1 < z) (hb : eval (fun _ => z) P < z ^ (d + 1))
    {m : σ →₀ ℕ} (hm : p.coeff m ≠ 0) (i : σ) : m i ≤ d := by
  classical
  have h1 : 1 ≤ P.coeff m := (Int.natAbs_pos.2 hm).trans_le (h m)
  have h2 := term_le_eval P (fun _ => z) m
  rw [Finsupp.prod, prod_pow_eq_pow_sum] at h2
  have h3 : ∑ j ∈ m.support, m j ≤ d := Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right hz).1
    (((Nat.le_mul_of_pos_left _ h1).trans h2).trans_lt hb))
  by_cases hi : i ∈ m.support
  · exact (single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi).trans h3
  · rw [Finsupp.notMem_support_iff.1 hi]
    exact Nat.zero_le _

/-! ### Digits -/

/-- A number with `n` digits below `2 ^ B` in absolute value is below `2 ^ (B * n)`. -/
theorem abs_digits_lt (B : ℕ) (c : ℕ → ℤ) (hc : ∀ i, |c i| < 2 ^ B) (n : ℕ) :
    |∑ i ∈ range n, c i * 2 ^ (B * i)| < 2 ^ (B * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 : |c n * 2 ^ (B * n)| ≤ (2 ^ B - 1) * 2 ^ (B * n) := by
      rw [abs_mul, abs_of_pos (a := (2 : ℤ) ^ (B * n)) (by positivity)]
      exact mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt (hc n)) (by positivity)
    have h2 : (2 : ℤ) ^ (B * (n + 1)) = 2 ^ B * 2 ^ (B * n) := by rw [← pow_add]; ring_nf
    have h3 := abs_add_le (∑ i ∈ range n, c i * 2 ^ (B * i)) (c n * 2 ^ (B * n))
    rw [h2]
    linarith

/-- Digits below `2 ^ B` in absolute value are zero if the number is zero. -/
theorem digits_eq_zero (B : ℕ) (c : ℕ → ℤ) (hc : ∀ i, |c i| < 2 ^ B) (n : ℕ)
    (h : ∑ i ∈ range n, c i * 2 ^ (B * i) = 0) : ∀ i < n, c i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ] at h
    have h1 := abs_digits_lt B c hc n
    have h2 : c n = 0 := by
      by_contra h0
      have h3 : (1 : ℤ) ≤ |c n| := Int.one_le_abs h0
      have h4 : |∑ i ∈ range n, c i * 2 ^ (B * i)| = |c n| * 2 ^ (B * n) := by
        rw [eq_neg_of_add_eq_zero_left h, abs_neg, abs_mul,
          abs_of_pos (a := (2 : ℤ) ^ (B * n)) (by positivity)]
      rw [h4] at h1
      have h5 : (0 : ℤ) < 2 ^ (B * n) := by positivity
      nlinarith
    rw [h2, zero_mul, add_zero] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
    exacts [ih h i h3, h2]

/-- `3 ^ e` is a unit modulo `2 ^ N - 1` for odd `N`. -/
theorem isCoprime_three {N : ℕ} (hN : Odd N) (e : ℕ) : IsCoprime ((2 : ℤ) ^ N - 1) (3 ^ e) := by
  refine IsCoprime.pow_right ?_
  obtain ⟨k, rfl⟩ := hN
  obtain ⟨t, ht⟩ : (3 : ℤ) ∣ 4 ^ k - 1 := by simpa using sub_dvd_pow_sub_pow (4 : ℤ) 1 k
  refine ⟨1, -(2 * t), ?_⟩
  have h : (2 : ℤ) ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [h]
  linear_combination 2 * ht

/-- **Digits below the field are determined modulo `2 ^ N - 1`.** The digits stand at different
places `f x < n`, and the number is multiplied by the unit `3 ^ e`. -/
theorem eq_zero_of_digits {ι : Type*} (S : Finset ι) (c : ι → ℤ) (f : ι → ℕ) {B n N e : ℕ}
    (hf : Set.InjOn f S) (hn : ∀ x ∈ S, f x < n) (hc : ∀ x ∈ S, |c x| < 2 ^ B)
    (hN : B * n < N) (ho : Odd N)
    (h : (2 : ℤ) ^ N - 1 ∣ 3 ^ e * ∑ x ∈ S, c x * 2 ^ (B * f x)) : ∀ x ∈ S, c x = 0 := by
  classical
  let g : ℕ → ℤ := fun i => ∑ x ∈ S with f x = i, c x
  have hg : ∀ x ∈ S, g (f x) = c x := fun x hx => by
    refine sum_eq_single_of_mem x (mem_filter.2 ⟨hx, rfl⟩) fun y hy hne => ?_
    exact absurd (hf (mem_filter.1 hy).1 hx (mem_filter.1 hy).2) hne
  have hb : ∀ i, |g i| < 2 ^ B := fun i => by
    by_cases hi : ∃ x ∈ S, f x = i
    · obtain ⟨x, hx, rfl⟩ := hi
      rw [hg x hx]
      exact hc x hx
    · have : g i = 0 := sum_eq_zero fun x hx =>
        absurd ⟨x, (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩ hi
      rw [this, abs_zero]
      positivity
  have hs : ∑ x ∈ S, c x * 2 ^ (B * f x) = ∑ i ∈ range n, g i * 2 ^ (B * i) := by
    rw [← sum_fiberwise_of_maps_to (t := range n) (g := f) fun x hx => mem_range.2 (hn x hx)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
  have h1 := (isCoprime_three ho e).dvd_of_dvd_mul_left h
  rw [hs] at h1
  have h2 := abs_digits_lt B g hb n
  have h3 : (2 : ℤ) ^ (B * n) ≤ 2 ^ N - 1 :=
    Int.le_sub_one_of_lt (pow_lt_pow_right₀ (by norm_num) hN)
  have h4 := Int.eq_zero_of_abs_lt_dvd h1 (h2.trans_le h3)
  exact fun x hx => (hg x hx).symm.trans (digits_eq_zero B g hb n h4 _ (hn x hx))

/-! ### Several variables -/

/-- The place of the exponents `m` in a box with the side lengths `n`. -/
def place {r : ℕ} (n : Fin r → ℕ) (m : Fin r → ℕ) : ℕ :=
  ∑ i, m i * ∏ j : Fin i.val, n (Fin.castLE i.is_lt.le j)

theorem place_lt {r : ℕ} {n m : Fin r → ℕ} (h : ∀ i, m i < n i) : place n m < ∏ i, n i := by
  have := (finPiFinEquiv fun i => (⟨m i, h i⟩ : Fin (n i))).is_lt
  rwa [finPiFinEquiv_apply] at this

theorem place_inj {r : ℕ} {n m m' : Fin r → ℕ} (h : ∀ i, m i < n i) (h' : ∀ i, m' i < n i)
    (e : place n m = place n m') : m = m' := by
  have h1 : finPiFinEquiv (fun i => (⟨m i, h i⟩ : Fin (n i))) =
      finPiFinEquiv fun i => (⟨m' i, h' i⟩ : Fin (n i)) := by
    apply Fin.ext
    rw [finPiFinEquiv_apply, finPiFinEquiv_apply]
    exact e
  funext i
  exact congrArg Fin.val (congrFun (finPiFinEquiv.injective h1) i)

/-- **A packed check shows that a polynomial is zero.** The first variables are the keys, the
second ones are packed in fields of `B` bits. For every key `k` the packed number is zero modulo
`2 ^ N - 1`. The degrees are inside the boxes and the coefficients inside the fields. -/
theorem eq_zero_of_packed {a b : ℕ} (n₁ : Fin a → ℕ) (n₂ : Fin b → ℕ) {B N e : ℕ}
    (p : MvPolynomial (Fin a ⊕ Fin b) ℤ)
    (h₁ : ∀ m, p.coeff m ≠ 0 → ∀ i, m (.inl i) < n₁ i)
    (h₂ : ∀ m, p.coeff m ≠ 0 → ∀ i, m (.inr i) < n₂ i)
    (hc : ∀ m, |p.coeff m| < 2 ^ B) (hN : B * ∏ i, n₂ i < N) (ho : Odd N)
    (h : ∀ k, (2 : ℤ) ^ N - 1 ∣ 3 ^ e *
      ∑ m ∈ p.support with place n₁ (fun i => m (.inl i)) = k,
        p.coeff m * 2 ^ (B * place n₂ fun i => m (.inr i))) : p = 0 := by
  classical
  ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hm
  refine hm (eq_zero_of_digits _ (fun m => p.coeff m) (fun m => place n₂ fun i => m (.inr i))
    ?_ ?_ (fun x _ => hc x) hN ho (h (place n₁ fun i => m (.inl i))) m
      (mem_filter.2 ⟨mem_support_iff.2 hm, rfl⟩))
  · intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨hy1, hy2⟩ := mem_filter.1 (mem_coe.1 hy)
    rw [mem_support_iff] at hx1 hy1
    have e1 := place_inj (h₁ x hx1) (h₁ y hy1) (hx2.trans hy2.symm)
    have e2 := place_inj (h₂ x hx1) (h₂ y hy1) hxy
    ext i
    rcases i with i | i
    exacts [congrFun e1 i, congrFun e2 i]
  · intro x hx
    exact place_lt (h₂ x (mem_support_iff.1 (mem_filter.1 hx).1))

end QED.FourLoop.TracePack

end
