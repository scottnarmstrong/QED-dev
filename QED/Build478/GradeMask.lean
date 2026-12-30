/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.GradeCode
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Recovering a sum of absolute coefficients from two masked words

Reducing modulo the radix minus one adds the digits. An independent size check
makes that sum unique, including for zero words and empty ranges.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded

open Polynomial Finset QED.FourLoop.Passage.Leg
open QED.FourLoop.GroupV.LegsB QED.Quadrature.Residual
open QED.Quadrature.ComplexPanel (bindN_eq)

noncomputable section

/-- The divided polynomial has the given digit and length bounds and its own sum bound. -/
def Graded (n e bound : ℕ) (g : ℤ[X]) : Prop :=
  Divide.Small n e g ∧ (∑ k ∈ range n, (g.coeff k).natAbs) ≤ bound

private theorem reduce (w n : ℕ) (a : ℕ → ℕ) :
    (∑ i ∈ range n, a i * (2 ^ w) ^ i) ≡ ∑ i ∈ range n, a i [MOD 2 ^ w - 1] := by
  have h : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] :=
    Nat.modEq_sub (Nat.one_le_two_pow)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact ih.add (by simpa only [one_pow, mul_one] using (h.pow n).mul_left (a n))

private theorem unmask {w n e x : ℕ} (hw : 0 < w) (he : e ≤ w)
    (hx : x &&& ((2 ^ e - 1) * ones w n) = x) :
    ∃ a : ℕ → ℕ, (∀ i, a i < 2 ^ e) ∧ x = ∑ i ∈ range n, a i * (2 ^ w) ^ i := by
  rw [ones_eq hw] at hx
  have hy := digits_of_land (Y := x) (q := 0) (n := n) he (by simpa only
    [mul_zero, pow_zero, mul_one] using hx)
  simpa only [zero_add] using hy

private theorem readTotal {w n e pos neg : ℕ} {a b : ℕ → ℕ}
    (hs : n * (2 ^ e + 2 ^ e) < 2 ^ w - 1)
    (ha : ∀ i, a i < 2 ^ e) (hb : ∀ i, b i < 2 ^ e)
    (hp : pos = ∑ i ∈ range n, a i * (2 ^ w) ^ i)
    (hn : neg = ∑ i ∈ range n, b i * (2 ^ w) ^ i) :
    (pos + neg) % (2 ^ w - 1) = ∑ i ∈ range n, (a i + b i) := by
  rw [hp, hn, sum_add_distrib]
  have h := (reduce w n a).add (reduce w n b)
  unfold Nat.ModEq at h
  rw [h, ← sum_add_distrib]
  apply Nat.mod_eq_of_lt
  refine lt_of_le_of_lt ?_ hs
  simpa using sum_le_card_nsmul (range n) (fun i => a i + b i) (2 ^ e + 2 ^ e)
    (fun i _ => Nat.add_le_add (ha i).le (hb i).le)

/-- Accepted words give a signed polynomial with the checked sum and the packed value. -/
theorem signed_sound {w n e k bound pos neg : ℕ} (he : e + 1 ≤ w)
    (hs : n * (2 ^ e + 2 ^ e) < 2 ^ w - 1)
    (h : signedTest w n e k bound pos neg = true) :
    ∃ g : ℤ[X], g.eval (2 ^ w) = k ∧ Graded n e bound g := by
  simp only [signedTest, bindN_eq, Bool.and_eq_true] at h
  obtain ⟨hk, hp, hn, hd⟩ := h
  have hk' : k + neg = pos := Nat.eq_of_beq_eq_true hk
  have hw : 0 < w := by omega
  obtain ⟨a, ha, hav⟩ := unmask (n := n) hw (Nat.le_of_succ_le he)
    (Nat.eq_of_beq_eq_true hp)
  obtain ⟨b, hb, hbv⟩ := unmask (n := n) hw (Nat.le_of_succ_le he)
    (Nat.eq_of_beq_eq_true hn)
  have ht : (∑ i ∈ range n, (a i + b i)) ≤ bound := by
    rw [← readTotal hs ha hb hav hbv]
    exact Nat.le_of_ble_eq_true hd
  let g := ∑ i ∈ range n, C ((a i : ℤ) - b i) * X ^ i
  have hc (i : ℕ) : g.coeff i = if i < n then (a i : ℤ) - b i else 0 := by
    simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    simp [mul_ite]
  refine ⟨g, ?_, ⟨?_, ?_⟩, ?_⟩
  · have hv : (pos : ℤ) - neg = k := by rw [← hk']; simp
    rw [← hv, hav, hbv]
    simp only [g, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sub_mul,
      sum_sub_distrib, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  · intro i
    rw [hc]
    split_ifs
    · have h₁ : (a i : ℤ) < (↑(2 ^ e : ℕ) : ℤ) := by exact_mod_cast ha i
      have h₂ : (b i : ℤ) < (↑(2 ^ e : ℕ) : ℤ) := by exact_mod_cast hb i
      rw [abs_le]
      omega
    · simp
  · intro i hi
    rw [hc, ite_eq_right (not_lt.mpr hi)]
  · refine le_trans (sum_le_sum fun i hi => ?_) ht
    rw [hc, ite_eq_left (mem_range.mp hi)]
    omega

/-- The proposals used by the grade test are validated by the same two masks. -/
theorem grade_sound {w n e k bound : ℕ} (he : e + 1 ≤ w)
    (hs : n * (2 ^ e + 2 ^ e) < 2 ^ w - 1)
    (h : grade w n e k bound = true) :
    ∃ g : ℤ[X], g.eval (2 ^ w) = k ∧ Graded n e bound g := by
  simp only [grade, bindN_eq] at h
  exact signed_sound he hs h

/-- An exact product check and a graded mask certify the polynomial quotient. -/
theorem divide_sound {w n e a m bound : ℕ} {r f : ℤ[X]} (hr : CfLe r m) (hf : MulLe f a)
    (hb : m + 2 ^ e * a < 2 ^ w) (he : e + 1 ≤ w)
    (hs : n * (2 ^ e + 2 ^ e) < 2 ^ w - 1)
    (h : divide w n e (f.eval (2 ^ w)).natAbs (r.eval (2 ^ w)).natAbs bound = true) :
    ∃ g, r = g * f ∧ Graded n e bound g := by
  simp only [divide, bindN_eq, Bool.and_eq_true] at h
  obtain ⟨g, hv, hg⟩ := grade_sound he hs h.2
  have hh : (g.eval (2 ^ w) * f.eval (2 ^ w)).natAbs = (r.eval (2 ^ w)).natAbs := by
    rw [Int.natAbs_mul, hv, Int.natAbs_natCast]
    exact Nat.eq_of_beq_eq_true h.1
  have aux (p : ℤ[X]) (hp : Graded n e bound p)
      (hv : (p * f).eval (2 ^ w) = r.eval (2 ^ w)) : r = p * f := by
    refine sub_eq_zero.mp (eq_zero_of_eval (b := 2 ^ w) (fun i => ?_)
      (by rw [eval_sub, hv, sub_self]))
    rw [coeff_sub]
    refine (abs_sub _ _).trans_lt ((add_le_add (hr i) (hf p _ hp.1.1 i)).trans_lt ?_)
    exact_mod_cast hb
  rcases Int.natAbs_eq_natAbs_iff.mp hh with ha | ha
  · exact ⟨g, aux g hg (by rw [eval_mul, ha]), hg⟩
  · have hn : Graded n e bound (-g) := by
      refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ?_⟩
      · simpa using hg.1.1 i
      · simp [hg.1.2 i hi]
      · simpa only [coeff_neg, Int.natAbs_neg] using hg.2
    exact ⟨-g, aux _ hn (by rw [eval_mul, eval_neg, neg_mul, ha, neg_neg]), hn⟩

end

end QED.FourLoop.GroupV.LegsGraded
