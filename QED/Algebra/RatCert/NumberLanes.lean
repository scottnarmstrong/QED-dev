/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.ReplayBox
public import QED.Algebra.RatCert.StoredFun
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# The lanes of a natural number

The lanes of a number are its digits in base `2 ^ s`. `lanesBelow` is a test that all
lanes are small.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset

/-- The lane `k` of `x`. -/
def packedLane (s x k : ℕ) : ℕ := x / 2 ^ (s * k) % 2 ^ s

/-- A number is the sum of its lanes. -/
theorem sum_packedLane (s : ℕ) : ∀ (n : ℕ) {x : ℕ}, x < 2 ^ (s * n) →
    ∑ k ∈ range n, packedLane s x k * 2 ^ (s * k) = x
  | 0, x, h => by
    have h1 : x = 0 := by simpa using h
    simp [h1]
  | n + 1, x, h => by
    have h1 : x / 2 ^ s < 2 ^ (s * n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      exact h
    have h2 (k : ℕ) : packedLane s x (k + 1) = packedLane s (x / 2 ^ s) k := by
      rw [packedLane, packedLane, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ, Nat.add_comm]
    rw [Finset.sum_range_succ']
    simp only [h2, Nat.mul_succ, pow_add, ← Nat.mul_assoc]
    rw [← Finset.sum_mul, sum_packedLane s n h1]
    simpa [packedLane] using Nat.div_add_mod' x (2 ^ s)

/-- Equal numbers have equal lanes, if there is no carry. -/
theorem lanes_eq {s : ℕ} : ∀ {n : ℕ} {f g : ℕ → ℕ}, (∀ k < n, f k < 2 ^ s) →
    (∀ k < n, g k < 2 ^ s) →
    ∑ k ∈ range n, f k * 2 ^ (s * k) = ∑ k ∈ range n, g k * 2 ^ (s * k) → ∀ k < n, f k = g k
  | 0, _, _, _, _, _, k, hk => absurd hk k.not_lt_zero
  | n + 1, f, g, hf, hg, h, k, hk => by
    have h0 (u : ℕ → ℕ) : ∑ k ∈ range (n + 1), u k * 2 ^ (s * k) =
        u 0 + 2 ^ s * ∑ k ∈ range n, u (k + 1) * 2 ^ (s * k) := by
      rw [Finset.sum_range_succ', Nat.add_comm, Finset.mul_sum]
      simp only [Nat.mul_zero, pow_zero, Nat.mul_one, Nat.mul_succ, pow_add]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    rw [h0, h0] at h
    have h1 : f 0 = g 0 := by
      have h2 := congrArg (· % 2 ^ s) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 n.succ_pos),
        Nat.mod_eq_of_lt (hg 0 n.succ_pos)] using h2
    cases k with
    | zero => exact h1
    | succ k =>
      rw [h1] at h
      exact lanes_eq (fun k hk => hf (k + 1) (Nat.succ_lt_succ hk))
        (fun k hk => hg (k + 1) (Nat.succ_lt_succ hk))
        (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) (Nat.add_left_cancel h)) k
        (Nat.lt_of_succ_lt_succ hk)

/-- The bits of a repeated number. -/
private theorem testBit_copies {x s n k j : ℕ} (hx : x < 2 ^ s) (hk : k < n) (hj : j < s) :
    (copies x s n).testBit (s * k + j) = x.testBit j := by
  have h : packedLane s (copies x s n) k = x := by
    have h1 : copies x s n < 2 ^ (s * n) := Nat.mod_lt _ (Nat.two_pow_pos _)
    refine lanes_eq (f := packedLane s (copies x s n)) (g := fun _ => x)
      (fun k _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ _ => hx) ?_ k hk
    rw [sum_packedLane s n h1, repEq x s n hx]
  have h1 := congrArg (fun y : ℕ => y.testBit j) h
  simp only [packedLane, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow,
    Nat.testBit_shiftRight, hj, decide_true, Bool.true_and] at h1
  exact h1

/-- Each of the first `N` lanes of `x` has at most `b` of its `s` bits, and there are no more lanes.
-/
noncomputable def lanesBelow (N s b x : ℕ) : Bool :=
  lazyAnd (Nat.ble (Nat.succ x) (twoPow (Nat.mul s N)))
    (Nat.beq (Nat.land x (copies (Nat.sub (twoPow s) (twoPow b)) s N)) (nat_lit 0))

/-- The meaning of `lanesBelow`. -/
theorem lane_lt_of_lanesBelow {N s b x : ℕ} (hb : b ≤ s) (h : lanesBelow N s b x = true) :
    x < 2 ^ (s * N) ∧ ∀ k < N, packedLane s x k < 2 ^ b := by
  rw [lanesBelow, lazyAnd_eq, Bool.and_eq_true] at h
  refine ⟨Nat.le_of_ble_eq_true h.1, fun k hk => ?_⟩
  have h1 : x &&& copies (2 ^ s - 2 ^ b) s N = 0 := Nat.eq_of_beq_eq_true h.2
  refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
  by_cases hs : j < s
  · have h2 : (2 ^ s - 2 ^ b).testBit j = true := by
      have h3 : 2 ^ s - 2 ^ b = (2 ^ (s - b) - 1) * 2 ^ b := by
        rw [Nat.sub_mul, ← pow_add, Nat.sub_add_cancel hb, Nat.one_mul]
      rw [h3, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
      simp only [hj, decide_true, Bool.true_and, decide_eq_true_eq]
      omega
    have h3 := congrArg (fun y : ℕ => y.testBit (s * k + j)) h1
    simp only [Nat.testBit_and, testBit_copies (Nat.sub_lt (Nat.two_pow_pos s)
      (Nat.two_pow_pos b)) hk hs, h2, Bool.and_true, Nat.zero_testBit] at h3
    rw [packedLane, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, h3, Bool.and_false]
  · exact Nat.testBit_lt_two_pow ((Nat.mod_lt _ (Nat.two_pow_pos s)).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt hs)))

/-- `evalFirst` only evaluates its argument first. -/
theorem evalFirst_eq {α : Type} (a : ℕ) (f : ℕ → α) : evalFirst a f = f a := by
  cases a <;> rfl

/-- Some bits of some bits of a number. -/
theorem bitField_bitField (x a n b m : ℕ) (h : b + m ≤ n) :
    bitField (bitField x a n) b m = bitField x (a + b) m := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  change ((x >>> a % 2 ^ n) >>> b % 2 ^ m).testBit j = (x >>> (a + b) % 2 ^ m).testBit j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < m
  · simp [hj, show b + j < n by omega, Nat.add_assoc]
  · simp [hj]

end QED.Algebra.RatCert.Replay

end
