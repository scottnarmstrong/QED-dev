/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Basic

/-!
# A fast check that a list contains all indices with a property

A table of a set of functions has a row for each function with some property. To look for the row of
each function costs a step for every pair. Here the indices of the rows are the bits of one number,
so the check needs one step for each row and one for each function.

* `bitsOf`: the number whose bits are the entries of a list;
* `mem_of_covered`: **every index with the property is in the list**, if the check passes.
-/

@[expose] public section

namespace QED.FourLoop.Ends

/-- The number whose bits are the entries of a list. -/
def bitsOf : List ℕ → ℕ
  | [] => 0
  | i :: l => Nat.lor (Nat.shiftLeft 1 i) (bitsOf l)

/-- A bit of the number `bitsOf l` is an entry of the list. -/
theorem mem_of_testBit_bitsOf {i : ℕ} : ∀ {l : List ℕ}, (bitsOf l).testBit i = true → i ∈ l
  | [], h => by simp [bitsOf] at h
  | j :: l, h => by
    change (1 <<< j ||| bitsOf l).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    exact h.elim (fun h => h ▸ List.mem_cons_self) fun h =>
      List.mem_cons_of_mem _ (mem_of_testBit_bitsOf h)

/-- The check that the list `l` contains all indices below `n` with the property `p`. -/
def covered (n : ℕ) (p : ℕ → Bool) (l : List ℕ) : Bool :=
  Nat.beq (Nat.lor (bitsOf l) (bitsOf ((List.range n).filter fun i => !p i)))
    (Nat.sub (Nat.shiftLeft 1 n) 1)

/-- **Every index below `n` with the property `p` is in the list `l`**, if the check passes. -/
theorem mem_of_covered {n : ℕ} {p : ℕ → Bool} {l : List ℕ} (h : covered n p l = true) {i : ℕ}
    (hi : i < n) (hp : p i = true) : i ∈ l := by
  have h1 : bitsOf l ||| bitsOf ((List.range n).filter fun i => !p i) = 2 ^ n - 1 := by
    rw [← Nat.one_shiftLeft]
    exact Nat.eq_of_beq_eq_true h
  have h2 := congrArg (·.testBit i) h1
  simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.or_eq_true] at h2
  refine h2.elim mem_of_testBit_bitsOf fun h => ?_
  have h3 := (List.mem_filter.1 (mem_of_testBit_bitsOf h)).2
  simp [hp] at h3

end QED.FourLoop.Ends

end
