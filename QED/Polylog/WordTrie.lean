/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring

/-!
# Collecting rational combinations of words by the kernel

A rational combination of words over an alphabet of seven digits is stored in a trie, so that equal
words are collected. If all coefficients of the trie are zero, the combination vanishes for every
real function of words. The checks are meant to be run by `decide +kernel`.

## Main results

* `QED.Polylog.WTrie.eval_eq_zero`: a trie with zero coefficients has the value `0`.
-/

@[expose] public section

namespace QED.Polylog

/-- The seven digits. -/
inductive Dig where
  | d0 | d1 | d2 | d3 | d4 | d5 | d6
  deriving DecidableEq, Repr

/-- A rational combination of words of digits. -/
inductive WTrie where
  | nil
  | node (c : ℚ) (t0 t1 t2 t3 t4 t5 t6 : WTrie)

namespace WTrie

/-- The value of the combination on a function of words. -/
noncomputable def eval : WTrie → (List Dig → ℝ) → ℝ
  | nil, _ => 0
  | node c t0 t1 t2 t3 t4 t5 t6, φ =>
    c * φ [] + eval t0 (fun w => φ (.d0 :: w)) + eval t1 (fun w => φ (.d1 :: w)) +
      eval t2 (fun w => φ (.d2 :: w)) + eval t3 (fun w => φ (.d3 :: w)) +
      eval t4 (fun w => φ (.d4 :: w)) + eval t5 (fun w => φ (.d5 :: w)) +
      eval t6 (fun w => φ (.d6 :: w))

/-- The sum of two combinations. -/
def add : WTrie → WTrie → WTrie
  | nil, t => t
  | node c t0 t1 t2 t3 t4 t5 t6, t => match t with
    | nil => node c t0 t1 t2 t3 t4 t5 t6
    | node c' s0 s1 s2 s3 s4 s5 s6 =>
      node (c + c') (add t0 s0) (add t1 s1) (add t2 s2) (add t3 s3) (add t4 s4) (add t5 s5)
        (add t6 s6)

/-- One word with a coefficient. -/
def single (c : ℚ) : List Dig → WTrie
  | [] => node c nil nil nil nil nil nil nil
  | .d0 :: w => node 0 (single c w) nil nil nil nil nil nil
  | .d1 :: w => node 0 nil (single c w) nil nil nil nil nil
  | .d2 :: w => node 0 nil nil (single c w) nil nil nil nil
  | .d3 :: w => node 0 nil nil nil (single c w) nil nil nil
  | .d4 :: w => node 0 nil nil nil nil (single c w) nil nil
  | .d5 :: w => node 0 nil nil nil nil nil (single c w) nil
  | .d6 :: w => node 0 nil nil nil nil nil nil (single c w)

/-- The combination with the digit `d` put before each word. -/
def push (t : WTrie) : Dig → WTrie
  | .d0 => node 0 t nil nil nil nil nil nil
  | .d1 => node 0 nil t nil nil nil nil nil
  | .d2 => node 0 nil nil t nil nil nil nil
  | .d3 => node 0 nil nil nil t nil nil nil
  | .d4 => node 0 nil nil nil nil t nil nil
  | .d5 => node 0 nil nil nil nil nil t nil
  | .d6 => node 0 nil nil nil nil nil nil t

/-- A multiple of a combination. -/
def smul (a : ℚ) : WTrie → WTrie
  | nil => nil
  | node c t0 t1 t2 t3 t4 t5 t6 => node (a * c) (smul a t0) (smul a t1) (smul a t2) (smul a t3)
      (smul a t4) (smul a t5) (smul a t6)

/-- The sum of a list of combinations. -/
def sum {β : Type*} (f : β → WTrie) : List β → WTrie
  | [] => nil
  | x :: L => add (f x) (sum f L)

/-- All coefficients are zero. -/
def isZero : WTrie → Bool
  | nil => true
  | node c t0 t1 t2 t3 t4 t5 t6 => c == 0 && (isZero t0 && (isZero t1 && (isZero t2 &&
      (isZero t3 && (isZero t4 && (isZero t5 && isZero t6))))))

theorem eval_add : ∀ (t s : WTrie) (φ : List Dig → ℝ), (add t s).eval φ = t.eval φ + s.eval φ
  | nil, s, φ => by simp [add, eval]
  | node .., nil, φ => by simp [add, eval]
  | node c t0 t1 t2 t3 t4 t5 t6, node c' s0 s1 s2 s3 s4 s5 s6, φ => by
    simp only [add, eval, eval_add t0, eval_add t1, eval_add t2, eval_add t3, eval_add t4,
      eval_add t5, eval_add t6]
    push_cast
    ring

theorem eval_single (c : ℚ) : ∀ (w : List Dig) (φ : List Dig → ℝ),
    (single c w).eval φ = c * φ w
  | [], φ => by simp [single, eval]
  | d :: w, φ => by cases d <;> simp [single, eval, eval_single c w]

theorem eval_push (t : WTrie) (d : Dig) (φ : List Dig → ℝ) :
    (push t d).eval φ = t.eval fun w => φ (d :: w) := by cases d <;> simp [push, eval]

theorem eval_smul (a : ℚ) : ∀ (t : WTrie) (φ : List Dig → ℝ), (smul a t).eval φ = a * t.eval φ
  | nil, φ => by simp [smul, eval]
  | node c t0 t1 t2 t3 t4 t5 t6, φ => by
    simp only [smul, eval, eval_smul a t0, eval_smul a t1, eval_smul a t2, eval_smul a t3,
      eval_smul a t4, eval_smul a t5, eval_smul a t6]
    push_cast
    ring

theorem eval_sum {β : Type*} (f : β → WTrie) (φ : List Dig → ℝ) : ∀ L : List β,
    (sum f L).eval φ = (L.map fun x => (f x).eval φ).sum
  | [] => by simp [sum, eval]
  | x :: L => by simp [sum, eval_add, eval_sum f φ L]

theorem eval_eq_zero : ∀ (t : WTrie), t.isZero = true → ∀ φ : List Dig → ℝ, t.eval φ = 0
  | nil, _, φ => rfl
  | node c t0 t1 t2 t3 t4 t5 t6, h, φ => by
    simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hc, h0, h1, h2, h3, h4, h5, h6⟩ := h
    simp [eval, hc, eval_eq_zero t0 h0, eval_eq_zero t1 h1, eval_eq_zero t2 h2,
      eval_eq_zero t3 h3, eval_eq_zero t4 h4, eval_eq_zero t5 h5, eval_eq_zero t6 h6]

end WTrie

end QED.Polylog

end
