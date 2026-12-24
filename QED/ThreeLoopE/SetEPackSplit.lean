/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESplitFast
import Mathlib.Tactic.Linarith

/-!
# Comparison of two large polynomials in different orders

`Pack.isZero` needs the monomials in the order of the packing. `Pack.mulEq` compares `P` with
`c * Q` for lists in any order: it first separates the monomials by their exponents in some atoms,
and compares each part by `Pack.isZero`.
-/

@[expose] public section

namespace QED.ThreeLoopE.Engine

namespace Pack

/-- The monomials with the exponent `k` in the atom `i`. -/
def part (i k : ℕ) (P : CPoly) : CPoly := P.filter fun t => Nat.beq (t.1.getD i 0) k

/-- The check of `P = c * Q`: a pair `(i, n)` separates by the exponent of the atom `i`, which is
below `n`. -/
def mulEq (p : Par) (c : CPoly) : List (ℕ × ℕ) → CPoly → CPoly → Bool
  | [], P, Q => (P.isEmpty && Q.isEmpty) || isZero p [(P, [(none, [([], -1)])]), (Q, [(none, c)])]
  | (i, n) :: L, P, Q => P.all (fun t => Nat.blt (t.1.getD i 0) n) &&
      (Q.all (fun t => Nat.blt (t.1.getD i 0) n) &&
        (List.range n).all fun k => mulEq p c L (part i k P) (part i k Q))

theorem eval_part (i n : ℕ) (P : CPoly) (h : P.all (fun t => Nat.blt (t.1.getD i 0) n) = true)
    (v : ℕ → ℝ) : P.eval v = ∑ k ∈ Finset.range n, (part i k P).eval v := by
  induction P with
  | nil => simp [part, CPoly.eval_nil]
  | cons t P ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have ht : t.1.getD i 0 < n := by simpa [Nat.blt_eq] using h.1
    have e (k : ℕ) : (part i k (t :: P)).eval v =
        (if t.1.getD i 0 = k then (t.2 : ℝ) * t.1.eval v else 0) + (part i k P).eval v := by
      by_cases hk : t.1.getD i 0 = k
      · have : part i k (t :: P) = t :: part i k P :=
          List.filter_cons_of_pos (by simpa using hk)
        rw [this, CPoly.eval_cons, ite_eq_left hk]
      · have : part i k (t :: P) = part i k P := List.filter_cons_of_neg (by simpa using hk)
        rw [this, ite_eq_right hk, zero_add]
    rw [CPoly.eval_cons, ih h.2]
    simp only [e, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 ht)]

/-- **Soundness of the comparison.** -/
theorem eval_of_mulEq {p : Par} {c : CPoly} (L : List (ℕ × ℕ)) {P Q : CPoly}
    (h : mulEq p c L P Q = true) (v : ℕ → ℝ) : P.eval v = c.eval v * Q.eval v := by
  induction L generalizing P Q with
  | nil =>
    simp only [mulEq, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [CPoly.eval_nil]
    · have h1 := isZero_sound h v
      simp only [Prods.eval, der, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        CPoly.eval_cons, CPoly.eval_nil, Mono.eval_nil] at h1
      push_cast at h1
      linarith
  | cons a L ih =>
    obtain ⟨i, n⟩ := a
    simp only [mulEq, Bool.and_eq_true] at h
    obtain ⟨hP, hQ, hk⟩ := h
    rw [eval_part i n P hP, eval_part i n Q hQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk' => ih (List.all_eq_true.1 hk k (List.mem_range.2
      (Finset.mem_range.1 hk')))

end Pack

end QED.ThreeLoopE.Engine
