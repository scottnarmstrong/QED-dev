/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.SparseUnit.Inverse
public import QED.FourLoop.LoopB.SolvedLabels

/-!
# The matrix of a solution with one block, from its sparse rows modulo 31

* `Solution.inv_of_rows`: if the relations have at the integer `x₀` modulo `31` the sparse rows
  `r i`, and zero is the only solution of this system, then the condition `Solution.Ok.inv` is true
  for the only block.
-/

public section

open QED.Algebra.SparseUnit

namespace QED.FourLoop.LoopB.Passage.Solution

variable {S : Solution}

/-- The value of a form in another ring. -/
theorem sum_cast {R : Type*} [CommRing R] (φ : List ℤ → ℤ) (V : ℕ → ℤ) (f : Form) :
    ((f.sum φ V : ℤ) : R) = f.sum (fun l => (φ l : R)) fun c => (V c : R) := by
  induction f with
  | nil => simp [Form.sum]
  | cons u f ih =>
    simp only [Form.sum, List.map_cons, List.sum_cons] at ih ⊢
    rw [Int.cast_add, Int.cast_mul, ih]

/-- **The condition for a block from its sparse rows**: `r i` is the relation `i` at the integer
`x₀` modulo `31`, and zero is the only solution of the system. -/
theorem inv_of_rows {n : ℕ} {r : ℕ → List (ℕ × ℕ)} {x₀ : ℤ} (h0 : S.b 0 = 0) (h1 : S.b 1 = n)
    (hr : ∀ i < n, ∀ y : ℕ → ZMod 31, rowSum y (r i) =
      (S.f i).sum (fun l => ((evZ x₀ l : ℤ) : ZMod 31))
        fun c => if S.pos c < n then y (S.pos c) else 0)
    (hz : ∀ y : ℕ → ZMod 31, (∀ i < n, rowSum y (r i) = 0) → ∀ c < n, y c = 0) :
    ∃ p x₀ N, 1 < p ∧ ∀ i, S.b 0 ≤ i → i < S.b (0 + 1) → S.RowInv 0 p x₀ N i := by
  obtain ⟨N, hN⟩ := exists_inverse hz
  have : NeZero (31 : ℕ) := ⟨by norm_num⟩
  refine ⟨31, x₀, fun k l => ((N k l).val : ℤ), by norm_num, fun i _ hi l _ hl => ?_⟩
  rw [Nat.zero_add, h1] at hi hl
  have h2 := (hr i hi fun k => N k l).symm.trans (hN i hi l hl)
  have h3 : (((S.f i).sum (evZ x₀) fun c => if S.b 0 ≤ S.pos c ∧ S.pos c < S.b (0 + 1) then
      ((N (S.pos c) l).val : ℤ) else 0 : ℤ) : ZMod 31) =
        ((if i = l then 1 else 0 : ℤ) : ZMod 31) := by
    rw [sum_cast, h0, Nat.zero_add, h1]
    refine Eq.trans ?_ (h2.trans (by split_ifs <;> simp))
    refine congrArg (Form.sum _ · _) (funext fun c => ?_)
    simp only [Nat.zero_le, true_and]
    split_ifs
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · exact Int.cast_zero
  have h4 := (ZMod.intCast_eq_intCast_iff _ _ 31).1 h3
  refine Eq.trans h4 ?_
  split_ifs <;> norm_num

end QED.FourLoop.LoopB.Passage.Solution

end
