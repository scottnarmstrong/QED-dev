/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.WardTurn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(d): the Ward identities for the sum over the orders

* `Rule`: the identities between the values of closed loops: a vertex with the momentum of the
  photon `0` or `3`, the insertions of a letter in all lines, a loop read backwards. The two sides
  are lists of loops;
* `rules`: 57 identities, each with the side on which it is used;
* `codeSum`: **the loops with four plain vertices and the loops `boxCodes`** have the same values
  in the sum over the orders. The kernel checks that the lists of all sides agree up to the order.
-/

@[expose] public section

open QED.DimReg.FormalTrace QED.DimReg.Frac
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopC (Mom)

namespace QED.FourLoop.LoopD

/-- The identities between the values of closed loops. -/
inductive Rule
  /-- A vertex with the momentum of the photon `0`, after the letter `y`. -/
  | first (a : Code) (y : Fin 6) (m n : Fin 8) (b : Code)
  /-- A vertex with the momentum of the photon `3`, after the letter `y`. -/
  | last (a : Code) (y : Fin 6) (m n : Fin 8) (b : Code)
  /-- The insertions of the letter `z` in all lines. -/
  | ins (z : Fin 6) (w : Code)
  /-- The loop read backwards. -/
  | turn (w : Code)

namespace Rule

/-- The loops on the left side. -/
def left : Rule → List Code
  | first a y m n b => [a ++ (y, m) :: (4, n) :: b, a ++ (y, m) :: b]
  | last a y m n b => [a ++ (y, m) :: (5, n) :: b, a ++ (y, n) :: b]
  | ins z w => insC z w
  | turn w => if w.length % 2 = 0 then [revC w] else [revC w, w]

/-- The loops on the right side. -/
def right : Rule → List Code
  | first a y _ n b => [a ++ (y, n) :: b]
  | last a y m _ b => [a ++ (y, m) :: b]
  | ins _ _ => []
  | turn w => if w.length % 2 = 0 then [w] else []

/-- The conditions: there is an order with all lines, each photon occurs once, and the momenta at
the vertex agree. -/
def Good : Rule → Prop
  | first a y m n b => (∃ s, In s (a ++ (y, m) :: (4, n) :: b)) ∧ lin m - lin n = k 0 ∧
      Full (a ++ (y, m) :: b)
  | last a y m n b => (∃ s, In s (a ++ (y, m) :: (5, n) :: b)) ∧ lin n - lin m = k 2 ∧
      Full (a ++ (y, m) :: b)
  | ins z w => (∃ s, In s w) ∧ Full ((z, 0) :: w)
  | turn w => (∃ s, In s w) ∧ Full w

instance : DecidablePred Good := fun r => by cases r <;> unfold Good <;> infer_instance

variable {d : ℝ} (hd : Irr d) (hd0 : 0 < d) {x : Fld 4} (hx : x ∈ Out) {σ : ℕ → Letter Mom}
  (hσ : FourPaired σ) (hl : NoLoop σ)

include hd hd0 hx hσ hl

/-- **The two sides have the same value.** -/
theorem sum_eq : ∀ {r : Rule}, r.Good →
    (r.left.map (V d x σ)).sum = (r.right.map (V d x σ)).sum
  | first a y m n b, ⟨⟨s, hs⟩, hm, hf⟩ => by
    have h := ward_first hd hd0 hx hs hm (paired_code hσ hf)
    simp only [left, right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linear_combination h
  | last a y m n b, ⟨⟨s, hs⟩, hm, hf⟩ => by
    have h := ward_last hd hd0 hx hs hm (paired_code hσ hf)
    simp only [left, right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linear_combination h
  | ins z w, ⟨⟨s, hs⟩, hf⟩ => sum_insC hd hx (noLoop_lett hl) hs hd0 z (paired_insert hσ hf)
  | turn w, ⟨⟨s, hs⟩, hf⟩ => by
    have h := V_turn hd hd0 hx hl hs (paired_code hσ hf)
    simp only [left, right]
    split_ifs with h2
    · rw [(Nat.even_iff.2 h2).neg_one_pow] at h
      simp [h]
    · rw [(Nat.not_even_iff_odd.1 fun e => h2 (Nat.even_iff.1 e)).neg_one_pow] at h
      simp [h]

end Rule

/-- The identities for the sum over the orders. With `false` the sides are exchanged. -/
def rules : List (Rule × Bool) := [
  (.turn [(2, 0), (0, 0), (4, 1), (1, 3), (5, 7), (3, 7)], true),
  (.turn [(2, 0), (0, 1), (1, 3), (3, 7)], false),
  (.first [] 2 0 1 [(0, 1), (3, 5), (1, 7)], true),
  (.turn [(2, 0), (1, 2), (3, 6), (0, 7)], false),
  (.turn [(2, 0), (4, 1), (5, 5), (3, 5), (1, 7), (0, 7)], true),
  (.ins 0 [(2, 0), (1, 2), (3, 2), (5, 6), (4, 7)], false),
  (.turn [(2, 0), (4, 1), (5, 5), (3, 5), (0, 5), (1, 7)], true),
  (.turn [(2, 0), (4, 1), (5, 5), (0, 5), (3, 5), (1, 7)], true),
  (.turn [(2, 0), (4, 1), (0, 1), (5, 5), (3, 5), (1, 7)], true),
  (.turn [(2, 0), (4, 1), (5, 5), (1, 7), (3, 7), (0, 7)], true),
  (.ins 0 [(2, 0), (3, 0), (1, 2), (5, 6), (4, 7)], false),
  (.turn [(2, 0), (4, 1), (5, 5), (1, 7), (0, 7), (3, 7)], true),
  (.turn [(2, 0), (4, 1), (5, 5), (0, 5), (1, 7), (3, 7)], true),
  (.turn [(2, 0), (4, 1), (0, 1), (5, 5), (1, 7), (3, 7)], true),
  (.ins 3 [(2, 0), (4, 1), (5, 5), (0, 5), (1, 7)], true),
  (.ins 3 [(2, 0), (4, 1), (0, 1), (5, 5), (1, 7)], true),
  (.ins 3 [(2, 0), (4, 1), (0, 1), (1, 3), (5, 7)], true),
  (.ins 3 [(2, 0), (4, 1), (0, 1), (1, 3)], false),
  (.last [(2, 0), (3, 0), (4, 1), (0, 1)] 1 3 7 [], false),
  (.last [(2, 0), (3, 0), (4, 1)] 0 1 5 [(1, 7)], false),
  (.last [(2, 0), (3, 0)] 4 1 5 [(0, 5), (1, 7)], false),
  (.last [(2, 0)] 3 0 4 [(4, 5), (0, 5), (1, 7)], false),
  (.ins 3 [(2, 0), (4, 1), (5, 5), (1, 7), (0, 7)], true),
  (.ins 3 [(2, 0), (4, 1), (1, 3), (5, 7), (0, 7)], true),
  (.ins 3 [(2, 0), (4, 1), (1, 3), (0, 3), (5, 7)], true),
  (.ins 3 [(2, 0), (4, 1), (1, 3), (0, 3)], false),
  (.last [(2, 0), (3, 0), (4, 1), (1, 3)] 0 3 7 [], false),
  (.last [(2, 0), (3, 0), (4, 1)] 1 3 7 [(0, 7)], false),
  (.last [(2, 0), (3, 0)] 4 1 5 [(1, 7), (0, 7)], false),
  (.last [(2, 0)] 3 0 4 [(4, 5), (1, 7), (0, 7)], false),
  (.first [(2, 0)] 3 4 5 [(0, 5), (1, 7)], true),
  (.turn [(2, 0), (4, 1), (1, 3), (3, 7), (0, 7)], true),
  (.ins 0 [(2, 0), (3, 4), (1, 6), (4, 7)], false),
  (.turn [(2, 0), (4, 1), (1, 3), (0, 3), (3, 7)], true),
  (.turn [(2, 0), (4, 1), (0, 1), (1, 3), (3, 7)], true),
  (.first [(2, 0), (3, 4)] 1 6 7 [(0, 7)], true),
  (.first [(2, 0)] 3 4 5 [(1, 7), (0, 7)], true),
  (.first [] 2 0 1 [(3, 5), (0, 5), (1, 7)], true),
  (.first [] 2 0 1 [(3, 5), (1, 7), (0, 7)], true),
  (.last [(2, 0), (4, 1), (0, 1), (1, 3)] 3 3 7 [], false),
  (.turn [(2, 0), (4, 1), (1, 3), (5, 7), (3, 7), (0, 7)], true),
  (.ins 0 [(2, 0), (3, 0), (5, 4), (1, 6), (4, 7)], false),
  (.turn [(2, 0), (4, 1), (1, 3), (5, 7), (0, 7), (3, 7)], true),
  (.turn [(2, 0), (4, 1), (1, 3), (0, 3), (5, 7), (3, 7)], true),
  (.turn [(2, 0), (4, 1), (0, 1), (1, 3), (5, 7), (3, 7)], true),
  (.last [(2, 0), (4, 1), (0, 1), (3, 1)] 1 3 7 [], false),
  (.last [(2, 0), (4, 1), (0, 1)] 3 1 5 [(1, 7)], false),
  (.last [(2, 0), (4, 1), (1, 3), (0, 3)] 3 3 7 [], false),
  (.last [(2, 0), (4, 1), (1, 3), (3, 3)] 0 3 7 [], false),
  (.last [(2, 0), (4, 1), (1, 3)] 3 3 7 [(0, 7)], false),
  (.last [(2, 0), (4, 1), (3, 1), (0, 1)] 1 3 7 [], false),
  (.last [(2, 0), (4, 1), (3, 1)] 0 1 5 [(1, 7)], false),
  (.last [(2, 0), (4, 1)] 3 1 5 [(0, 5), (1, 7)], false),
  (.last [(2, 0), (4, 1), (3, 1), (1, 3)] 0 3 7 [], false),
  (.last [(2, 0), (4, 1), (3, 1)] 1 3 7 [(0, 7)], false),
  (.last [(2, 0), (4, 1)] 3 1 5 [(1, 7), (0, 7)], false),
  (.ins 0 [(2, 1), (3, 5), (1, 7)], true)]

/-- One side of all identities. -/
def side₁ : List Code := rules.flatMap fun r => if r.2 then r.1.left else r.1.right

/-- The other side of all identities. -/
def side₂ : List Code := rules.flatMap fun r => if r.2 then r.1.right else r.1.left

theorem rules_good : ∀ r ∈ rules, r.1.Good := by decide +kernel

theorem rules_perm : ((List.ofFn plainCode) ++ side₂).Perm
    ((List.ofFn boxCodes).flatten ++ side₁) := by decide +kernel

/-- **The Ward identities for the sum over the orders.** -/
theorem codeSum {d : ℝ} (hd : Irr d) (hd0 : 0 < d) : CodeSum d := by
  intro x hx σ hσ hl
  have h1 : ∀ l : List (Rule × Bool), (∀ r ∈ l, r.1.Good) →
      ((l.flatMap fun r => if r.2 then r.1.left else r.1.right).map (V d x σ)).sum =
        ((l.flatMap fun r => if r.2 then r.1.right else r.1.left).map (V d x σ)).sum := by
    intro l hl2
    induction l with
    | nil => rfl
    | cons r l ih =>
      have h := Rule.sum_eq hd hd0 hx hσ hl (hl2 r (by simp))
      simp only [List.flatMap_cons, List.map_append, List.sum_append]
      rw [ih fun r hr => hl2 r (by simp [hr])]
      split_ifs <;> rw [h]
  have h2 := (rules_perm.map (V d x σ)).sum_eq
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, side₁, side₂,
    h1 rules rules_good] at h2
  have h3 := add_right_cancel h2
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.flatten_cons, List.flatten_nil, List.map_append, List.sum_append,
    add_zero] at h3
  rw [add_assoc, add_assoc]
  exact h3

end QED.FourLoop.LoopD

end
