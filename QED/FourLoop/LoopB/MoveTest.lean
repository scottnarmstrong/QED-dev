/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MoveTest
public import QED.FourLoop.LoopB.TablesTwo

/-!
# The templates of the moves and symmetries of the families

`tabFreeTwo` and `tabOneTwo` have the relation `j` of a table of moves under the number `2 j + 1`.
If the terms with the numbers `q, …, q₁ - 1` in a table of terms have passed the comparison
`Leaf.run` with the leaf `moveAt t j`, they are the template of this relation, for every accepted
seed (`template_free` for every `t > 0`, `template_one` at `t = 1`).
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert
open QED.Algebra.RowCert.ByLabel (Term R0)
open QED.DimReg.GaussCert hiding Tab

variable {P : QED.Algebra.RowCert.Box} {ms : List Chg} {t : MTab} {M : MoveMap} {l : Leaf}
  {zero : ℕ → Bool} {T : Tab} {o q q₁ j : ℕ} {look : ℕ → Term}

/-- The second table of a pair has the odd numbers. -/
theorem odd_terms (l r : Tab) (j : ℕ) : (Tab.nd l r).terms (2 * j + 1) = r.terms j ∧
    (Tab.nd l r).cond (2 * j + 1) = r.cond j := by
  rw [nd_terms, nd_cond, halfAt_eq, halfAt_eq, show (2 * j + 1) % 2 = 1 by omega,
    show (2 * j + 1) / 2 = j by omega]
  exact ⟨rfl, rfl⟩

/-- **The template of a move or a symmetry, for every `t > 0`.** -/
theorem template_free (hc : ∀ m ∈ ms, prob.ChgOk m) (ht : t.ok 14 8 true ms = true)
    (hP : P.ok = true) (hS : P.D + 1 ≤ P.S) (hj : moveAt t j = .mk M l) (ho : o < 2 ^ 20)
    (h : l.run look ((2 ^ 20 - o) * R0) (16 ^ 14) M.F q₁ q = true) :
    q < q₁ ∧ (Tab.nd T (t.tab 56)).cond (2 * j + 1) = l.c.ok 56 ∧
      (∀ κ, l.c.ok 56 κ = true → κ < 2 ^ 62 ∧ M.im 14 κ < 2 ^ 62) ∧
      IsTpl P look o q (q₁ - q) (M.im 14) (fun _ => q₁ - q) (fun κ => l.c.ok 56 κ = true)
        (relF ((Tab.nd T (t.tab 56)).sys zero (16 ^ 14)) (2 * j + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := MTab.template (S := (Tab.nd T (t.tab 56)).sys zero (16 ^ 14))
    (Nl := 11) hc (fun k hk => ⟨card_eq ⟨k, hk⟩, lines_eq ⟨k, hk⟩⟩) (by norm_num) ht hP
    (fun _ => hS) rfl (odd_terms _ _ j).1 (odd_terms _ _ j).2 hj ho rfl h
  exact ⟨h1, h2, fun κ hκ => ⟨(h3 κ hκ).1.trans (by norm_num), (h3 κ hκ).2.trans (by norm_num)⟩,
    h4⟩

/-- **The template of a move or a symmetry at `t = 1`.** -/
theorem template_one (hc : ∀ m ∈ ms, prob.one.ChgOk m) (ht : t.ok 14 8 false ms = true)
    (hP : P.ok = true) (hj : moveAt t j = .mk M l) (ho : o < 2 ^ 20)
    (h : l.run look ((2 ^ 20 - o) * R0) (16 ^ 14) M.F q₁ q = true) :
    q < q₁ ∧ (Tab.nd T (t.tab 56)).cond (2 * j + 1) = l.c.ok 56 ∧
      (∀ κ, l.c.ok 56 κ = true → κ < 2 ^ 62 ∧ M.im 14 κ < 2 ^ 62) ∧
      IsTpl P look o q (q₁ - q) (M.im 14) (fun _ => q₁ - q) (fun κ => l.c.ok 56 κ = true)
        (relF ((Tab.nd T (t.tab 56)).sys zero (16 ^ 14)) (2 * j + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := MTab.template (S := (Tab.nd T (t.tab 56)).sys zero (16 ^ 14))
    (Nl := 11) hc (fun k hk => ⟨(prob.one_K _).trans (card_eq ⟨k, hk⟩), by
      rw [prob.one_sec]; exact lines_eq ⟨k, hk⟩⟩) (by norm_num) ht hP
    (fun h => absurd h Bool.false_ne_true) rfl (odd_terms _ _ j).1 (odd_terms _ _ j).2 hj ho rfl h
  exact ⟨h1, h2, fun κ hκ => ⟨(h3 κ hκ).1.trans (by norm_num), (h3 κ hκ).2.trans (by norm_num)⟩,
    h4⟩

end QED.FourLoop.LoopB.Families
