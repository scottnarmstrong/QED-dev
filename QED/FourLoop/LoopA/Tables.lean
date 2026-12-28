/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MoveRows
public import QED.FourLoop.LoopA.RowTable
public import QED.FourLoop.LoopB.LabelRelations

/-!
# The tables of a certificate for the two families

* `free0`, `free1`: the relations of integration by parts of the two families, for every `T > 0`;
* `tabFree mv`: these relations and a table `mv` of moves between sectors and of symmetries. The
  number of a relation is `16 (5 i + j) + 2 k` for the family `k`, the loop momentum `i < 4` and the
  added momentum `j ≤ 4`, and `2 o + 1` for the relation `o` of `mv`. These are the numbers of
  `QED.FourLoop.LoopB`, with no relations for the families `k = 2, …, 7`;
* `moves_free`: a table of changes of the loop momenta which passes the check `MTab.ok` satisfies
  the conditions for reductions by rows;
* `partsFree`, `movesGood_free`: the same relations and moves for certificates by labels.
-/

@[expose] public section

namespace QED.FourLoop.LoopA.Families

open QED.FourLoop.LoopB.Families
open QED.Algebra.RowCert
open QED.Algebra.RowCert.ByLabel (Term R0)
open QED.DimReg.GaussCert hiding Tab

variable {P : QED.Algebra.RowCert.Box} {ms : List Chg} {t : MTab} {M : MoveMap} {l : Leaf}
  {zero : ℕ → Bool} {T T₀ mv : Tab} {o q q₁ j : ℕ} {look : ℕ → Term}

/-! ### The relations of integration by parts -/

mass_row_table free0 0

mass_row_table free1 1

mass_part_table free0P free0 0

mass_part_table free1P free1 1

/-- The relations of the two families for every `T > 0`, and the relations of `mv`. -/
noncomputable def tabFree (mv : Tab) : Tab :=
  .nd (.nd (.nd (.nd free0 .nil) (.nd .nil .nil)) (.nd (.nd free1 .nil) (.nd .nil .nil))) mv

theorem tabFree_all (hP : P.D + 1 ≤ P.S) (h : mv.All (OpFree P)) : (tabFree mv).All (OpFree P) :=
  ⟨⟨⟨⟨free0.all hP, trivial⟩, trivial, trivial⟩, ⟨free1.all hP, trivial⟩, trivial, trivial⟩, h⟩

/-- The relations of integration by parts in `tabFree`. -/
noncomputable def partsFree : PTab :=
  .nd (.nd (.nd free0P .nil) (.nd .nil .nil)) (.nd (.nd free1P .nil) (.nd .nil .nil))

theorem partsFree_of : partsFree.Of
    (.nd (.nd (.nd free0 .nil) (.nd .nil .nil)) (.nd (.nd free1 .nil) (.nd .nil .nil))) :=
  ⟨⟨⟨free0P.of, trivial⟩, trivial, trivial⟩, ⟨free1P.of, trivial⟩, trivial, trivial⟩

/-! ### Moves and symmetries -/

/-- The families of a change which passes the check. -/
theorem fam_lt {m : Chg} {M : MoveMap} {fr : Bool} (h : M.ok 14 2 fr m = true) :
    m.k < 2 ∧ m.k' < 2 := by
  simp only [MoveMap.ok, Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨h.1, h.2.1⟩

/-- **Moves and symmetries for every `t > 0`.** -/
theorem moves_free (hm : ∀ m ∈ ms, prob.ChgOk m) (hP : P.D + 1 ≤ P.S)
    (h : t.ok 14 2 true ms = true) : (t.tab 56).All (OpFree P) := by
  refine MTab.all (fun m h1 M hM => ?_) h
  obtain ⟨hk, hk'⟩ := fam_lt hM
  let k : Fin 2 := ⟨m.k, hk⟩
  let k' : Fin 2 := ⟨m.k', hk'⟩
  refine MoveMap.all (Nl := 11) (hm m h1) (card_eq k) (card_eq k') (lines_eq k) (lines_eq k') hM
    (fun _ => hP) fun ok T h2 h3 h4 => ⟨h2, fun κ hκ => ⟨?_, (h3 κ hκ).2⟩, fun d t hd h0 ht =>
      h4 d t h0 ht.le (valued hd ht k) (valued hd ht k') _⟩
  rw [Nat.div_eq_of_lt (h3 κ hκ).1]
  norm_num

/-- **The template of a move or a symmetry, for every `t > 0`.** -/
theorem template_free (hc : ∀ m ∈ ms, prob.ChgOk m) (ht : t.ok 14 2 true ms = true)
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

/-- The templates of the moves, for every `t > 0`. -/
theorem movesGood_free (hc : ∀ m ∈ ms, prob.ChgOk m) (ht : t.ok 14 2 true ms = true)
    (hP : P.ok = true) (hS : P.D + 1 ≤ P.S) :
    MovesGood P ((Tab.nd T₀ (t.tab 56)).sys zero (16 ^ 14)) t :=
  fun _ _ _ _ _ _ _ hj ho h => (template_free hc ht hP hS hj ho h).2

end QED.FourLoop.LoopA.Families

end
