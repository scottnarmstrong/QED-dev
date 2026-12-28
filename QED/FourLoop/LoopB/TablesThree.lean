/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.MoveRows
public import QED.FourLoop.LoopB.RowsOneThree
public import QED.FourLoop.LoopB.RowsFree2
public import QED.FourLoop.LoopB.RowsFree3

/-!
# The tables of relations of the families 5, 6 and 7 with moves

`tabOneThree mv` (at `t = 1`) and `tabFreeThree mv` (for every `t > 0`) have the relations of
integration by parts of the families `5`, `6` and `7` and the relations of `mv`. The numbers are
those of `tabFree`, and the places of the other families are empty:

* `16 (5 i + j) + 2 k` for the family `k`, the loop momentum `i` and the added momentum `j`;
* `2 o + 1` for the relation `o` of `mv`.

`tabOneThree_moves` and `tabFreeThree_moves` prove the conditions `OpOne` and `OpFree` when `mv` is
a table of moves and symmetries which passes its finite check.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert
open QED.DimReg.GaussCert (Chg MTab)

variable {mv : Tab} {P : QED.Algebra.RowCert.Box} {cs : List Chg} {t : MTab}

/-- The relations of the families `5`, `6`, `7` at `t = 1`, and the relations of `mv`. -/
noncomputable def tabOneThree (mv : Tab) : Tab :=
  .nd (.nd (.nd .nil (.nd .nil one6)) (.nd (.nd .nil one5) (.nd .nil one7))) mv

/-- The relations of the families `5`, `6`, `7` for every `t > 0`, and the relations of `mv`. -/
noncomputable def tabFreeThree (mv : Tab) : Tab :=
  .nd (.nd (.nd .nil (.nd .nil free6)) (.nd (.nd .nil free5) (.nd .nil free7))) mv

theorem tabOneThree_all (h : mv.All (OpOne P)) : (tabOneThree mv).All (OpOne P) :=
  ⟨⟨⟨trivial, trivial, one6.all⟩, ⟨trivial, one5.all⟩, trivial, one7.all⟩, h⟩

theorem tabFreeThree_all (hP : P.D + 1 ≤ P.S) (h : mv.All (OpFree P)) :
    (tabFreeThree mv).All (OpFree P) :=
  ⟨⟨⟨trivial, trivial, free6.all hP⟩, ⟨trivial, free5.all hP⟩, trivial, free7.all hP⟩, h⟩

/-- **The families `5`, `6`, `7` at `t = 1` with moves and symmetries.** The changes `cs` have to be
good at mass `1`. -/
theorem tabOneThree_moves (hc : ∀ c ∈ cs, prob.one.ChgOk c) (ht : t.ok 14 8 false cs = true) :
    (tabOneThree (t.tab 56)).All (OpOne P) :=
  tabOneThree_all (moves_one hc ht)

/-- **The families `5`, `6`, `7` for every `t > 0` with moves and symmetries.** The changes `cs`
have to be good for every mass. -/
theorem tabFreeThree_moves (hc : ∀ c ∈ cs, prob.ChgOk c) (hP : P.D + 1 ≤ P.S)
    (ht : t.ok 14 8 true cs = true) : (tabFreeThree (t.tab 56)).All (OpFree P) :=
  tabFreeThree_all hP (moves_free hc hP ht)

end QED.FourLoop.LoopB.Families
