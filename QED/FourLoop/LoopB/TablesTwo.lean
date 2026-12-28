/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.MoveRows
public import QED.FourLoop.LoopB.RowsOne
public import QED.FourLoop.LoopB.RowsFree1
public import QED.FourLoop.LoopB.RowsFree2

/-!
# The tables of relations of the families 3 and 4 with moves

`tabOneTwo mv` (at `t = 1`) and `tabFreeTwo mv` (for every `t > 0`) have the relations of
integration by parts of the families `3` and `4` and the relations of `mv`. The numbers are those
of `tabFree`, and the places of the other families are empty:

* `16 (5 i + j) + 2 k` for the family `k`, the loop momentum `i` and the added momentum `j`;
* `2 o + 1` for the relation `o` of `mv`.

`tabOneTwo_moves` and `tabFreeTwo_moves` prove the conditions `OpOne` and `OpFree` when `mv` is a
table of moves and symmetries which passes its finite check.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert
open QED.DimReg.GaussCert (Chg MTab)

variable {mv : Tab} {P : QED.Algebra.RowCert.Box} {cs : List Chg} {t : MTab}

/-- The relations of the families `3` and `4` at `t = 1`, and the relations of `mv`. -/
noncomputable def tabOneTwo (mv : Tab) : Tab :=
  .nd (.nd (.nd (.nd .nil one4) .nil) (.nd .nil (.nd one3 .nil))) mv

/-- The relations of the families `3` and `4` for every `t > 0`, and the relations of `mv`. -/
noncomputable def tabFreeTwo (mv : Tab) : Tab :=
  .nd (.nd (.nd (.nd .nil free4) .nil) (.nd .nil (.nd free3 .nil))) mv

theorem tabOneTwo_all (h : mv.All (OpOne P)) : (tabOneTwo mv).All (OpOne P) :=
  ⟨⟨⟨⟨trivial, one4.all⟩, trivial⟩, trivial, one3.all, trivial⟩, h⟩

theorem tabFreeTwo_all (hP : P.D + 1 ≤ P.S) (h : mv.All (OpFree P)) :
    (tabFreeTwo mv).All (OpFree P) :=
  ⟨⟨⟨⟨trivial, free4.all hP⟩, trivial⟩, trivial, free3.all hP, trivial⟩, h⟩

/-- **The families `3` and `4` at `t = 1` with moves and symmetries.** The changes `cs` have to be
good at mass `1`. -/
theorem tabOneTwo_moves (hc : ∀ c ∈ cs, prob.one.ChgOk c) (ht : t.ok 14 8 false cs = true) :
    (tabOneTwo (t.tab 56)).All (OpOne P) :=
  tabOneTwo_all (moves_one hc ht)

/-- **The families `3` and `4` for every `t > 0` with moves and symmetries.** The changes `cs` have
to be good for every mass. -/
theorem tabFreeTwo_moves (hc : ∀ c ∈ cs, prob.ChgOk c) (hP : P.D + 1 ≤ P.S)
    (ht : t.ok 14 8 true cs = true) : (tabFreeTwo (t.tab 56)).All (OpFree P) :=
  tabFreeTwo_all hP (moves_free hc hP ht)

end QED.FourLoop.LoopB.Families
