/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.MoveRows
public import QED.FourLoop.LoopB.RowsOneBox
public import QED.FourLoop.LoopB.RowsFree0
public import QED.FourLoop.LoopB.RowsFree1

/-!
# The tables of relations of the families 0, 1 and 2 with moves

`tabOneBox mv` (at `t = 1`) and `tabFreeBox mv` (for every `t > 0`) have the relations of
integration by parts of the families `0`, `1` and `2` and the relations of `mv`. The numbers are
those of `tabFree`, and the places of the other families are empty:

* `16 (5 i + j) + 2 k` for the family `k`, the loop momentum `i` and the added momentum `j`;
* `2 o + 1` for the relation `o` of `mv`.

`tabOneBox_moves` and `tabFreeBox_moves` prove the conditions `OpOne` and `OpFree` when `mv` is
a table of moves and symmetries which passes its finite check.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert
open QED.DimReg.GaussCert (Chg MTab)

variable {mv : Tab} {P : QED.Algebra.RowCert.Box} {cs : List Chg} {t : MTab}

/-- The relations of the families `0`, `1`, `2` at `t = 1`, and the relations of `mv`. -/
noncomputable def tabOneBox (mv : Tab) : Tab :=
  .nd (.nd (.nd (.nd one0 .nil) (.nd one2 .nil)) (.nd (.nd one1 .nil) .nil)) mv

/-- The relations of the families `0`, `1`, `2` for every `t > 0`, and the relations of `mv`. -/
noncomputable def tabFreeBox (mv : Tab) : Tab :=
  .nd (.nd (.nd (.nd free0 .nil) (.nd free2 .nil)) (.nd (.nd free1 .nil) .nil)) mv

theorem tabOneBox_all (h : mv.All (OpOne P)) : (tabOneBox mv).All (OpOne P) :=
  ⟨⟨⟨⟨one0.all, trivial⟩, one2.all, trivial⟩, ⟨one1.all, trivial⟩, trivial⟩, h⟩

theorem tabFreeBox_all (hP : P.D + 1 ≤ P.S) (h : mv.All (OpFree P)) :
    (tabFreeBox mv).All (OpFree P) :=
  ⟨⟨⟨⟨free0.all hP, trivial⟩, free2.all hP, trivial⟩, ⟨free1.all hP, trivial⟩, trivial⟩, h⟩

/-- **The families `0`, `1`, `2` at `t = 1` with moves and symmetries.** The changes `cs` have to be
good at mass `1`. -/
theorem tabOneBox_moves (hc : ∀ c ∈ cs, prob.one.ChgOk c) (ht : t.ok 14 8 false cs = true) :
    (tabOneBox (t.tab 56)).All (OpOne P) :=
  tabOneBox_all (moves_one hc ht)

/-- **The families `0`, `1`, `2` for every `t > 0` with moves and symmetries.** The changes `cs`
have to be good for every mass. -/
theorem tabFreeBox_moves (hc : ∀ c ∈ cs, prob.ChgOk c) (hP : P.D + 1 ≤ P.S)
    (ht : t.ok 14 8 true cs = true) : (tabFreeBox (t.tab 56)).All (OpFree P) :=
  tabFreeBox_all hP (moves_free hc hP ht)

end QED.FourLoop.LoopB.Families
