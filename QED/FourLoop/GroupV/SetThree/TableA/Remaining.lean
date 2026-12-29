/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.TableA.Remaining01
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining02
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining03
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining04
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining05
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining06
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining07
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining08
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining09
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining10
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining11
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining12
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining13
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining14
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining15
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining16
public import QED.FourLoop.GroupV.SetThree.TableA.Remaining17
public import QED.FourLoop.GroupV.RemainingRows.TargetReduction

/-!
# All remaining rows of table A of set 3

The table `A` as a tested list of files and tables (`checkedLists`), and its remaining rows compared
with the whole target of the set (`remainingTables`), up to the exceptions `remainingEntries` and
`remainingTargetRows`.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.TableA

open RemainingRows

/-- **Table A is a tested list** of files and tables. -/
theorem checkedLists : Usual.CheckedLists Joined.files Joined.tables Joined.totals where
  joined := Joined.joined
  tableProofs := ⟨
    ⟨Closing01.EN, Closing01.OC⟩, ⟨Closing02.EN, Closing02.OC⟩, ⟨Closing03.EN, Closing03.OC⟩,
    ⟨Closing04.EN, Closing04.OC⟩, ⟨Closing05.EN, Closing05.OC⟩, ⟨Closing06.EN, Closing06.OC⟩,
    ⟨Closing07.EN, Closing07.OC⟩, ⟨Closing08.EN, Closing08.OC⟩, ⟨Closing09.EN, Closing09.OC⟩,
    ⟨Closing10.EN, Closing10.OC⟩, ⟨Closing11.EN, Closing11.OC⟩, ⟨Closing12.EN, Closing12.OC⟩,
    ⟨Closing13.EN, Closing13.OC⟩, ⟨Closing14.EN, Closing14.OC⟩, ⟨Closing15.EN, Closing15.OC⟩,
    ⟨Closing16.EN, Closing16.OC⟩, ⟨Closing17.EN, Closing17.OC⟩, trivial⟩
  stops := by decide +kernel

/-- The entries of table A that belong to the final integrals. -/
noncomputable def remainingEntries : List Entry :=
  Remaining01.entries ++ (Remaining02.entries ++ (Remaining03.entries ++ (Remaining04.entries ++
  (Remaining05.entries ++ (Remaining06.entries ++ (Remaining07.entries ++ (Remaining08.entries ++
  (Remaining09.entries ++ (Remaining10.entries ++ (Remaining11.entries ++ (Remaining12.entries ++
  (Remaining13.entries ++ (Remaining14.entries ++ (Remaining15.entries ++ (Remaining16.entries ++
  (Remaining17.entries ++ []))))))))))))))))

/-- The rows of the target that belong to the final integrals. -/
noncomputable def remainingTargetRows : List ℕ :=
  Remaining01.rows ++ (Remaining02.rows ++ (Remaining03.rows ++ (Remaining04.rows ++
  (Remaining05.rows ++ (Remaining06.rows ++ (Remaining07.rows ++ (Remaining08.rows ++
  (Remaining09.rows ++ (Remaining10.rows ++ (Remaining11.rows ++ (Remaining12.rows ++
  (Remaining13.rows ++ (Remaining14.rows ++ (Remaining15.rows ++ (Remaining16.rows ++
  (Remaining17.rows ++ []))))))))))))))))

/-- **The remaining rows of table A** agree with the target of the set, up to the exceptions. -/
theorem remainingTables : Usual.Tables setThreeTarget Joined.tables Joined.totals 0 170080
    remainingEntries remainingTargetRows :=
  .cons Remaining01.piece <| .cons Remaining02.piece <| .cons Remaining03.piece <|
  .cons Remaining04.piece <| .cons Remaining05.piece <| .cons Remaining06.piece <|
  .cons Remaining07.piece <| .cons Remaining08.piece <| .cons Remaining09.piece <|
  .cons Remaining10.piece <| .cons Remaining11.piece <| .cons Remaining12.piece <|
  .cons Remaining13.piece <| .cons Remaining14.piece <| .cons Remaining15.piece <|
  .cons Remaining16.piece <| .cons Remaining17.piece <| .nil _ _

end QED.FourLoop.GroupV.SetThree.TableA
