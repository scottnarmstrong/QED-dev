/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.DecideThree
public import QED.FourLoop.Roster.RosterRows700
public import QED.FourLoop.Roster.RosterRows701
public import QED.FourLoop.Roster.RosterRows702
public import QED.FourLoop.Roster.RosterRows703
public import QED.FourLoop.Roster.RosterRows704
public import QED.FourLoop.Roster.RosterRows705

/-!
# The labels of the rows `rows7_0` to `rows7_5` agree with the shape of III
-/

@[expose] public section

open QED.OrderNine.Campaign

namespace QED.FourLoop.CheckThree

theorem rows7_0 : ∀ E ∈ Ledger.rows7_0, LabelledThree E := by decide +kernel

theorem rows7_1 : ∀ E ∈ Ledger.rows7_1, LabelledThree E := by decide +kernel

theorem rows7_2 : ∀ E ∈ Ledger.rows7_2, LabelledThree E := by decide +kernel

theorem rows7_3 : ∀ E ∈ Ledger.rows7_3, LabelledThree E := by decide +kernel

theorem rows7_4 : ∀ E ∈ Ledger.rows7_4, LabelledThree E := by decide +kernel

theorem rows7_5 : ∀ E ∈ Ledger.rows7_5, LabelledThree E := by decide +kernel

end QED.FourLoop.CheckThree

end
