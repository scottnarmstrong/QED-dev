/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.DecideThree
public import QED.FourLoop.Roster.RosterRows900
public import QED.FourLoop.Roster.RosterRows901
public import QED.FourLoop.Roster.RosterRows902
public import QED.FourLoop.Roster.RosterRows903
public import QED.FourLoop.Roster.RosterRows904
public import QED.FourLoop.Roster.RosterRows905

/-!
# The labels of the rows `rows9_0` to `rows9_5` agree with the shape of III
-/

@[expose] public section

open QED.OrderNine.Campaign

namespace QED.FourLoop.CheckThree

theorem rows9_0 : ∀ E ∈ Ledger.rows9_0, LabelledThree E := by decide +kernel

theorem rows9_1 : ∀ E ∈ Ledger.rows9_1, LabelledThree E := by decide +kernel

theorem rows9_2 : ∀ E ∈ Ledger.rows9_2, LabelledThree E := by decide +kernel

theorem rows9_3 : ∀ E ∈ Ledger.rows9_3, LabelledThree E := by decide +kernel

theorem rows9_4 : ∀ E ∈ Ledger.rows9_4, LabelledThree E := by decide +kernel

theorem rows9_5 : ∀ E ∈ Ledger.rows9_5, LabelledThree E := by decide +kernel

end QED.FourLoop.CheckThree

end
