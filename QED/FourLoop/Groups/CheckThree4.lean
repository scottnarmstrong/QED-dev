/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.DecideThree
public import QED.FourLoop.Roster.RosterRows806
public import QED.FourLoop.Roster.RosterRows807
public import QED.FourLoop.Roster.RosterRows808
public import QED.FourLoop.Roster.RosterRows809
public import QED.FourLoop.Roster.RosterRows810
public import QED.FourLoop.Roster.RosterRows811

/-!
# The labels of the rows `rows8_6` to `rows8_11` agree with the shape of III
-/

@[expose] public section

open QED.OrderNine.Campaign

namespace QED.FourLoop.CheckThree

theorem rows8_6 : ∀ E ∈ Ledger.rows8_6, LabelledThree E := by decide +kernel

theorem rows8_7 : ∀ E ∈ Ledger.rows8_7, LabelledThree E := by decide +kernel

theorem rows8_8 : ∀ E ∈ Ledger.rows8_8, LabelledThree E := by decide +kernel

theorem rows8_9 : ∀ E ∈ Ledger.rows8_9, LabelledThree E := by decide +kernel

theorem rows8_10 : ∀ E ∈ Ledger.rows8_10, LabelledThree E := by decide +kernel

theorem rows8_11 : ∀ E ∈ Ledger.rows8_11, LabelledThree E := by decide +kernel

end QED.FourLoop.CheckThree

end
