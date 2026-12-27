/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.DecideL
public import QED.FourLoop.Roster.RosterRows806
public import QED.FourLoop.Roster.RosterRows807
public import QED.FourLoop.Roster.RosterRows808
public import QED.FourLoop.Roster.RosterRows809
public import QED.FourLoop.Roster.RosterRows810
public import QED.FourLoop.Roster.RosterRows811

/-!
# The labels of the rows `rows8_6` to `rows8_11` agree with the shapes of the groups IV(a) to IV(d)
-/

@[expose] public section

open QED.OrderNine.Campaign

namespace QED.FourLoop.CheckL

theorem rows8_6 : ∀ E ∈ Ledger.rows8_6, LabelledL E := by decide +kernel

theorem rows8_7 : ∀ E ∈ Ledger.rows8_7, LabelledL E := by decide +kernel

theorem rows8_8 : ∀ E ∈ Ledger.rows8_8, LabelledL E := by decide +kernel

theorem rows8_9 : ∀ E ∈ Ledger.rows8_9, LabelledL E := by decide +kernel

theorem rows8_10 : ∀ E ∈ Ledger.rows8_10, LabelledL E := by decide +kernel

theorem rows8_11 : ∀ E ∈ Ledger.rows8_11, LabelledL E := by decide +kernel

end QED.FourLoop.CheckL

end
