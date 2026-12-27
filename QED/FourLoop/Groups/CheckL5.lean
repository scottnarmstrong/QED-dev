/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.DecideL
public import QED.FourLoop.Roster.RosterRows812
public import QED.FourLoop.Roster.RosterRows813
public import QED.FourLoop.Roster.RosterRows814
public import QED.FourLoop.Roster.RosterRows815

/-!
# The labels of the rows `rows8_12` to `rows8_15` agree with the shapes of the groups IV(a) to IV(d)
-/

@[expose] public section

open QED.OrderNine.Campaign

namespace QED.FourLoop.CheckL

theorem rows8_12 : ∀ E ∈ Ledger.rows8_12, LabelledL E := by decide +kernel

theorem rows8_13 : ∀ E ∈ Ledger.rows8_13, LabelledL E := by decide +kernel

theorem rows8_14 : ∀ E ∈ Ledger.rows8_14, LabelledL E := by decide +kernel

theorem rows8_15 : ∀ E ∈ Ledger.rows8_15, LabelledL E := by decide +kernel

end QED.FourLoop.CheckL

end
