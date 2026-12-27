/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.DecideD
public import QED.FourLoop.Roster.RosterRows812
public import QED.FourLoop.Roster.RosterRows813
public import QED.FourLoop.Roster.RosterRows814
public import QED.FourLoop.Roster.RosterRows815

/-!
# The labels of the rows `rows8_12` to `rows8_15` agree with the shape of I(d)
-/

@[expose] public section

open QED.OrderNine.Campaign

namespace QED.FourLoop.CheckD

theorem rows8_12 : ∀ E ∈ Ledger.rows8_12, LabelledD E := by decide +kernel

theorem rows8_13 : ∀ E ∈ Ledger.rows8_13, LabelledD E := by decide +kernel

theorem rows8_14 : ∀ E ∈ Ledger.rows8_14, LabelledD E := by decide +kernel

theorem rows8_15 : ∀ E ∈ Ledger.rows8_15, LabelledD E := by decide +kernel

end QED.FourLoop.CheckD

end
