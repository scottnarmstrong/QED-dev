/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.DecideD
public import QED.FourLoop.Roster.RosterRows800
public import QED.FourLoop.Roster.RosterRows801
public import QED.FourLoop.Roster.RosterRows802
public import QED.FourLoop.Roster.RosterRows803
public import QED.FourLoop.Roster.RosterRows804
public import QED.FourLoop.Roster.RosterRows805

/-!
# The labels of the rows `rows8_0` to `rows8_5` agree with the shape of I(d)
-/

@[expose] public section

open QED.OrderNine.Campaign

namespace QED.FourLoop.CheckD

theorem rows8_0 : ∀ E ∈ Ledger.rows8_0, LabelledD E := by decide +kernel

theorem rows8_1 : ∀ E ∈ Ledger.rows8_1, LabelledD E := by decide +kernel

theorem rows8_2 : ∀ E ∈ Ledger.rows8_2, LabelledD E := by decide +kernel

theorem rows8_3 : ∀ E ∈ Ledger.rows8_3, LabelledD E := by decide +kernel

theorem rows8_4 : ∀ E ∈ Ledger.rows8_4, LabelledD E := by decide +kernel

theorem rows8_5 : ∀ E ∈ Ledger.rows8_5, LabelledD E := by decide +kernel

end QED.FourLoop.CheckD

end
