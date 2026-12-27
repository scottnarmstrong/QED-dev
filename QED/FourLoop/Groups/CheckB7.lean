/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.DecideB
public import QED.FourLoop.Roster.RosterRows906
public import QED.FourLoop.Roster.RosterRows907
public import QED.FourLoop.Roster.RosterRows908
public import QED.FourLoop.Roster.RosterRows909
public import QED.FourLoop.Roster.RosterRows910

/-!
# The labels of the rows `rows9_6` to `rows9_10` agree with the shape of II(b)
-/

@[expose] public section

open QED.OrderNine.Campaign

namespace QED.FourLoop.CheckB

theorem rows9_6 : ∀ E ∈ Ledger.rows9_6, LabelledB E := by decide +kernel

theorem rows9_7 : ∀ E ∈ Ledger.rows9_7, LabelledB E := by decide +kernel

theorem rows9_8 : ∀ E ∈ Ledger.rows9_8, LabelledB E := by decide +kernel

theorem rows9_9 : ∀ E ∈ Ledger.rows9_9, LabelledB E := by decide +kernel

theorem rows9_10 : ∀ E ∈ Ledger.rows9_10, LabelledB E := by decide +kernel

end QED.FourLoop.CheckB

end
