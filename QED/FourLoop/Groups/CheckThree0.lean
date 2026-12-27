/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.DecideThree
public import QED.FourLoop.Roster.RosterRows400
public import QED.FourLoop.Roster.RosterRows500
public import QED.FourLoop.Roster.RosterRows501
public import QED.FourLoop.Roster.RosterRows600
public import QED.FourLoop.Roster.RosterRows601
public import QED.FourLoop.Roster.RosterRows602
public import QED.FourLoop.Roster.RosterRows603
public import QED.FourLoop.Roster.RosterRows604
public import QED.FourLoop.Roster.RosterRows605

/-!
# The labels of the rows `rows4_0` to `rows6_5` agree with the shape of III
-/

@[expose] public section

open QED.OrderNine.Campaign

namespace QED.FourLoop.CheckThree

theorem rows4_0 : ∀ E ∈ Ledger.rows4_0, LabelledThree E := by decide +kernel

theorem rows5_0 : ∀ E ∈ Ledger.rows5_0, LabelledThree E := by decide +kernel

theorem rows5_1 : ∀ E ∈ Ledger.rows5_1, LabelledThree E := by decide +kernel

theorem rows6_0 : ∀ E ∈ Ledger.rows6_0, LabelledThree E := by decide +kernel

theorem rows6_1 : ∀ E ∈ Ledger.rows6_1, LabelledThree E := by decide +kernel

theorem rows6_2 : ∀ E ∈ Ledger.rows6_2, LabelledThree E := by decide +kernel

theorem rows6_3 : ∀ E ∈ Ledger.rows6_3, LabelledThree E := by decide +kernel

theorem rows6_4 : ∀ E ∈ Ledger.rows6_4, LabelledThree E := by decide +kernel

theorem rows6_5 : ∀ E ∈ Ledger.rows6_5, LabelledThree E := by decide +kernel

end QED.FourLoop.CheckThree

end
