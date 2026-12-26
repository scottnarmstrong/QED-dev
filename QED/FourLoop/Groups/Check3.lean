/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Labelled
public import QED.FourLoop.Roster.RosterRows800
public import QED.FourLoop.Roster.RosterRows801
public import QED.FourLoop.Roster.RosterRows802
public import QED.FourLoop.Roster.RosterRows803
public import QED.FourLoop.Roster.RosterRows804
public import QED.FourLoop.Roster.RosterRows805

/-!
# The labels of the rows `rows8_0` to `rows8_5` agree with the shapes of the graphs
-/

@[expose] public section

open QED.OrderNine.Campaign

namespace QED.FourLoop.Check

theorem rows8_0 : ∀ E ∈ Ledger.rows8_0, Labelled E := by decide +kernel

theorem rows8_1 : ∀ E ∈ Ledger.rows8_1, Labelled E := by decide +kernel

theorem rows8_2 : ∀ E ∈ Ledger.rows8_2, Labelled E := by decide +kernel

theorem rows8_3 : ∀ E ∈ Ledger.rows8_3, Labelled E := by decide +kernel

theorem rows8_4 : ∀ E ∈ Ledger.rows8_4, Labelled E := by decide +kernel

theorem rows8_5 : ∀ E ∈ Ledger.rows8_5, Labelled E := by decide +kernel

end QED.FourLoop.Check

end
