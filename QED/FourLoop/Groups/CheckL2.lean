/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.DecideL
public import QED.FourLoop.Roster.RosterRows706
public import QED.FourLoop.Roster.RosterRows707
public import QED.FourLoop.Roster.RosterRows708
public import QED.FourLoop.Roster.RosterRows709

/-!
# The labels of the rows `rows7_6` to `rows7_9` agree with the shapes of the groups IV(a) to IV(d)
-/

@[expose] public section

open QED.OrderNine.Campaign

namespace QED.FourLoop.CheckL

theorem rows7_6 : ∀ E ∈ Ledger.rows7_6, LabelledL E := by decide +kernel

theorem rows7_7 : ∀ E ∈ Ledger.rows7_7, LabelledL E := by decide +kernel

theorem rows7_8 : ∀ E ∈ Ledger.rows7_8, LabelledL E := by decide +kernel

theorem rows7_9 : ∀ E ∈ Ledger.rows7_9, LabelledL E := by decide +kernel

end QED.FourLoop.CheckL

end
