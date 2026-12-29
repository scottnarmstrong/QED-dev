/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.PowerFast
public import QED.FourLoop.GroupV.OtherFive.EndRanks

/-!
# The check of a label with a numerator for the other five sets

* `labelOk`: the finite check of a label that gives the convergence of its integral on the mass
  shell;
* `fastOk`: a faster check with more data, and `labelOk_of_fast`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.FourLoop.Ends

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of one label. -/
def labelOk (l : ℕ × Lab) : Bool :=
  Nat.blt (l.1 / 16 ^ 14) 124 &&
    labOk (probAll.sec (l.1 / 16 ^ 14)) 4 (rankTable (hostOf (l.1 / 16 ^ 14))) l.1 l.2

/-- The faster check of one label. -/
def fastOk (l : (ℕ × Lab) × Flat) : Bool :=
  Nat.blt (l.1.1 / 16 ^ 14) 124 && labFast (probAll.sec (l.1.1 / 16 ^ 14)) 4
    (rankTable (hostOf (l.1.1 / 16 ^ 14))) l.1.1 l.1.2 l.2

/-- The fast check of a label gives the check of the label. -/
theorem labelOk_of_fast {l : (ℕ × Lab) × Flat} (h : fastOk l = true) : labelOk l.1 = true := by
  rw [fastOk, Bool.and_eq_true] at h
  rw [labelOk, Bool.and_eq_true]
  exact ⟨h.1, labOk_of_fast h.2⟩

end QED.FourLoop.GroupV.OtherFive

end
