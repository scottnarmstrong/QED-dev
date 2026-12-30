/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.BatchTest

/-!
# A single traversal of a stored label and its values

Require strictly increasing group numbers in the two lists and test each matched
pair as a singleton. This also checks that the two lists end together.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FastB
open QED.Algebra.RatCert.Replay
noncomputable section

/-- Test a single group with a single entry in the list of magnitudes. -/
def singleton (F : Nat → Factor) (P : Nat → PackParams) (V : StoredValue)
    (g h : Nat) (s : Bool) (v : Nat) (c : DigitClass) (p n : StoredLanes) : Bool :=
  checkStoredInGroup F P g ⟨⟨0, 0, .c g h s v .z⟩, V, .c g c p n .z⟩

/-- Test the pairs of increasing group numbers, starting at or above the lower bound. -/
def matchGroups (F : Nat → Factor) (P : Nat → PackParams) (V : StoredValue)
    (l : StoredGroups) : GroupValues → Nat → Bool :=
  StoredGroups.rec (motive := fun _ => GroupValues → Nat → Bool)
    (fun xs _ => GroupValues.rec true (fun _ _ _ _ _ _ => false) xs)
    (fun g c p n _ ih xs lo =>
      GroupValues.rec false (fun j h s v t _ =>
        lazyAnd (Nat.ble lo g) (lazyAnd (Nat.beq j g)
          (lazyAnd (singleton F P V g h s v c p n) (ih t (Nat.succ g))))) xs) l

/-- The group lists of the stored value and the label agree and each pair passes its test. -/
def storedOnce (F : Nat → Factor) (P : Nat → PackParams) (s : StoredLabel) : Bool :=
  StoredLabel.rec (fun L V l =>
    Label.rec (fun _ _ xs => matchGroups F P V l xs (nat_lit 0)) L) s

end
end QED.FourLoop.GroupV.Path.FastB
end
