/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.LegParts

/-! # Changing one packed digit -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage.Leg

/-- Change the word of the multiplier at one position by the indicated signed amount. -/
def alterPackedWord (j amount : ℕ) (negative : Bool) : ITree (Fn ℕ) → ITree (Fn ℕ)
  | .leaf v => .leaf {v with u := if negative then v.u - amount else v.u + amount}
  | .node k l r => if j < k then .node k (alterPackedWord j amount negative l) r
    else .node k l (alterPackedWord j amount negative r)

/-- Change one multiplier word by an amount shifted to the specified bit position. -/
def alterLegDigit (j offset amount : ℕ) (negative : Bool) (L : LegData) : LegData :=
  {L with U := alterPackedWord j (Nat.shiftLeft amount offset) negative L.U}

end QED.FourLoop.GroupV.LegsGraded.Feed478
