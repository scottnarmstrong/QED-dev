/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.GradeCode

/-! # Subtrees of the proposed wide words -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage.Leg

/-- The left child of a branch, or the original leaf. -/
def firstChild {α : Type} : ITree α → ITree α
  | .node _ l _ => l
  | .leaf a => .leaf a

/-- The right child of a branch, or the original leaf. -/
def lastChild {α : Type} : ITree α → ITree α
  | .node _ _ r => r
  | .leaf a => .leaf a

end QED.FourLoop.GroupV.LegsGraded.Feed478
