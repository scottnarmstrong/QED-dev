/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.MatrixReuse

/-! # Join checked readings of two right subtrees -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

/-- Checked readings of both branches give a checked reading of the fork. -/
theorem matchesFork {g : Grid} {b : Bound} {x y : NumTree} {u v : Tree}
    (left : x.Matches g b u) (right : y.Matches g b v) :
    (NumTree.fork x y).Matches g b (Tree.fork u v) :=
  Bool.and_eq_true_iff.mpr ⟨left, right⟩

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
