/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRSound

/-!
# Joining checks on the parts of a list

`addList` defines a long list as the join of its parts; `all_app` joins the checks on the parts.
-/

public section

namespace QED.ThreeLoopE.ThmR

/-- A check on the join of two lists. -/
theorem all_app {α : Type} {f : α → Bool} {a b : List α} (ha : a.all f = true)
    (hb : b.all f = true) : (a.append b).all f = true := by
  rw [← ha, List.append_eq, List.all_append, ha, hb]
  rfl

end QED.ThreeLoopE.ThmR
