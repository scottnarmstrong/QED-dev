/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.List.GetD

/-! # Joining consecutive lookup proofs for a list of columns -/

public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478.RowBinding

/-- Adjacent indexed lists can be checked separately and joined in order. -/
theorem joinMappedRanges {α : Type} {get : ℕ → α} {start m n : ℕ}
    {left right : List α} (hL : (List.range' start m).map get = left)
    (hR : (List.range' (start + m) n).map get = right) :
    (List.range' start (m + n)).map get = left ++ right := by
  rw [← hL, ← hR, ← List.map_append, List.range'_append_1]

end QED.FourLoop.GroupV.LegsGraded.Feed478.RowBinding
