/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Decide

/-!
# The property that is checked for each row of the generated table
-/

@[expose] public section

open QED.OrderNine.Campaign

namespace QED.FourLoop

/-- The label of the row is II(a) or II(c) exactly if the graph has this shape, and the graph does
not have the shape I(b). -/
def Labelled {N : ℕ} (E : Entry N) : Prop :=
  (IsSetIIa E.row.rep E.row.grad ↔ E.job = .IIa) ∧
    (IsSetIIc E.row.rep E.row.grad ↔ E.job = .IIc) ∧ ¬ IsSetIb E.row.rep E.row.grad

instance {N : ℕ} (E : Entry N) : Decidable (Labelled E) := by unfold Labelled; infer_instance

end QED.FourLoop

end
