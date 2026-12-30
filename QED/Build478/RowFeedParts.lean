/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RowEngine

/-! # Exact lower value premises for a list of row parts -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.RowGen

open FastC (Strip)

noncomputable section

/-- Each strip's source records have their exact values. -/
def allKnown (A : Bank) : List Strip → Prop
  | [] => True
  | s :: ss => requires A s ∧ allKnown A ss

def partsFromValues (A : Bank) (ss : List Strip) (ps : List Part) : Prop :=
  allKnown A ss → partsOK A ps

/-- There are no part validity obligations for an empty list. -/
theorem fromNoValues (A : Bank) : allKnown A [] → partsOK A [] :=
  fun _ => noParts A

/-- Validity of the new part follows from the exact values of its strip. -/
theorem fromKnownValues (A : Bank) (p : Part) (ps : List Part) (s : Strip) (ss : List Strip)
    (hp : hasPart A s p) (hs : allKnown A ss → partsOK A ps) :
    allKnown A (s :: ss) → partsOK A (p :: ps) :=
  fun h => addPart A p ps (hp h.1) (hs h.2)

/-- A part with proved validity adds no exact source value premise. -/
theorem fromProvedValues (A : Bank) (p : Part) (ps : List Part) (ss : List Strip)
    (hp : partOK A p) (hs : allKnown A ss → partsOK A ps) :
    allKnown A ss → partsOK A (p :: ps) :=
  fun h => addPart A p ps hp (hs h)

end

end QED.FourLoop.GroupV.Path.FormC.Trace.RowGen

end
