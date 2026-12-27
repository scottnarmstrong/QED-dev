/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LongRowsWord

/-!
# The matching for two other photons

The kernel compares the graphs of `graphThree`, each photon in turn as the longitudinal one, with
the places of a longitudinal photon in the graphs with two other photons (`match_two`, 275 words).
-/

public section

open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree.Ward.Long

/-- **The matching with two other photons.** -/
theorem match_two : ((cutList (List.ofFn graphThree)).map Dia.rename).Perm
    ((placeList 2).map Dia.rename) := by decide +kernel

/-- The conditions of the integrals for the 275 words. -/
theorem check_two : ∀ d ∈ cutList (List.ofFn graphThree), d.check = true := by decide +kernel

end QED.FourLoop.SetThree.Ward.Long

end
