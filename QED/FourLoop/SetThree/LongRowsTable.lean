/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LongRowsWord

/-!
# The matching for at most one other photon

The kernel compares the graphs of `vertLoop` and `graphTwo`, each photon in turn as the longitudinal
one, with the places of a longitudinal photon in the graphs with zero and one other photons
(`match_zero`, 1 word, and `match_one`, 17 words). It also checks the conditions of the integrals
for all factors with at most two photons (`check_*`).
-/

public section

open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree.Ward.Long

/-- **The matching without other photons.** -/
theorem match_zero : ((cutList [vertLoop]).map Dia.rename).Perm
    ((placeList 0).map Dia.rename) := by decide +kernel

/-- **The matching with one other photon.** -/
theorem match_one : ((cutList (List.ofFn graphTwo)).map Dia.rename).Perm
    ((placeList 1).map Dia.rename) := by decide +kernel

theorem check_vert : ∀ n ≤ 2, (∀ d ∈ vertLeave n, d.check = true) ∧
    (∀ d ∈ vertEnter n, d.check = true) ∧ (∀ d ∈ vertMoved n, d.check = true) ∧
      ∀ d ∈ vertBoth n, d.check = true := by decide +kernel

theorem check_self : ∀ n ≤ 2, (∀ d ∈ selfLeave n, d.check = true) ∧
    (∀ d ∈ selfEnter n, d.check = true) ∧ (∀ d ∈ selfMoved true n, d.check = true) ∧
      ∀ d ∈ selfMoved false n, d.check = true := by decide +kernel

theorem check_link : ∀ o, ∀ d ∈ link o, d.check = true := by decide +kernel

/-- The words of the irreducible graphs have counterterms of the electron line of level at most
`1`. -/
theorem plain_list : ∀ n ≤ 2, (∀ x ∈ vertList n, (atoms x).all Atom.plain = true) ∧
    ∀ x ∈ selfList n, (atoms x).all Atom.plain = true := by decide +kernel

theorem check_zero : ∀ d ∈ cutList [vertLoop], d.check = true := by decide +kernel

theorem check_one : ∀ d ∈ cutList (List.ofFn graphTwo), d.check = true := by decide +kernel

end QED.FourLoop.SetThree.Ward.Long

end
