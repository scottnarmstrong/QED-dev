/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerTerms
import QED.FourLoop.SetOneD.InnerTerms001122
import QED.FourLoop.SetOneD.InnerTerms001212
import QED.FourLoop.SetOneD.InnerTerms001221
import QED.FourLoop.SetOneD.InnerTerms010122
import QED.FourLoop.SetOneD.InnerTerms010212
import QED.FourLoop.SetOneD.InnerTerms011022
import QED.FourLoop.SetOneD.InnerTerms012012
import QED.FourLoop.SetOneD.InnerTerms012021
import Mathlib.Tactic.FinCases

/-!
# All subtraction terms of the eight tables

`termForms`: the 33 subtraction terms are weights times loops, collected from the files of the eight
tables.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Electron

/-- **The subtraction terms of the eight tables are weights times loops.** -/
theorem termForms : TermForms := by
  intro i k h
  fin_cases i
  · match k, h with
    | 0, _ => exact W001122.term1
    | 1, _ => exact W001122.term2
    | 2, _ => exact W001122.term3
    | k + 3, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 k))
  · match k, h with
    | 0, _ => exact W001212.term1
    | 1, _ => exact W001212.term2
    | 2, _ => exact W001212.term3
    | 3, _ => exact W001212.term4
    | 4, _ => exact W001212.term5
    | k + 5, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 k))
  · match k, h with
    | 0, _ => exact W001221.term1
    | 1, _ => exact W001221.term2
    | 2, _ => exact W001221.term3
    | k + 3, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 k))
  · match k, h with
    | 0, _ => exact W010122.term1
    | 1, _ => exact W010122.term2
    | 2, _ => exact W010122.term3
    | 3, _ => exact W010122.term4
    | 4, _ => exact W010122.term5
    | k + 5, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 k))
  · match k, h with
    | 0, _ => exact W010212.term1
    | 1, _ => exact W010212.term2
    | 2, _ => exact W010212.term3
    | 3, _ => exact W010212.term4
    | 4, _ => exact W010212.term5
    | k + 5, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 k))
  · match k, h with
    | 0, _ => exact W011022.term1
    | 1, _ => exact W011022.term2
    | 2, _ => exact W011022.term3
    | k + 3, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 k))
  · match k, h with
    | 0, _ => exact W012012.term1
    | 1, _ => exact W012012.term2
    | k + 2, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 k))
  · match k, h with
    | 0, _ => exact W012021.term1
    | 1, _ => exact W012021.term2
    | 2, _ => exact W012021.term3
    | 3, _ => exact W012021.term4
    | 4, _ => exact W012021.term5
    | 5, _ => exact W012021.term6
    | 6, _ => exact W012021.term7
    | k + 7, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 7 k))

end QED.FourLoop.QuenchedLoop.Electron
end
