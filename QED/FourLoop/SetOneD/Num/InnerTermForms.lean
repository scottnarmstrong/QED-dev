/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerTerms
import QED.FourLoop.SetOneD.Num.InnerTerms001122
import QED.FourLoop.SetOneD.Num.InnerTerms001212
import QED.FourLoop.SetOneD.Num.InnerTerms001221
import QED.FourLoop.SetOneD.Num.InnerTerms010122
import QED.FourLoop.SetOneD.Num.InnerTerms010212
import QED.FourLoop.SetOneD.Num.InnerTerms011022
import QED.FourLoop.SetOneD.Num.InnerTerms012012
import QED.FourLoop.SetOneD.Num.InnerTerms012021
import Mathlib.Tactic.FinCases

/-!
# All subtraction terms of the eight tables in the dimension `d`

`termForms`: the 33 subtraction terms are weights times loops, collected from the files of the eight
tables.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.Inner

/-- **The subtraction terms of the eight tables are weights times loops**, for `d > 0`. -/
theorem termForms {d : ℝ} (hd : 0 < d) : TermForms d := by
  intro i k h
  fin_cases i
  · match k, h with
    | 0, _ => exact W001122.term1 hd
    | 1, _ => exact W001122.term2 hd
    | 2, _ => exact W001122.term3 hd
    | k + 3, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 k))
  · match k, h with
    | 0, _ => exact W001212.term1 hd
    | 1, _ => exact W001212.term2 hd
    | 2, _ => exact W001212.term3 hd
    | 3, _ => exact W001212.term4 hd
    | 4, _ => exact W001212.term5 hd
    | k + 5, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 k))
  · match k, h with
    | 0, _ => exact W001221.term1 hd
    | 1, _ => exact W001221.term2 hd
    | 2, _ => exact W001221.term3 hd
    | k + 3, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 k))
  · match k, h with
    | 0, _ => exact W010122.term1 hd
    | 1, _ => exact W010122.term2 hd
    | 2, _ => exact W010122.term3 hd
    | 3, _ => exact W010122.term4 hd
    | 4, _ => exact W010122.term5 hd
    | k + 5, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 k))
  · match k, h with
    | 0, _ => exact W010212.term1 hd
    | 1, _ => exact W010212.term2 hd
    | 2, _ => exact W010212.term3 hd
    | 3, _ => exact W010212.term4 hd
    | 4, _ => exact W010212.term5 hd
    | k + 5, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 k))
  · match k, h with
    | 0, _ => exact W011022.term1 hd
    | 1, _ => exact W011022.term2 hd
    | 2, _ => exact W011022.term3 hd
    | k + 3, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 k))
  · match k, h with
    | 0, _ => exact W012012.term1 hd
    | 1, _ => exact W012012.term2 hd
    | k + 2, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 k))
  · match k, h with
    | 0, _ => exact W012021.term1 hd
    | 1, _ => exact W012021.term2 hd
    | 2, _ => exact W012021.term3 hd
    | 3, _ => exact W012021.term4 hd
    | 4, _ => exact W012021.term5 hd
    | 5, _ => exact W012021.term6 hd
    | 6, _ => exact W012021.term7 hd
    | k + 7, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 7 k))

end QED.FourLoop.QuenchedLoop.Num.Inner
end
