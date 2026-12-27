/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Word001122
public import QED.FourLoop.SetOneD.Num.Word001212
public import QED.FourLoop.SetOneD.Num.Word001221
public import QED.FourLoop.SetOneD.Num.Word010122
public import QED.FourLoop.SetOneD.Num.Word010212
public import QED.FourLoop.SetOneD.Num.Word011022
public import QED.FourLoop.SetOneD.Num.Word012012
public import QED.FourLoop.SetOneD.Num.Word012021

/-!
# All words with two photons as combinations of values

`wordTwo_all`: for each of the eight classes of words with two photons, `s` times the integral of
term 0 of the table, divided by the factors `loopGamma`, is the explicit combination `wordCombs i`
of values of labels at the momentum `s` and at rest.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num

/-- The combinations for the eight words with two photons, in the order of `classTable`. -/
noncomputable def wordCombs : Fin 8 → Comb :=
  ![W001122.wordData.comb, W001212.wordData.comb, W001221.wordData.comb, W010122.wordData.comb,
    W010212.wordData.comb, W011022.wordData.comb, W012012.wordData.comb, W012021.wordData.comb]

/-- **Term 0 of all words with two photons as a combination of values.** -/
theorem wordTwo_all (i : Fin 8) : WordTwo i (wordCombs i) := by
  fin_cases i
  exacts [W001122.wordTwo, W001212.wordTwo, W001221.wordTwo, W010122.wordTwo, W010212.wordTwo,
    W011022.wordTwo, W012012.wordTwo, W012021.wordTwo]

end QED.FourLoop.QuenchedLoop.Num
end
