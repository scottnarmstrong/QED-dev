/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartWordRow
public import QED.FourLoop.SetOneD.Num.StartOneRest
public import QED.FourLoop.SetOneD.Num.Word001122
public import QED.FourLoop.SetOneD.Num.Red.Red001122
public import QED.FourLoop.SetOneD.Num.Word001212
public import QED.FourLoop.SetOneD.Num.Red.Red001212
public import QED.FourLoop.SetOneD.Num.Word001221
public import QED.FourLoop.SetOneD.Num.Red.Red001221
public import QED.FourLoop.SetOneD.Num.Word010122
public import QED.FourLoop.SetOneD.Num.Red.Red010122
public import QED.FourLoop.SetOneD.Num.Word010212
public import QED.FourLoop.SetOneD.Num.Red.Red010212
public import QED.FourLoop.SetOneD.Num.Word011022
public import QED.FourLoop.SetOneD.Num.Red.Red011022
public import QED.FourLoop.SetOneD.Num.Word012012
public import QED.FourLoop.SetOneD.Num.Red.Red012012
public import QED.FourLoop.SetOneD.Num.Word012021
public import QED.FourLoop.SetOneD.Num.Red.Red012021
import QED.FourLoop.SetOneD.Num.RestValues
import QED.FourLoop.SetOneD.Num.StartOneRow
import Mathlib.Tactic.FinCases

/-!
# The loops with two photons in terms of the masters

`wordEquationAll`: the sum of the loops with two photons satisfies `WordEquationAll`, from the
reductions of the eight words and one kernel check of their sum. `wordEquation` is the statement
near `s = 0`. `startValues_of_limits`: with it the four relations of `startValues_of_masters` are
proved, and the start values depend only on the two limits in the hypotheses.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num

open Red

/-- The data of the eight words. -/
def wordDatas : Fin 8 → WordData := ![W001122.wordData, W001212.wordData, W001221.wordData,
  W010122.wordData, W010212.wordData, W011022.wordData, W012012.wordData, W012021.wordData]

/-- The reductions of the eight words, with factored denominators. -/
def redWords : Fin 8 → RedWord := ![⟨W001122.redQ, -32, [2, 2, 1, 1, 2, 0, 2, 1, 0, 0, 1],
    W001122.redE⟩,
  ⟨W001212.redQ, 192, [2, 3, 0, 1, 3, 0, 2, 2, 0, 0, 1],
    W001212.redE⟩,
  ⟨W001221.redQ, 16, [2, 2, 0, 0, 2, 0, 2, 1, 0, 0, 1],
    W001221.redE⟩,
  ⟨W010122.redQ, -32, [2, 3, 1, 0, 3, 0, 2, 1, 0, 0, 1],
    W010122.redE⟩,
  ⟨W010212.redQ, 96, [2, 3, 0, 2, 3, 0, 2, 1, 0, 0, 1, 0, 1],
    W010212.redE⟩,
  ⟨W011022.redQ, 16, [2, 2, 0, 1, 3, 0, 2],
    W011022.redE⟩,
  ⟨W012012.redQ, 3072, [4, 3, 0, 2, 3, 0, 3, 1, 0, 1, 2, 0, 1, 0, 0, 0, 2, 1, 1],
    W012012.redE⟩,
  ⟨W012021.redQ, 32, [3, 2, 1, 2, 2, 0, 2, 0, 0, 0, 1, 0, 1],
    W012021.redE⟩]

/-- The packed labels in the sum of the words. -/
def wordTree : T := .nd 1058280011639 (.nd 439804659575 (.nd 164926748535 (.nd 96207271815 (.nd
  96207271799 (.nd 27487790967 (.lf 27487790967 0 0) (.lf 96207271799 0 0)) (.lf 96207271815 0 0))
  (.nd 96207275895 (.lf 96207275895 0 0) (.lf 164926748535 0 0))) (.nd 371085178743 (.nd
  233646229367 (.nd 233646225271 (.lf 233646225271 0 0) (.lf 233646229367 0 0)) (.lf 371085178743
  0 0)) (.nd 439804655479 (.lf 439804655479 0 0) (.lf 439804659575 0 0)))) (.nd 645963155319 (.nd
  577243674487 (.nd 508524132215 (.nd 439804663671 (.lf 439804663671 0 0) (.lf 508524132215 0 0))
  (.lf 577243674487 0 0)) (.nd 645963151223 (.lf 645963151223 0 0) (.lf 645963155319 0 0))) (.nd
  852121581431 (.nd 645963216759 (.lf 645963216759 0 0) (.lf 852121581431 0 0)) (.nd 852121646967
  (.lf 852121646967 0 0) (.lf 1058280011639 0 0))))) (.nd 2020353734519 (.nd 1676756350839 (.nd
  1333157918583 (.nd 1264438441847 (.nd 1058280077175 (.lf 1058280077175 0 0) (.lf 1264438441847 0
  0)) (.lf 1333157918583 0 0)) (.nd 1401878443895 (.lf 1401878443895 0 0) (.lf 1676756350839 0
  0))) (.nd 1745475831671 (.nd 1745475827575 (.lf 1745475827575 0 0) (.lf 1745475831671 0 0)) (.nd
  1745476876151 (.lf 1745476876151 0 0) (.lf 2020353734519 0 0)))) (.nd 2432687372151 (.nd
  2226513213303 (.nd 2226512164727 (.nd 2020354783095 (.lf 2020354783095 0 0) (.lf 2226512164727 0
  0)) (.lf 2226513213303 0 0)) (.nd 2295231641463 (.lf 2295231641463 0 0) (.lf 2432687372151 0
  0))) (.nd 2703001876343 (.nd 2432704149367 (.lf 2432704149367 0 0) (.lf 2703001876343 0 0)) (.nd
  2982711621495 (.lf 2982711621495 0 0) (.lf 2982980056951 0 0)))))

theorem redWords_ok : wordsK 260 64 wordTree 3072
    [4, 3, 1, 2, 3, 0, 3, 2, 0, 1, 2, 0, 1, 0, 0, 0, 2, 1, 1] redWords = true := by decide +kernel

theorem wordDatas_two : ∀ i, WordTwo i (wordDatas i).comb := by
  intro i
  fin_cases i
  · exact W001122.wordTwo
  · exact W001212.wordTwo
  · exact W001221.wordTwo
  · exact W010122.wordTwo
  · exact W010212.wordTwo
  · exact W011022.wordTwo
  · exact W012012.wordTwo
  · exact W012021.wordTwo

theorem redWords_reduced : ∀ i, TopReduced (wordDatas i) (redWords i).q (redWords i).E := by
  intro i
  fin_cases i
  · exact fun _ hd _ hs => W001122.reduction hd hs
  · exact fun _ hd _ hs => W001212.reduction hd hs
  · exact fun _ hd _ hs => W001221.reduction hd hs
  · exact fun _ hd _ hs => W010122.reduction hd hs
  · exact fun _ hd _ hs => W010212.reduction hd hs
  · exact fun _ hd _ hs => W011022.reduction hd hs
  · exact fun _ hd _ hs => W012012.reduction hd hs
  · exact fun _ hd _ hs => W012021.reduction hd hs

/-- **The sum of the loops with two photons** in terms of the masters, for all `s > 0`. -/
theorem wordEquationAll : WordEquationAll :=
  wordEquationAll_of wordDatas_two redWords_reduced redWords_ok

theorem wordEquation : WordEquation := wordEquationAll.near

/-- **The start values** follow from the limit of the power series and from the relation between the
subtraction terms and the function `rhoInt`. -/
theorem startValues_of_limits {u : ℕ → ℝ} (hS : SeriesLimit oneTableD u)
    (hI : Subtraction oneTableD Inner.rhoInt) : StartValues shiftFinite u startTable :=
  startValues_of_masters hS hI masterEquations masterValues wordEquation oneEquation

end QED.FourLoop.QuenchedLoop.Num

end
