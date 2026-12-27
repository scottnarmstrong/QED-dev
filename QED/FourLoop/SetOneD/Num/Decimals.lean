/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerAssembly
public import QED.FourLoop.SetOneD.Num.NumbersProof
public import QED.FourLoop.SetOneD.Num.RedCertificates
public import QED.FourLoop.SetOneD.Num.RedClosed
public import QED.FourLoop.SetOneD.Num.RedIndep
public import QED.FourLoop.SetOneD.Num.RedPoles
public import QED.FourLoop.SetOneD.Num.StartShiftMatch
public import QED.FourLoop.SetOneD.Num.StartSplit
public import QED.FourLoop.SetOneD.Num.StartWords
public import QED.FourLoop.SetOneD.Num.TableFinal
public import QED.FourLoop.SetOneD.Num.TableNone
public import QED.FourLoop.SetOneD.Num.TableSeries
public import QED.FourLoop.SetOneD.Num.WordAll
public import QED.FourLoop.SetOneD.Num.WordNone
public import QED.FourLoop.SetOneD.Num.WordOne

/-!
# The decimals of group I(d)

`coefficientId_near`: the coefficient of group I(d) is the sum of two rational numbers up to
`10 ^ (-60) + 10 ^ (-80)`.

The hypotheses of `decimals_of_words` are theorems: the tables at `d = 4` (`tablesLimit`,
`seriesLimit`, `insertionsAtFour`), the subtraction terms (`subtraction_int`,
`factorLimit_rhoInt`), the loops with two photons, with one photon and without photon
(`wordTwo_all`, `wordOne`, `wordNone`), the reduction to the masters (`certificates`), the closed
system (`firstRow`, `closed`, `masterPoles`, `smallRest`, `matrixLimit`, `independent`), the start
values (`startValues_of_limits`) and the numbers (`numbers`, `splitPart`).
-/

@[expose] public section

open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

/-- The integral for the limit system. -/
def firstPart : ℚ :=
  74649637098952336904808960235473495049490528076803276545282655031989941054 / 10 ^ 75

/-- The part with the finite part of the mass counterterm. -/
def secondPart : ℚ :=
  -0.0251364345394261017943367255842686433390365571713195225582600418347245520691312477466266

theorem parts_eq : ((firstPart + secondPart : ℚ) : ℝ) = Infinity.value + splitValue := by
  rw [Rat.cast_add]
  congr 1
  rw [secondPart, splitValue]
  norm_num

/-- **The coefficient of group I(d)**, with an error of at most `10 ^ (-60) + 10 ^ (-80)`. -/
theorem coefficientId_near :
    |coefficientId - (firstPart + secondPart : ℚ)| ≤ 1 / 10 ^ 60 + 1 / 10 ^ 80 := by
  obtain ⟨u, hu⟩ := seriesLimit
  rw [parts_eq]
  exact decimals_of_words insertionsAtFour tablesLimit hu Inner.subtraction_int
    factorLimit_rhoInt wordTwo_all wordOne wordNone (List.forall_mem_nil _)
    (List.forall_mem_nil _) (Red.certificates _ _ _ _ _ _) (Red.firstRow _ _) (Red.closed _ _)
    (Red.masterPoles _ _) Red.smallRest (Red.matrixLimit _ _) (Red.independent _ _)
    (startValues_of_limits hu Inner.subtraction_int) (numbers _ _) (splitPart insertionsAtFour)

end

end QED.FourLoop.QuenchedLoop.Num
