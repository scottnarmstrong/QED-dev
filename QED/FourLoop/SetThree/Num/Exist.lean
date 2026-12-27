/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.ExistA
public import QED.FourLoop.SetThree.Num.ExistB
public import QED.FourLoop.SetThree.Num.ExistC
public import QED.FourLoop.SetThree.Num.ExistD
public import QED.FourLoop.SetThree.Num.ExistG
public import QED.FourLoop.SetThree.Num.ExistH
public import QED.FourLoop.SetThree.Num.ExistI
public import QED.FourLoop.SetThree.Num.ExistJ
public import QED.FourLoop.SetThree.Num.ExistCt

/-!
# Every label of the list of sectors has a value

The 31 sectors of `prob` together: common families of integrals for all positive values of the
parameter (`fams`), and the hypothesis `Prob.Good` of the checkers for every positive dimension that
is not rational and every positive value of the parameter (`good`).
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-- Every sector has common families for all positive values of the parameter. -/
theorem fams : ∀ k < 31, prob.Fams k := by
  intro k hk
  interval_cases k
  · exact famsOn0.fams
  · exact famsOn1.fams
  · exact famsOn2.fams
  · exact famsOn3.fams
  · exact famsOn4.fams
  · exact famsOn5.fams
  · exact famsOn6.fams
  · exact famsOn7.fams
  · exact famsOn8.fams
  · exact famsOn9.fams
  · exact famsOn10.fams
  · exact famsOn11.fams
  · exact famsOn12.fams
  · exact famsOn13.fams
  · exact famsOn14.fams
  · exact famsOn15.fams
  · exact famsOn16.fams
  · exact famsOn17.fams
  · exact famsOn18.fams
  · exact famsOn19.fams
  · exact famsOn20.fams
  · exact famsOn21.fams
  · exact famsOn22.fams
  · exact famsOn23.fams
  · exact famsOn24.fams
  · exact famsOn25.fams
  · exact famsOn26.fams
  · exact famsOn27.fams
  · exact famsOn28.fams
  · exact famsOn29.fams
  · exact famsOn30.fams

/-- **Every label has a value** for positive dimensions which are not rational. -/
theorem good {d t : ℝ} (hd : 0 < d) (hd' : Irr d) (ht : 0 < t) : prob.Good d t where
  pos := hd
  irr := hd'
  nonneg := ht.le
  le := prob_le
  fine k hk := (fams k hk).fine hd' ht

end QED.FourLoop.SetThree.Num
