/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowDeriv
public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.EndInf

/-!
# The further rows that are derivatives at infinity
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem inf_deg : furtherDeg infRows 27 = true := by
  decide +kernel

theorem inf_der1 : withCols 1 cs (fun S =>
    derivTest S N infRow0 infRow1 infDer1.1 infDer1.2) = true := by
  decide +kernel

theorem inf_der2 : withCols 1 cs (fun S =>
    derivTest S N infRow1 infRow2 infDer2.1 infDer2.2) = true := by
  decide +kernel

theorem inf_der3 : withCols 1 cs (fun S =>
    derivTest S N infRow2 infRow3 infDer3.1 infDer3.2) = true := by
  decide +kernel

theorem inf_der4 : withCols 1 cs (fun S =>
    derivTest S N infRow3 infRow4 infDer4.1 infDer4.2) = true := by
  decide +kernel

theorem inf_der5 : withCols 1 cs (fun S =>
    derivTest S N infRow4 infRow5 infDer5.1 infDer5.2) = true := by
  decide +kernel

theorem inf_der6 : withCols 1 cs (fun S =>
    derivTest S N infRow5 infRow6 infDer6.1 infDer6.2) = true := by
  decide +kernel

theorem inf_der7 : withCols 1 cs (fun S =>
    derivTest S N infRow6 infRow7 infDer7.1 infDer7.2) = true := by
  decide +kernel

theorem inf_der9 : withCols 1 cs (fun S =>
    derivTest S N infRow8 infRow9 infDer9.1 infDer9.2) = true := by
  decide +kernel

theorem inf_der11 : withCols 1 cs (fun S =>
    derivTest S N infRow10 infRow11 infDer11.1 infDer11.2) = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
