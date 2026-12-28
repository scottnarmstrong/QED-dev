/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowDeriv
public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.EndZero

/-!
# The further rows that are derivatives at `0`
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

theorem zero_deg : furtherDeg zeroRows 7 = true := by
  decide +kernel

theorem zero_der1 : withCols 1 cs (fun S =>
    derivTest S N zeroRow0 zeroRow1 zeroDer1.1 zeroDer1.2) = true := by
  decide +kernel

theorem zero_der3 : withCols 1 cs (fun S =>
    derivTest S N zeroRow2 zeroRow3 zeroDer3.1 zeroDer3.2) = true := by
  decide +kernel

theorem zero_der5 : withCols 1 cs (fun S =>
    derivTest S N zeroRow4 zeroRow5 zeroDer5.1 zeroDer5.2) = true := by
  decide +kernel

theorem zero_der7 : withCols 1 cs (fun S =>
    derivTest S N zeroRow6 zeroRow7 zeroDer7.1 zeroDer7.2) = true := by
  decide +kernel

theorem zero_der9 : withCols 1 cs (fun S =>
    derivTest S N zeroRow8 zeroRow9 zeroDer9.1 zeroDer9.2) = true := by
  decide +kernel

theorem zero_der11 : withCols 1 cs (fun S =>
    derivTest S N zeroRow10 zeroRow11 zeroDer11.1 zeroDer11.2) = true := by
  decide +kernel

theorem zero_der13 : withCols 1 cs (fun S =>
    derivTest S N zeroRow12 zeroRow13 zeroDer13.1 zeroDer13.2) = true := by
  decide +kernel

theorem zero_der15 : withCols 1 cs (fun S =>
    derivTest S N zeroRow14 zeroRow15 zeroDer15.1 zeroDer15.2) = true := by
  decide +kernel

theorem zero_der17 : withCols 1 cs (fun S =>
    derivTest S N zeroRow16 zeroRow17 zeroDer17.1 zeroDer17.2) = true := by
  decide +kernel

theorem zero_der19 : withCols 1 cs (fun S =>
    derivTest S N zeroRow18 zeroRow19 zeroDer19.1 zeroDer19.2) = true := by
  decide +kernel

theorem zero_der21 : withCols 1 cs (fun S =>
    derivTest S N zeroRow20 zeroRow21 zeroDer21.1 zeroDer21.2) = true := by
  decide +kernel

theorem zero_der23 : withCols 1 cs (fun S =>
    derivTest S N zeroRow22 zeroRow23 zeroDer23.1 zeroDer23.2) = true := by
  decide +kernel

theorem zero_der25 : withCols 1 cs (fun S =>
    derivTest S N zeroRow24 zeroRow25 zeroDer25.1 zeroDer25.2) = true := by
  decide +kernel

theorem zero_der27 : withCols 1 cs (fun S =>
    derivTest S N zeroRow26 zeroRow27 zeroDer27.1 zeroDer27.2) = true := by
  decide +kernel

theorem zero_der29 : withCols 1 cs (fun S =>
    derivTest S N zeroRow28 zeroRow29 zeroDer29.1 zeroDer29.2) = true := by
  decide +kernel

theorem zero_der31 : withCols 1 cs (fun S =>
    derivTest S N zeroRow30 zeroRow31 zeroDer31.1 zeroDer31.2) = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
