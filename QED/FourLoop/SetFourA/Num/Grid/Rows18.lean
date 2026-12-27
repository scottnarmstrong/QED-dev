/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 3, part 18

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound393 : RowSum cellPiece3 2244 2288 0x2bfffffffffffffffffffff94397b
    0x2c0000000000000000000006bd3c4 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0x41300411004130041100813004110081300811004140081100814008110081400c110101401011,
        0x12004110041200411004120041100412004110001300411000130041100413004110041300411,
        0x4110041100012004110001200411000120041100012004110001200411])) (by decide +kernel)

theorem rowBound394 : RowSum cellPiece3 2288 2332 0x2bfffffffffffffffffffff943f84
    0x2c0000000000000000000006bd9cd :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0x81200810008120081000813008100081300c100081300c1000c1300c1000c13010100101401410,
        0x411004110081100411008110041100412004110041200810004120081000812008100081200810,
        0x8100041100411004110041100411004110041100411004110041100411])) (by decide +kernel)

theorem rowBound395 : RowSum cellPiece3 2332 2376 0x2bfffffffffffffffffffff943a8a
    0x2c0000000000000000000006bd4d3 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0x41300411004130041100813004110081300811008130081100814008110081400c110101401011,
        0x12004110041200411004120041100412004110041200411004120041100413004110041300411,
        0x4110041100411004110041100411004110041100411004110001200411])) (by decide +kernel)

theorem rowBound396 : RowSum cellPiece3 2376 2420 0x2bfffffffffffffffffffff943e2d
    0x2c0000000000000000000006bd876 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0x81200810004130081000813008100081300c100081300c1000c1300c1000c13010100101401410,
        0x411004110081100411004120041100412004110041200411004120041100812004110081200810,
        0x4110041100411004110041100411004110041100411004110041100411])) (by decide +kernel)

theorem rowBound397 : RowSum cellPiece3 2420 2464 0x2bfffffffffffffffffffff943bad
    0x2c0000000000000000000006bd5f6 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0x41300411004130041100813004110081300811008130081100814008110081400c110101401011,
        0x12004110041200411004120041100412004110041200411004120041100812004110041300411,
        0x4110041100411004110041100411004110041100411004110041100411])) (by decide +kernel)

theorem rowBound398 : RowSum cellPiece3 2464 2508 0x2bfffffffffffffffffffff943ce5
    0x2c0000000000000000000006bd72e :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 28)
    (hints := (join 320
        [0x413004110041300411008130041100813008110081300c1000c1300c1000814010100101401410,
        0x411004110041200411004120041100412004110041200411004120041100812004110081200411,
        0x4110041100411004110041100411004110041100411004110041100411])) (by decide +kernel)

theorem fileBound18 : RowSum cellPiece3 2244 2508 0x107ffffffffffffffffffffd796a48
    0x1080000000000000000000028707fe :=
  ((rowBound393.join (rowBound394.join rowBound395)).join (rowBound396.join (rowBound397.join
      rowBound398))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
