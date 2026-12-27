/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 35, part 94

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2329 : RowSum cellPiece35 1323 1350 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000440004e0004300050000430005200043000540004300058000430005d000430006700043,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2330 : RowSum cellPiece35 1350 1377 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2331 : RowSum cellPiece35 1377 1404 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006700042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2332 : RowSum cellPiece35 1404 1431 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2333 : RowSum cellPiece35 1431 1458 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006700042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2334 : RowSum cellPiece35 1458 1485 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000430004e000430004f000430005100043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2335 : RowSum cellPiece35 1485 1512 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000430005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem rowBound2336 : RowSum cellPiece35 1512 1539 0x1afffffffffffffffffffffe77fc9
    0x1b000000000000000000000188038 :=
  rowCheck_sound constants224_valid (E := rowFormat 256 554 960 38)
    (hints := (join 320
        [0x4c000440004e000430004f000430005200043000540004300058000420005d000420006600042,
        0x460004700046000480004500049000450004a000440004b00044])) (by decide +kernel)

theorem fileBound94 : RowSum cellPiece35 1323 1539 0xd7fffffffffffffffffffff3bfe48
    0xd8000000000000000000000c401c0 :=
  (((rowBound2329.join rowBound2330).join (rowBound2331.join rowBound2332)).join ((rowBound2333.join
      rowBound2334).join (rowBound2335.join rowBound2336))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
