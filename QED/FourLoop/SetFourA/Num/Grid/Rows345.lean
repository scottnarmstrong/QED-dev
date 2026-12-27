/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 345

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7360 : RowSum cellPiece70 13454 13485 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1112 57)
    (hints := (join 320
        [0x64000640006400064000640006400064000640006400064000640006400064000640006400064,
        0x6f0006a00068000660006500065000650006400064000640006400064000640006400064]))
        (by decide +kernel)

theorem rowBound7361 : RowSum cellPiece70 13485 13516 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1080 56)
    (hints := (join 320
        [0x5e0005e0005e0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d,
        0x680006300061000600005f0005f0005e0005e0005e0005e0005e0005e0005e0005e0005e]))
        (by decide +kernel)

theorem rowBound7362 : RowSum cellPiece70 13516 13547 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1111 57)
    (hints := (join 320
        [0x64000640006300063000630006300063000630006300063000630006300063000630006300063,
        0x6e0006900067000660006500065000640006400064000640006400064000640006400064]))
        (by decide +kernel)

theorem rowBound7363 : RowSum cellPiece70 13547 13578 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1080 56)
    (hints := (join 320
        [0x5e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e,
        0x69000640006200060000600005f0005f0005f0005e0005e0005e0005e0005e0005e0005e]))
        (by decide +kernel)

theorem rowBound7364 : RowSum cellPiece70 13578 13609 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1086 56)
    (hints := (join 320
        [0x63000630006300063000630006300063000630006300063000630006300063000630006300063,
        0x6e0006900067000650006400064000640006300063000630006300063000630006300063]))
        (by decide +kernel)

theorem rowBound7365 : RowSum cellPiece70 13609 13640 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1105 57)
    (hints := (join 320
        [0x5f0005f0005f0005f0005f0005f0005f0005e0005e0005e0005e0005e0005e0005e0005e0005e,
        0x6900065000620006100060000600005f0005f0005f0005f0005f0005f0005f0005f0005f]))
        (by decide +kernel)

theorem rowBound7366 : RowSum cellPiece70 13640 13671 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1086 56)
    (hints := (join 320
        [0x62000620006200062000620006200062000620006200062000620006200062000620006200062,
        0x6d0006800066000640006400063000630006300063000630006300063000630006300062]))
        (by decide +kernel)

theorem rowBound7367 : RowSum cellPiece70 13671 13702 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1106 57)
    (hints := (join 320
        [0x5f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f,
        0x6a000650006300062000610006000060000600006000060000600006000060000600005f]))
        (by decide +kernel)

theorem rowBound7368 : RowSum cellPiece70 13702 13733 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1085 56)
    (hints := (join 320
        [0x62000620006200062000620006200061000610006100061000610006100061000610006100061,
        0x6c0006800065000640006300063000620006200062000620006200062000620006200062]))
        (by decide +kernel)

theorem rowBound7369 : RowSum cellPiece70 13733 13764 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1106 57)
    (hints := (join 320
        [0x60000600006000060000600006000060000600006000060000600006000060000600006000060,
        0x6b0006600064000620006100061000610006000060000600006000060000600006000060]))
        (by decide +kernel)

theorem rowBound7370 : RowSum cellPiece70 13764 13795 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1084 56)
    (hints := (join 320
        [0x61000610006100061000610006100061000610006100061000610006100061000610006100061,
        0x6c0006700065000630006300062000620006200061000610006100061000610006100061]))
        (by decide +kernel)

theorem rowBound7371 : RowSum cellPiece70 13795 13826 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1083 56)
    (hints := (join 320
        [0x61000610006000060000600006000060000600006000060000600006000060000600006000060,
        0x6b0006600064000630006200062000610006100061000610006100061000610006100061]))
        (by decide +kernel)

theorem fileBound345 : RowSum cellPiece70 13454 13826 0x173ffffffffffffffffffffc7097bc
    0x1740000000000000000000038f6a60 :=
  (((rowBound7360.join (rowBound7361.join rowBound7362)).join (rowBound7363.join (rowBound7364.join
      rowBound7365))).join ((rowBound7366.join (rowBound7367.join rowBound7368)).join
      (rowBound7369.join (rowBound7370.join rowBound7371)))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
