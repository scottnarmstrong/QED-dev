/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 66, part 281

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6153 : RowSum cellPiece66 4620 4653 0x20fffffffffffffffffffffb3da41
    0x210000000000000000000004f90d0 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1436 67)
    (hints := (join 320
        [0x91000910009100091000910009100091000910009100091000910009100091000910009100091,
        0x97000950009300092000920009200091000910009100091000910009100091000910009100091, 0x9c]))
        (by decide +kernel)

theorem rowBound6154 : RowSum cellPiece66 4653 4686 0x20fffffffffffffffffffffc829c4
    0x2100000000000000000000063e053 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 35)
    (hints := (join 320
        [0x17000170001700017000170001700017000170001700016000160001600016000160001600416,
        0x1e0001b0001a00019000180001800018000170001700017000170001700017000170001700017, 0x23]))
        (by decide +kernel)

theorem rowBound6155 : RowSum cellPiece66 4686 4719 0x20fffffffffffffffffffffb4123f
    0x210000000000000000000004fc8ce :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1435 67)
    (hints := (join 320
        [0x91000910009100090000900009000090000900009000090000900009000090000900009000090,
        0x97000950009300092000920009100091000910009100091000910009100091000910009100091, 0x9c]))
        (by decide +kernel)

theorem rowBound6156 : RowSum cellPiece66 4719 4752 0x20fffffffffffffffffffffc87e43
    0x210000000000000000000006434d2 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 35)
    (hints := (join 320
        [0x17000170001700017000170001700017000170001700017000170001700017000170001700017,
        0x1e0001c0001a00019000190001800018000180001800018000180001800017000170001700017, 0x23]))
        (by decide +kernel)

theorem rowBound6157 : RowSum cellPiece66 4752 4785 0x20fffffffffffffffffffffb450dc
    0x2100000000000000000000050076b :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1435 67)
    (hints := (join 320
        [0x90000900009000090000900009000090000900009000090000900009000090000900009000090,
        0x97000940009300092000910009100091000910009100091000910009100091000910009000090, 0x9b]))
        (by decide +kernel)

theorem rowBound6158 : RowSum cellPiece66 4785 4818 0x20fffffffffffffffffffffc8d1df
    0x2100000000000000000000064886e :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 35)
    (hints := (join 320
        [0x17000170001700017000170001700017000170001700017000170001700017000170001700017,
        0x1e0001c0001a00019000190001900018000180001800018000180001800018000180001800018, 0x23]))
        (by decide +kernel)

theorem rowBound6159 : RowSum cellPiece66 4818 4851 0x20fffffffffffffffffffffb496b0
    0x21000000000000000000000504d3f :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1435 67)
    (hints := (join 320
        [0x90000900009000090000900009000090000900009000090000900009000090000900009000090,
        0x96000940009200092000910009100091000900009000090000900009000090000900009000090, 0x9b]))
        (by decide +kernel)

theorem rowBound6160 : RowSum cellPiece66 4851 4884 0x20fffffffffffffffffffffc92492
    0x2100000000000000000000064db21 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 35)
    (hints := (join 320
        [0x18000180001800018000180001700017000170001700017000170001700017000170001700417,
        0x1e0001c0001b0001a000190001900019000180001800018000180001800018000180001800018, 0x23]))
        (by decide +kernel)

theorem rowBound6161 : RowSum cellPiece66 4884 4917 0x20fffffffffffffffffffffb4e457
    0x21000000000000000000000509ae6 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1434 67)
    (hints := (join 320
        [0x9000090000900009000090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x96000940009200091000910009100090000900009000090000900009000090000900009000090, 0x9b]))
        (by decide +kernel)

theorem rowBound6162 : RowSum cellPiece66 4917 4950 0x20fffffffffffffffffffffc97655
    0x21000000000000000000000652ce4 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 35)
    (hints := (join 320
        [0x18000180001800018000180001800018000180001800018000180001800018000180001800018,
        0x1f0001c0001b0001a000190001900019000190001800018000180001800018000180001800018, 0x23]))
        (by decide +kernel)

theorem rowBound6163 : RowSum cellPiece66 4950 4983 0x20fffffffffffffffffffffb53a68
    0x2100000000000000000000050f0f7 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1434 67)
    (hints := (join 320
        [0x8f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x96000930009200091000910009000090000900009000090000900009000090000900009000090, 0x9a]))
        (by decide +kernel)

theorem rowBound6164 : RowSum cellPiece66 4983 5016 0x20fffffffffffffffffffffc9c724
    0x21000000000000000000000657db3 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 35)
    (hints := (join 320
        [0x18000180001800018000180001800018000180001800018000180001800018000180001800018,
        0x1f0001d0001b0001a0001a0001900019000190001900019000190001900019000190001800018, 0x24]))
        (by decide +kernel)

theorem rowBound6165 : RowSum cellPiece66 5016 5049 0x20fffffffffffffffffffffb59971
    0x21000000000000000000000515000 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1433 67)
    (hints := (join 320
        [0x8f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f,
        0x950009300092000910009000090000900008f0008f0008f0008f0008f0008f0008f0008f0008f, 0x9a]))
        (by decide +kernel)

theorem rowBound6166 : RowSum cellPiece66 5049 5082 0x20fffffffffffffffffffffca16f9
    0x2100000000000000000000065cd88 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 35)
    (hints := (join 320
        [0x19000190001900018000180001800018000180001800018000180001800018000180001800018,
        0x1f0001d0001b0001a0001a0001a00019000190001900019000190001900019000190001900019, 0x24]))
        (by decide +kernel)

theorem rowBound6167 : RowSum cellPiece66 5082 5115 0x20fffffffffffffffffffffb601f2
    0x2100000000000000000000051b881 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1433 67)
    (hints := (join 320
        [0x8f0008f0008f0008f0008f0008f0008f0008f0008f0008e0008e0008e0008e0008e0008e0008e,
        0x9500093000910009000090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f, 0x9a]))
        (by decide +kernel)

theorem rowBound6168 : RowSum cellPiece66 5115 5148 0x20fffffffffffffffffffffca65d2
    0x21000000000000000000000661c61 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 35)
    (hints := (join 320
        [0x19000190001900019000190001900019000190001900019000190001900019000190001900019,
        0x1f0001d0001c0001b0001a0001a0001a000190001900019000190001900019000190001900019, 0x24]))
        (by decide +kernel)

theorem rowBound6169 : RowSum cellPiece66 5148 5181 0x20fffffffffffffffffffffb67454
    0x21000000000000000000000522ae3 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1433 67)
    (hints := (join 320
        [0x8f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x95000920009100090000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008f0008f, 0x99]))
        (by decide +kernel)

theorem rowBound6170 : RowSum cellPiece66 5181 5214 0x20fffffffffffffffffffffcab3ab
    0x21000000000000000000000666a3a :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 35)
    (hints := (join 320
        [0x19000190001900019000190001900019000190001900019000190001900019000190001900019,
        0x200001d0001c0001b0001b0001a0001a0001a0001a0001a0001a0001a0001a000190001900019, 0x24]))
        (by decide +kernel)

theorem rowBound6171 : RowSum cellPiece66 5214 5247 0x20fffffffffffffffffffffb6f0e6
    0x2100000000000000000000052a775 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1432 67)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x940009200091000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e, 0x99]))
        (by decide +kernel)

theorem rowBound6172 : RowSum cellPiece66 5247 5280 0x20fffffffffffffffffffffcb0082
    0x2100000000000000000000066b711 :=
  rowCheck_sound constants128_valid (E := rowFormat 168 378 576 35)
    (hints := (join 320
        [0x1a0001a0001900019000190001900019000190001900019000190001900019000190001900019,
        0x200001e0001c0001b0001b0001b0001a0001a0001a0001a0001a0001a0001a0001a0001a0001a, 0x25]))
        (by decide +kernel)

theorem fileBound281 : RowSum cellPiece66 4620 5280 0x293ffffffffffffffffffffaf40051
    0x2940000000000000000000071e437d :=
  ((((rowBound6153.join rowBound6154).join (rowBound6155.join (rowBound6156.join
      rowBound6157))).join ((rowBound6158.join rowBound6159).join (rowBound6160.join
      (rowBound6161.join rowBound6162)))).join (((rowBound6163.join rowBound6164).join
      (rowBound6165.join (rowBound6166.join rowBound6167))).join ((rowBound6168.join
      rowBound6169).join (rowBound6170.join (rowBound6171.join rowBound6172))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
