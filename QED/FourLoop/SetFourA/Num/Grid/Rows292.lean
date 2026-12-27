/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 66, part 292

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6377 : RowSum cellPiece66 12012 12045 0x20fffffffffffffffffffffd5a4cf
    0x21000000000000000000000715b5e :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1106 55)
    (hints := (join 320
        [0x5f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f0005f,
        0x66000630006200061000600006000060000600006000060000600006000060000600005f0005f, 0x6a]))
        (by decide +kernel)

theorem rowBound6378 : RowSum cellPiece66 12045 12078 0x20fffffffffffffffffffffd857c8
    0x21000000000000000000000740e57 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 955 50)
    (hints := (join 320
        [0x48000480004800048000480004800048000480004800048000480004800048000480004800048,
        0x4f0004c0004b0004a000490004900049000490004900049000490004900049000490004800048, 0x53]))
        (by decide +kernel)

theorem rowBound6379 : RowSum cellPiece66 12078 12111 0x20fffffffffffffffffffffd5c052
    0x210000000000000000000007176e1 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1081 54)
    (hints := (join 320
        [0x5f0005f0005f0005f0005f0005f0005f0005f0005f0005e0005e0005e0005e0005e0005e0005e,
        0x6500063000610006000060000600005f0005f0005f0005f0005f0005f0005f0005f0005f0005f, 0x6a]))
        (by decide +kernel)

theorem rowBound6380 : RowSum cellPiece66 12111 12144 0x20fffffffffffffffffffffd85378
    0x21000000000000000000000740a07 :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 932 49)
    (hints := (join 320
        [0x49000490004900049000490004900049000490004900049000490004900049000490004900049,
        0x4f0004d0004b0004a0004a0004a00049000490004900049000490004900049000490004900049, 0x54]))
        (by decide +kernel)

theorem rowBound6381 : RowSum cellPiece66 12144 12177 0x20fffffffffffffffffffffd5db59
    0x210000000000000000000007191e8 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1080 54)
    (hints := (join 320
        [0x5e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e,
        0x640006200061000600005f0005f0005f0005f0005f0005f0005f0005f0005f0005e0005e0005e, 0x69]))
        (by decide +kernel)

theorem rowBound6382 : RowSum cellPiece66 12177 12210 0x20fffffffffffffffffffffd84e83
    0x21000000000000000000000740512 :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 933 49)
    (hints := (join 320
        [0x49000490004900049000490004900049000490004900049000490004900049000490004900049,
        0x500004d0004c0004b0004b0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a, 0x54]))
        (by decide +kernel)

theorem rowBound6383 : RowSum cellPiece66 12210 12243 0x20fffffffffffffffffffffd5f5e3
    0x2100000000000000000000071ac72 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1080 54)
    (hints := (join 320
        [0x5e0005e0005e0005e0005e0005e0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d,
        0x6400062000600005f0005f0005f0005e0005e0005e0005e0005e0005e0005e0005e0005e0005e, 0x69]))
        (by decide +kernel)

theorem rowBound6384 : RowSum cellPiece66 12243 12276 0x20fffffffffffffffffffffd848ec
    0x2100000000000000000000073ff7b :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 933 49)
    (hints := (join 320
        [0x4a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a,
        0x500004e0004c0004b0004b0004b0004b0004a0004a0004a0004a0004a0004a0004a0004a0004a, 0x55]))
        (by decide +kernel)

theorem rowBound6385 : RowSum cellPiece66 12276 12309 0x20fffffffffffffffffffffd60ff0
    0x2100000000000000000000071c67f :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1079 54)
    (hints := (join 320
        [0x5d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d,
        0x6300061000600005f0005e0005e0005e0005d0005d0005d0005d0005d0005d0005d0005d0005d, 0x68]))
        (by decide +kernel)

theorem rowBound6386 : RowSum cellPiece66 12309 12342 0x20fffffffffffffffffffffd842b2
    0x2100000000000000000000073f941 :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 934 49)
    (hints := (join 320
        [0x4b0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a,
        0x510004e0004d0004c0004c0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b, 0x55]))
        (by decide +kernel)

theorem rowBound6387 : RowSum cellPiece66 12342 12375 0x20fffffffffffffffffffffd6297d
    0x2100000000000000000000071e00c :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1078 54)
    (hints := (join 320
        [0x5d0005d0005d0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c,
        0x63000610005f0005e0005e0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d, 0x68]))
        (by decide +kernel)

theorem rowBound6388 : RowSum cellPiece66 12375 12408 0x20fffffffffffffffffffffd83bd8
    0x2100000000000000000000073f267 :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 935 49)
    (hints := (join 320
        [0x4b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b,
        0x510004f0004e0004d0004c0004c0004c0004b0004b0004b0004b0004b0004b0004b0004b0004b, 0x56]))
        (by decide +kernel)

theorem rowBound6389 : RowSum cellPiece66 12408 12441 0x20fffffffffffffffffffffd6428b
    0x2100000000000000000000071f91a :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1077 54)
    (hints := (join 320
        [0x5c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c,
        0x62000600005f0005e0005d0005d0005d0005c0005c0005c0005c0005c0005c0005c0005c0005c, 0x67]))
        (by decide +kernel)

theorem rowBound6390 : RowSum cellPiece66 12441 12474 0x20fffffffffffffffffffffd8345c
    0x2100000000000000000000073eaeb :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 959 50)
    (hints := (join 320
        [0x4c0004c0004c0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b,
        0x52000500004e0004d0004d0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c, 0x57]))
        (by decide +kernel)

theorem rowBound6391 : RowSum cellPiece66 12474 12507 0x20fffffffffffffffffffffd65b17
    0x210000000000000000000007211a6 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1077 54)
    (hints := (join 320
        [0x5c0005c0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b,
        0x620005f0005e0005d0005d0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c, 0x66]))
        (by decide +kernel)

theorem rowBound6392 : RowSum cellPiece66 12507 12540 0x20fffffffffffffffffffffd82c41
    0x2100000000000000000000073e2d0 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 960 50)
    (hints := (join 320
        [0x4c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c,
        0x52000500004f0004e0004d0004d0004d0004c0004c0004c0004c0004c0004c0004c0004c0004c, 0x57]))
        (by decide +kernel)

theorem rowBound6393 : RowSum cellPiece66 12540 12573 0x20fffffffffffffffffffffd67320
    0x210000000000000000000007229af :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1052 53)
    (hints := (join 320
        [0x5b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b,
        0x610005f0005d0005c0005c0005c0005c0005b0005b0005b0005b0005b0005b0005b0005b0005b, 0x66]))
        (by decide +kernel)

theorem rowBound6394 : RowSum cellPiece66 12573 12606 0x20fffffffffffffffffffffd82388
    0x2100000000000000000000073da17 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 961 50)
    (hints := (join 320
        [0x4d0004d0004d0004d0004d0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c,
        0x53000510004f0004e0004e0004e0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d, 0x58]))
        (by decide +kernel)

theorem rowBound6395 : RowSum cellPiece66 12606 12639 0x20fffffffffffffffffffffd68aa6
    0x21000000000000000000000724135 :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1051 53)
    (hints := (join 320
        [0x5a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a,
        0x610005e0005d0005c0005c0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b, 0x65]))
        (by decide +kernel)

theorem rowBound6396 : RowSum cellPiece66 12639 12672 0x20fffffffffffffffffffffd81a30
    0x2100000000000000000000073d0bf :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 962 50)
    (hints := (join 320
        [0x4d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d,
        0x5300051000500004f0004e0004e0004e0004e0004e0004e0004e0004e0004d0004d0004d0004d, 0x58]))
        (by decide +kernel)

theorem rowBound6397 : RowSum cellPiece66 12672 12705 0x20fffffffffffffffffffffd6a1a7
    0x21000000000000000000000725836 :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1051 53)
    (hints := (join 320
        [0x5a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a,
        0x600005e0005c0005b0005b0005b0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a, 0x65]))
        (by decide +kernel)

theorem fileBound292 : RowSum cellPiece66 12012 12705 0x2b4ffffffffffffffffffffca60c67
    0x2b50000000000000000000096c0622 :=
  ((((rowBound6377.join rowBound6378).join (rowBound6379.join (rowBound6380.join
      rowBound6381))).join ((rowBound6382.join rowBound6383).join (rowBound6384.join
      (rowBound6385.join rowBound6386)))).join (((rowBound6387.join rowBound6388).join
      (rowBound6389.join (rowBound6390.join rowBound6391))).join ((rowBound6392.join
      (rowBound6393.join rowBound6394)).join (rowBound6395.join (rowBound6396.join
      rowBound6397))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
