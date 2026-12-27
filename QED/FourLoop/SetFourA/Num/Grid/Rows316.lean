/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 316

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6824 : RowSum cellPiece68 11648 11680 0x1ffffffffffffffffffffffb49b88
    0x200000000000000000000004b9a23 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1195 59)
    (hints := (join 320
        [0x6c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c,
        0x7700072000700006e0006e0006d0006d0006d0006c0006c0006c0006c0006c0006c0006c0006c]))
        (by decide +kernel)

theorem rowBound6825 : RowSum cellPiece68 11680 11712 0x1ffffffffffffffffffffffb49e72
    0x200000000000000000000004b9d0d :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 931 50)
    (hints := (join 320
        [0x49000490004800048000480004800048000480004800048000480004800048000480004800048,
        0x530004f0004c0004b0004a0004a00049000490004900049000490004900049000490004900049]))
        (by decide +kernel)

theorem rowBound6826 : RowSum cellPiece68 11712 11744 0x1ffffffffffffffffffffffb49b9f
    0x200000000000000000000004b9a3a :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1194 59)
    (hints := (join 320
        [0x6c0006c0006c0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b,
        0x76000720006f0006e0006d0006d0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c]))
        (by decide +kernel)

theorem rowBound6827 : RowSum cellPiece68 11744 11776 0x1ffffffffffffffffffffffb49e73
    0x200000000000000000000004b9d0e :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 932 50)
    (hints := (join 320
        [0x49000490004900049000490004900049000490004900049000490004900049000490004900049,
        0x540004f0004d0004b0004b0004a0004a0004a0004900049000490004900049000490004900049]))
        (by decide +kernel)

theorem rowBound6828 : RowSum cellPiece68 11776 11808 0x1ffffffffffffffffffffffb49bb6
    0x200000000000000000000004b9a51 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1169 58)
    (hints := (join 320
        [0x6b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b,
        0x76000710006f0006d0006c0006c0006c0006c0006b0006b0006b0006b0006b0006b0006b0006b]))
        (by decide +kernel)

theorem rowBound6829 : RowSum cellPiece68 11808 11840 0x1ffffffffffffffffffffffb49e74
    0x200000000000000000000004b9d0f :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 933 50)
    (hints := (join 320
        [0x4a0004a0004a0004a000490004900049000490004900049000490004900049000490004900049,
        0x54000500004d0004c0004b0004b0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a]))
        (by decide +kernel)

theorem rowBound6830 : RowSum cellPiece68 11840 11872 0x1ffffffffffffffffffffffb49bcd
    0x200000000000000000000004b9a68 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1169 58)
    (hints := (join 320
        [0x6b0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a,
        0x75000710006e0006d0006c0006c0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b]))
        (by decide +kernel)

theorem rowBound6831 : RowSum cellPiece68 11872 11904 0x1ffffffffffffffffffffffb49e74
    0x200000000000000000000004b9d0f :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 934 50)
    (hints := (join 320
        [0x4a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a,
        0x55000500004e0004c0004c0004b0004b0004b0004a0004a0004a0004a0004a0004a0004a0004a]))
        (by decide +kernel)

theorem rowBound6832 : RowSum cellPiece68 11904 11936 0x1ffffffffffffffffffffffb49be4
    0x200000000000000000000004b9a7f :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1168 58)
    (hints := (join 320
        [0x6a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a,
        0x75000700006e0006c0006b0006b0006b0006a0006a0006a0006a0006a0006a0006a0006a0006a]))
        (by decide +kernel)

theorem rowBound6833 : RowSum cellPiece68 11936 11968 0x1ffffffffffffffffffffffb49e74
    0x200000000000000000000004b9d0f :=
  rowCheck_sound constants176_valid (E := rowFormat 272 586 934 50)
    (hints := (join 320
        [0x4b0004b0004b0004b0004b0004b0004a0004a0004a0004a0004a0004a0004a0004a0004a0004a,
        0x56000510004f0004d0004c0004c0004c0004b0004b0004b0004b0004b0004b0004b0004b0004b]))
        (by decide +kernel)

theorem rowBound6834 : RowSum cellPiece68 11968 12000 0x1ffffffffffffffffffffffb49bfa
    0x200000000000000000000004b9a95 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1167 58)
    (hints := (join 320
        [0x69000690006900069000690006900069000690006900069000690006900069000690006900069,
        0x740006f0006d0006c0006b0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a00069]))
        (by decide +kernel)

theorem rowBound6835 : RowSum cellPiece68 12000 12032 0x1ffffffffffffffffffffffb49e74
    0x200000000000000000000004b9d0f :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 959 51)
    (hints := (join 320
        [0x4b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b0004b,
        0x56000510004f0004e0004d0004c0004c0004c0004c0004c0004c0004c0004c0004c0004b0004b]))
        (by decide +kernel)

theorem rowBound6836 : RowSum cellPiece68 12032 12064 0x1ffffffffffffffffffffffb49c0f
    0x200000000000000000000004b9aaa :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1166 58)
    (hints := (join 320
        [0x69000690006900069000690006900069000690006900069000680006800068000680006800068,
        0x740006f0006d0006b0006a0006a0006a000690006900069000690006900069000690006900069]))
        (by decide +kernel)

theorem rowBound6837 : RowSum cellPiece68 12064 12096 0x1ffffffffffffffffffffffb49e73
    0x200000000000000000000004b9d0e :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 960 51)
    (hints := (join 320
        [0x4c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c,
        0x5700052000500004e0004d0004d0004d0004c0004c0004c0004c0004c0004c0004c0004c0004c]))
        (by decide +kernel)

theorem rowBound6838 : RowSum cellPiece68 12096 12128 0x1ffffffffffffffffffffffb49c25
    0x200000000000000000000004b9ac0 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1190 59)
    (hints := (join 320
        [0x68000680006800068000680006800068000680006800068000680006800068000680006800068,
        0x730006e0006c0006b0006a0006900069000690006900069000690006900069000680006800068]))
        (by decide +kernel)

theorem rowBound6839 : RowSum cellPiece68 12128 12160 0x1ffffffffffffffffffffffb49e71
    0x200000000000000000000004b9d0c :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 961 51)
    (hints := (join 320
        [0x4c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c0004c,
        0x5700052000500004f0004e0004e0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d]))
        (by decide +kernel)

theorem rowBound6840 : RowSum cellPiece68 12160 12192 0x1ffffffffffffffffffffffb49c3a
    0x200000000000000000000004b9ad5 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1189 59)
    (hints := (join 320
        [0x68000680006800068000680006700067000670006700067000670006700067000670006700067,
        0x730006e0006c0006a000690006900068000680006800068000680006800068000680006800068]))
        (by decide +kernel)

theorem rowBound6841 : RowSum cellPiece68 12192 12224 0x1ffffffffffffffffffffffb49e6f
    0x200000000000000000000004b9d0a :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 961 51)
    (hints := (join 320
        [0x4d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d,
        0x5800053000510004f0004e0004e0004e0004d0004d0004d0004d0004d0004d0004d0004d0004d]))
        (by decide +kernel)

theorem rowBound6842 : RowSum cellPiece68 12224 12256 0x1ffffffffffffffffffffffb49c4e
    0x200000000000000000000004b9ae9 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1164 58)
    (hints := (join 320
        [0x67000670006700067000670006700067000670006700067000670006700067000670006700067,
        0x720006d0006b00069000690006800068000680006700067000670006700067000670006700067]))
        (by decide +kernel)

theorem rowBound6843 : RowSum cellPiece68 12256 12288 0x1ffffffffffffffffffffffb49e6d
    0x200000000000000000000004b9d08 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 962 51)
    (hints := (join 320
        [0x4e0004e0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d0004d,
        0x580005400051000500004f0004f0004e0004e0004e0004e0004e0004e0004e0004e0004e0004e]))
        (by decide +kernel)

theorem rowBound6844 : RowSum cellPiece68 12288 12320 0x1ffffffffffffffffffffffb49c63
    0x200000000000000000000004b9afe :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1163 58)
    (hints := (join 320
        [0x67000670006700066000660006600066000660006600066000660006600066000660006600066,
        0x710006d0006a00069000680006800067000670006700067000670006700067000670006700067]))
        (by decide +kernel)

theorem fileBound316 : RowSum cellPiece68 11648 12320 0x29fffffffffffffffffffff9d0e41c
    0x2a000000000000000000000633c6d3 :=
  ((((rowBound6824.join rowBound6825).join (rowBound6826.join (rowBound6827.join
      rowBound6828))).join ((rowBound6829.join rowBound6830).join (rowBound6831.join
      (rowBound6832.join rowBound6833)))).join (((rowBound6834.join rowBound6835).join
      (rowBound6836.join (rowBound6837.join rowBound6838))).join ((rowBound6839.join
      (rowBound6840.join rowBound6841)).join (rowBound6842.join (rowBound6843.join
      rowBound6844))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
