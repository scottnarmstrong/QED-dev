/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 64, part 264

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound5836 : RowSum cellPiece64 8466 8500 0x220000000000000000000384d87cc
    0x22000000000000000000038f421ed :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 701 40)
    (hints := (join 320
        [0x2b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b,
        0x2f0002e0002d0002d0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002b0002b,
        0x3600032])) (by decide +kernel)

theorem rowBound5837 : RowSum cellPiece64 8500 8534 0x2200000000000000000002c4c8e7e
    0x2200000000000000000002cf3289f :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1199 58)
    (hints := (join 320
        [0x6f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f,
        0x7300071000700007000070000700006f0006f0006f0006f0006f0006f0006f0006f0006f0006f,
        0x7a00075])) (by decide +kernel)

theorem rowBound5838 : RowSum cellPiece64 8534 8568 0x2200000000000000000003881992c
    0x2200000000000000000003928334d :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 701 40)
    (hints := (join 320
        [0x2c0002c0002c0002c0002c0002c0002c0002c0002b0002b0002b0002b0002b0002b0002b0002b,
        0x300002e0002d0002d0002d0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c,
        0x3700032])) (by decide +kernel)

theorem rowBound5839 : RowSum cellPiece64 8568 8602 0x2200000000000000000002c9db748
    0x2200000000000000000002d445169 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1198 58)
    (hints := (join 320
        [0x6e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e,
        0x730007100070000700006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f,
        0x7a00075])) (by decide +kernel)

theorem rowBound5840 : RowSum cellPiece64 8602 8636 0x22000000000000000000038b453be
    0x220000000000000000000395aeddf :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 702 40)
    (hints := (join 320
        [0x2c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c,
        0x300002f0002e0002d0002d0002d0002d0002d0002d0002d0002d0002c0002c0002c0002c0002c,
        0x3700033])) (by decide +kernel)

theorem rowBound5841 : RowSum cellPiece64 8636 8670 0x2200000000000000000002cedcb7d
    0x2200000000000000000002d94659e :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1197 58)
    (hints := (join 320
        [0x6e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e,
        0x7200071000700006f0006f0006f0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e,
        0x7900074])) (by decide +kernel)

theorem rowBound5842 : RowSum cellPiece64 8670 8704 0x22000000000000000000038e5b891
    0x220000000000000000000398c52b2 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 702 40)
    (hints := (join 320
        [0x2d0002d0002d0002d0002d0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c,
        0x310002f0002e0002e0002e0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d,
        0x3800033])) (by decide +kernel)

theorem rowBound5843 : RowSum cellPiece64 8704 8738 0x2200000000000000000002d3ce13c
    0x2200000000000000000002de37b5d :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1197 58)
    (hints := (join 320
        [0x6e0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d,
        0x72000700006f0006f0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e,
        0x7900074])) (by decide +kernel)

theorem rowBound5844 : RowSum cellPiece64 8738 8772 0x2200000000000000000003915c8a3
    0x22000000000000000000039bc62c4 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 703 40)
    (hints := (join 320
        [0x2d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d,
        0x31000300002f0002e0002e0002e0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d,
        0x3800033])) (by decide +kernel)

theorem rowBound5845 : RowSum cellPiece64 8772 8806 0x2200000000000000000002d8b0b2e
    0x2200000000000000000002e31a54f :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1196 58)
    (hints := (join 320
        [0x6d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d,
        0x71000700006f0006e0006e0006e0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d,
        0x7800073])) (by decide +kernel)

theorem rowBound5846 : RowSum cellPiece64 8806 8840 0x220000000000000000000394484ec
    0x22000000000000000000039eb1f0d :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 703 40)
    (hints := (join 320
        [0x2e0002e0002e0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d,
        0x32000300002f0002f0002f0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e,
        0x3900034])) (by decide +kernel)

theorem rowBound5847 : RowSum cellPiece64 8840 8874 0x2200000000000000000002dd858f6
    0x2200000000000000000002e7ef317 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1195 58)
    (hints := (join 320
        [0x6d0006d0006d0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c,
        0x710006f0006e0006e0006e0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d,
        0x7800073])) (by decide +kernel)

theorem rowBound5848 : RowSum cellPiece64 8874 8908 0x2200000000000000000003971ee55
    0x2200000000000000000003a188876 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 704 40)
    (hints := (join 320
        [0x2e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e,
        0x3200031000300002f0002f0002f0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e,
        0x3900034])) (by decide +kernel)

theorem rowBound5849 : RowSum cellPiece64 8908 8942 0x2200000000000000000002e24d79d
    0x2200000000000000000002ecb71be :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1171 57)
    (hints := (join 320
        [0x6c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c,
        0x700006f0006e0006d0006d0006d0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c,
        0x7700072])) (by decide +kernel)

theorem rowBound5850 : RowSum cellPiece64 8942 8976 0x220000000000000000000399e05c4
    0x2200000000000000000003a449fe5 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 729 41)
    (hints := (join 320
        [0x2f0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e,
        0x330003100030000300002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f,
        0x3a00035])) (by decide +kernel)

theorem rowBound5851 : RowSum cellPiece64 8976 9010 0x2200000000000000000002e7091e9
    0x2200000000000000000002f172c0a :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1170 57)
    (hints := (join 320
        [0x6c0006c0006c0006c0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b,
        0x700006e0006d0006d0006d0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c,
        0x7700072])) (by decide +kernel)

theorem rowBound5852 : RowSum cellPiece64 9010 9044 0x22000000000000000000039c8cc13
    0x2200000000000000000003a6f6634 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 729 41)
    (hints := (join 320
        [0x2f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f,
        0x3300032000310003000030000300002f0002f0002f0002f0002f0002f0002f0002f0002f0002f,
        0x3a00035])) (by decide +kernel)

theorem rowBound5853 : RowSum cellPiece64 9044 9078 0x2200000000000000000002ebb90ab
    0x2200000000000000000002f622acc :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1170 57)
    (hints := (join 320
        [0x6b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b,
        0x6f0006e0006d0006c0006c0006c0006c0006b0006c0006c0006b0006b0006b0006b0006b0006b,
        0x7600072])) (by decide +kernel)

theorem rowBound5854 : RowSum cellPiece64 9078 9112 0x22000000000000000000039f2421b
    0x2200000000000000000003a98dc3c :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 730 41)
    (hints := (join 320
        [0x2f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f,
        0x34000320003100031000300003000030000300003000030000300003000030000300003000030,
        0x3b00036])) (by decide +kernel)

theorem rowBound5855 : RowSum cellPiece64 9112 9146 0x2200000000000000000002f05db08
    0x2200000000000000000002fac7529 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1169 57)
    (hints := (join 320
        [0x6b0006b0006b0006b0006b0006b0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a,
        0x6f0006d0006c0006c0006c0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b,
        0x7600071])) (by decide +kernel)

theorem fileBound264 : RowSum cellPiece64 8466 9146 0x2a80000000000000000004045da8f9
    0x2a800000000000000000041161b38d :=
  ((((rowBound5836.join rowBound5837).join (rowBound5838.join (rowBound5839.join
      rowBound5840))).join ((rowBound5841.join rowBound5842).join (rowBound5843.join
      (rowBound5844.join rowBound5845)))).join (((rowBound5846.join rowBound5847).join
      (rowBound5848.join (rowBound5849.join rowBound5850))).join ((rowBound5851.join
      rowBound5852).join (rowBound5853.join (rowBound5854.join rowBound5855))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
