/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 41, part 104

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2697 : RowSum cellPiece41 1612 1634 0x1600000003942d046c90bb17d1e4e
    0x1600000003942d046c90bb21cd2cd :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 654 28)
    (hints := (join 320 [0x0,
        0x2d0002d0002d0002d0002d0002d0002d0002d0002c0002c0002c0000000000000000000000000,
        0x380003400031000300002f0002e0002e0002d0002d0002d0002d])) (by decide +kernel)

theorem rowBound2698 : RowSum cellPiece41 1634 1655 0x150000002e98f6ea8493f9a274dac
    0x150000002e98f6ea8493f9abfbfc7 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 620 28)
    (hints := (join 320
        [0x28000280002800028000280002800028000280002800028000270002700027000270002700027,
        0x2800028000280002800028])) (by decide +kernel)

theorem rowBound2699 : RowSum cellPiece41 1655 1677 0x16000000191415950e16849d8e050
    0x16000000191415950e1684a7894cf :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 624 28)
    (hints := (join 320 [0x0,
        0x28000280002800028000280002800028000280002800028000280000000000000000000000000,
        0x340002f0002d0002b0002a000290002900029000290002800028])) (by decide +kernel)

theorem rowBound2700 : RowSum cellPiece41 1677 1698 0x150000000801a37968ace43998f28
    0x150000000801a37968ace44320143 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 625 28)
    (hints := (join 320
        [0x2c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c,
        0x2c0002c0002c0002c0002c])) (by decide +kernel)

theorem rowBound2701 : RowSum cellPiece41 1698 1720 0x1600000004692277d4123606bac53
    0x1600000004692277d4123610b60d2 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 653 28)
    (hints := (join 320 [0x0,
        0x2c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0000000000000000000000000,
        0x380003300031000300002e0002d0002d0002d0002d0002c0002c])) (by decide +kernel)

theorem rowBound2702 : RowSum cellPiece41 1720 1741 0x150000002cc4cc33f156422de4225
    0x150000002cc4cc33f15642376b440 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 620 28)
    (hints := (join 320
        [0x28000280002800028000280002800028000280002800028000280002800028000280002800028,
        0x2800028000280002800028])) (by decide +kernel)

theorem rowBound2703 : RowSum cellPiece41 1741 1763 0x16000000181f1458bdf527e35ccda
    0x16000000181f1458bdf527ed58159 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 624 28)
    (hints := (join 320 [0x0,
        0x28000280002800028000280002800028000280002800028000280000000000000000000000000,
        0x340002f0002d0002c0002a0002a0002900029000290002900028])) (by decide +kernel)

theorem rowBound2704 : RowSum cellPiece41 1763 1784 0x1500000009baf4a306ca398db3290
    0x1500000009baf4a306ca39973a4ab :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 625 28)
    (hints := (join 320
        [0x2b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b,
        0x2c0002c0002b0002b0002b])) (by decide +kernel)

theorem rowBound2705 : RowSum cellPiece41 1784 1806 0x160000000559fc96c0f48668f5fe3
    0x160000000559fc96c0f48672f1462 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 629 28)
    (hints := (join 320 [0x0,
        0x2c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0000000000000000000000000,
        0x3800033000310002f0002e0002d0002d0002d0002c0002c0002c])) (by decide +kernel)

theorem rowBound2706 : RowSum cellPiece41 1806 1827 0x150000002aa82b58f03e294a2ff81
    0x150000002aa82b58f03e2953b719c :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 621 28)
    (hints := (join 320
        [0x28000280002800028000280002800028000280002800028000280002800028000280002800028,
        0x2800028000280002800028])) (by decide +kernel)

theorem rowBound2707 : RowSum cellPiece41 1827 1849 0x160000001702c0bd21003ea837c16
    0x160000001702c0bd21003eb233095 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 624 28)
    (hints := (join 320 [0x0,
        0x28000280002800028000280002800028000280002800028000280000000000000000000000000,
        0x340002f0002d0002c0002b0002a0002900029000290002900029])) (by decide +kernel)

theorem rowBound2708 : RowSum cellPiece41 1849 1870 0x150000000ba7cceda2c0c25dfa96c
    0x150000000ba7cceda2c0c26781b87 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 625 28)
    (hints := (join 320
        [0x2b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b,
        0x2b0002b0002b0002b0002b])) (by decide +kernel)

theorem rowBound2709 : RowSum cellPiece41 1870 1892 0x16000000066655796d952a9cdf5c4
    0x16000000066655796d952aa6daa43 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 628 28)
    (hints := (join 320 [0x0,
        0x2b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0000000000000000000000000,
        0x3700032000300002f0002e0002d0002c0002c0002c0002c0002c])) (by decide +kernel)

theorem rowBound2710 : RowSum cellPiece41 1892 1913 0x15000000284ea6c266763a215f740
    0x15000000284ea6c266763a2ae695b :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 621 28)
    (hints := (join 320
        [0x28000280002800028000280002800028000280002800028000280002800028000280002800028,
        0x2800028000280002800028])) (by decide +kernel)

theorem rowBound2711 : RowSum cellPiece41 1913 1935 0x1600000015c529431d29d54a56e16
    0x1600000015c529431d29d55452295 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 624 28)
    (hints := (join 320 [0x0,
        0x29000290002900029000290002900029000290002900028000280000000000000000000000000,
        0x34000300002d0002c0002b0002a0002a00029000290002900029])) (by decide +kernel)

theorem rowBound2712 : RowSum cellPiece41 1935 1956 0x150000000dc6591ec6751c34938ef
    0x150000000dc6591ec6751c3e1ab0a :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 624 28)
    (hints := (join 320
        [0x2b0002b0002b0002b0002b0002b0002b0002b0002a0002a0002a0002a0002a0002a0002a0002a,
        0x2b0002b0002b0002b0002b])) (by decide +kernel)

theorem rowBound2713 : RowSum cellPiece41 1956 1978 0x16000000078d0d44db047c62b361a
    0x16000000078d0d44db047c6caea99 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 628 28)
    (hints := (join 320 [0x0,
        0x2b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0000000000000000000000000,
        0x3700032000300002e0002d0002c0002c0002c0002c0002b0002b])) (by decide +kernel)

theorem rowBound2714 : RowSum cellPiece41 1978 1999 0x1500000025c44b83145921155cba6
    0x1500000025c44b831459211ee3dc1 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 621 28)
    (hints := (join 320
        [0x28000280002800028000280002800028000280002800028000280002800028000280002800028,
        0x2900029000280002800028])) (by decide +kernel)

theorem rowBound2715 : RowSum cellPiece41 1999 2021 0x16000000146ca39110c506259b924
    0x16000000146ca39110c5062f96da3 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 649 28)
    (hints := (join 320 [0x0,
        0x29000290002900029000290002900029000290002900029000290000000000000000000000000,
        0x35000300002e0002c0002b0002a0002a0002a000290002900029])) (by decide +kernel)

theorem rowBound2716 : RowSum cellPiece41 2021 2042 0x1500000010135e31334388f675d3d
    0x1500000010135e31334388fffcf58 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 624 28)
    (hints := (join 320
        [0x2a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a,
        0x2b0002a0002a0002a0002a])) (by decide +kernel)

theorem rowBound2717 : RowSum cellPiece41 2042 2064 0x1600000008cc431334715e2e79934
    0x1600000008cc431334715e3874db3 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 627 28)
    (hints := (join 320 [0x0,
        0x2b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0000000000000000000000000,
        0x3700032000300002e0002d0002c0002c0002c0002b0002b0002b])) (by decide +kernel)

theorem rowBound2718 : RowSum cellPiece41 2064 2085 0x15000000231561333d12bfbc1122b
    0x15000000231561333d12bfc598446 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320
        [0x29000290002800028000280002800028000280002800028000280002800028000280002800028,
        0x2900029000290002900029])) (by decide +kernel)

theorem rowBound2719 : RowSum cellPiece41 2085 2107 0x1600000012ffab3753ce3c3dbccb0
    0x1600000012ffab3753ce3c47b812f :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 649 28)
    (hints := (join 320 [0x0,
        0x29000290002900029000290002900029000290002900029000290000000000000000000000000,
        0x35000300002e0002c0002b0002a0002a0002a0002a0002900029])) (by decide +kernel)

theorem rowBound2720 : RowSum cellPiece41 2107 2128 0x15000000128a3344282deb71f2304
    0x15000000128a3344282deb7b7951f :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 623 28)
    (hints := (join 320
        [0x2a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a,
        0x2a0002a0002a0002a0002a])) (by decide +kernel)

theorem rowBound2721 : RowSum cellPiece41 2128 2150 0x160000000a21536c221f62544230a
    0x160000000a21536c221f625e3d789 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 627 28)
    (hints := (join 320 [0x0,
        0x2a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0000000000000000000000000,
        0x36000320002f0002e0002d0002c0002c0002b0002b0002b0002b])) (by decide +kernel)

theorem fileBound104 : RowSum cellPiece41 1612 2150 0x21a000001f896399561b3d2b03b881
    0x21a000001f896399561b3d3a453c38 :=
  ((((rowBound2697.join (rowBound2698.join rowBound2699)).join (rowBound2700.join (rowBound2701.join
      rowBound2702))).join ((rowBound2703.join (rowBound2704.join rowBound2705)).join
      (rowBound2706.join (rowBound2707.join rowBound2708)))).join (((rowBound2709.join
      (rowBound2710.join rowBound2711)).join (rowBound2712.join (rowBound2713.join
      rowBound2714))).join ((rowBound2715.join (rowBound2716.join rowBound2717)).join
      ((rowBound2718.join rowBound2719).join (rowBound2720.join rowBound2721))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
