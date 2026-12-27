/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 42, part 106

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2732 : RowSum cellPiece42 0 21 0x1500000007318eb7d659da9fdeeaf
    0x1500000007318eb7d659daa9660ca :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2733 : RowSum cellPiece42 21 43 0x1600000003d4866e24e731df2a7d2
    0x1600000003d4866e24e731e925c51 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000260000000000000000000000000,
        0x330002e0002c0002a00029000280002800027000270002700027])) (by decide +kernel)

theorem rowBound2734 : RowSum cellPiece42 43 64 0x150001769f9f28987c8396e5cd72d
    0x150001769f9f28987c8396ef54948 :=
  rowCheck_sound constants96_valid (E := rowFormat 128 298 448 21)
    (hints := (join 320
        [0x180f01c0f01c0f01c0f01c0f0200e0200e0200e0200e0200e0240e0240e0240e0280e0280e0300e,
        0x180f0180f0180f0180f0180f])) (by decide +kernel)

theorem rowBound2735 : RowSum cellPiece42 64 86 0x16000085fb517ba79aa32a4674dcb
    0x16000085fb517ba79aa32a507024a :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x1810018100181001810014100180f0180f0180f0180f0180f0180f0000000000000000000000000,
        0x220001b00018004160081500c1400c1301012014110141101810])) (by decide +kernel)

theorem rowBound2736 : RowSum cellPiece42 86 107 0x1500000010e77b09d17901e563e62
    0x1500000010e77b09d17901eeeb07d :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2737 : RowSum cellPiece42 107 129 0x1600000008ffdb28ea0a23fb2b9a6
    0x1600000008ffdb28ea0a240526e25 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700027000260000000000000000000000000,
        0x320002e0002c0002a00029000280002800027000270002700027])) (by decide +kernel)

theorem rowBound2738 : RowSum cellPiece42 129 150 0x15000365b0fec339dd8d8752e5708
    0x15000365b0fec339dd8d875c6c923 :=
  rowCheck_sound constants96_valid (E := rowFormat 128 298 448 21)
    (hints := (join 320
        [0x140f0140f0140f0140f0180f0180f01c0e01c0e01c0e01c0e01c0e0200e0200e0200e0240e0280e,
        0x140f0140f0140f0140f0140f])) (by decide +kernel)

theorem rowBound2739 : RowSum cellPiece42 150 172 0x1600013729ecb109419e891c3340b
    0x1600013729ecb109419e89262e88a :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x1410010100101001010010100140f0140f0140f0140f0140f0140f0000000000000000000000000,
        0x220001b000180001600415004140081300c12010110101101410])) (by decide +kernel)

theorem rowBound2740 : RowSum cellPiece42 172 193 0x150000001b03f714a666db90aacc7
    0x150000001b03f714a666db9a31ee2 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 571 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2741 : RowSum cellPiece42 193 215 0x160000000e6118d652d584bd61cf4
    0x160000000e6118d652d584c75d173 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002700026000260000000000000000000000000,
        0x320002e0002b0002a00029000280002800027000270002700027])) (by decide +kernel)

theorem rowBound2742 : RowSum cellPiece42 215 236 0x1500054fd621b6706df556b10a82f
    0x1500054fd621b6706df556ba91a4a :=
  rowCheck_sound constants96_valid (E := rowFormat 128 298 448 21)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0140f0180e0180e0180e01c0e01c0e01c0e01c0e0200e0200e0280e,
        0x100f0140f0140f0140f0140f])) (by decide +kernel)

theorem rowBound2743 : RowSum cellPiece42 236 258 0x160001e6e3d457ea178b530f7d0f3
    0x160001e6e3d457ea178b531978572 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x1010010100101001010010100140f0140f0140f0140f0100f0100f0000000000000000000000000,
        0x220001b00018000160001500414008130081200c1100c1101010])) (by decide +kernel)

theorem rowBound2744 : RowSum cellPiece42 258 279 0x1500000025c03d0b326f7c4825a6d
    0x1500000025c03d0b326f7c51acc88 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 570 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2745 : RowSum cellPiece42 279 301 0x16000000141641f09fd87b51997f9
    0x16000000141641f09fd87b5b94c78 :=
  rowCheck_sound constants128_valid (E := rowFormat 192 426 646 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700027000270002600026000260000000000000000000000000,
        0x320002e0002b0002a00029000280002800027000270002700027])) (by decide +kernel)

theorem rowBound2746 : RowSum cellPiece42 301 322 0x15000731294b1556f3d0754a378c1
    0x15000731294b1556f3d07553beadc :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0140f0180e0180e0180e0180e0180e01c0e01c0e01c0e0200e0240e,
        0x100f0100f0100f0100f0100f])) (by decide +kernel)

theorem rowBound2747 : RowSum cellPiece42 322 344 0x16000293f574b5d77f60627c0a2ef
    0x16000293f574b5d77f6062860576e :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0xc1000c1000c1000c1000c100100f0100f0100f0100f0100f0100f0000000000000000000000000,
        0x220001b00018000160001500014004130081200c1100c1101010])) (by decide +kernel)

theorem rowBound2748 : RowSum cellPiece42 344 365 0x15000000315e0eade0e368280962b
    0x15000000315e0eade0e3683190846 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 594 27)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2749 : RowSum cellPiece42 365 387 0x160000001a41cd6976d767de062e8
    0x160000001a41cd6976d767e801767 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x27000270002700027000270002700026000260002600026000260000000000000000000000000,
        0x320002e0002b0002a00029000280002800027000270002700027])) (by decide +kernel)

theorem rowBound2750 : RowSum cellPiece42 387 408 0x150009066a2f75f8b14d48bb8e6e7
    0x150009066a2f75f8b14d48c515902 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0140e0180e0180e0180e0180e01c0e01c0e0200e0240e,
        0x100f0100f0100f0100f0100f])) (by decide +kernel)

theorem rowBound2751 : RowSum cellPiece42 408 430 0x1600033d6b730409af900bbe1144f
    0x1600033d6b730409af900bc80c8ce :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0xc1000c1000c1000c1000c100100f0100f0100f0100f0100f0100f0000000000000000000000000,
        0x220001b00018000160001500014004130081200c110081100c10])) (by decide +kernel)

theorem rowBound2752 : RowSum cellPiece42 430 451 0x150000003e272f6dd3fdcaac43095
    0x150000003e272f6dd3fdcab5ca2b0 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 594 27)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2753 : RowSum cellPiece42 451 473 0x16000000210a5527962ec1ad46f8e
    0x16000000210a5527962ec1b74240d :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 621 28)
    (hints := (join 320 [0x0,
        0x26000260002600026000260002600026000260002600026000260000000000000000000000000,
        0x320002e0002b0002a00029000280002800027000270002700027])) (by decide +kernel)

theorem rowBound2754 : RowSum cellPiece42 473 494 0x15000acc7064677c9566532f8cd18
    0x15000acc7064677c9566533913f33 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0140e0180e0180e0180e0180e01c0e01c0e0240e,
        0xc0f0100f0100f0100f0100f])) (by decide +kernel)

theorem rowBound2755 : RowSum cellPiece42 494 516 0x160003e25ff75b383c6d2da15e604
    0x160003e25ff75b383c6d2dab59a83 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0xc1000c1000c1000c1000c100100f0100f0100f0100f00c0f00c0f0000000000000000000000000,
        0x220001b000180001600015000140041300412008110081100c10])) (by decide +kernel)

theorem rowBound2756 : RowSum cellPiece42 516 537 0x150000004c6fd958045365c572b7d
    0x150000004c6fd958045365cef9d98 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 570 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem fileBound106 : RowSum cellPiece42 0 537 0x21900328973fa6307aa3874d92028c
    0x21900328973fa6307aa3875ccc43df :=
  ((((rowBound2732.join (rowBound2733.join rowBound2734)).join (rowBound2735.join (rowBound2736.join
      rowBound2737))).join ((rowBound2738.join (rowBound2739.join rowBound2740)).join
      (rowBound2741.join (rowBound2742.join rowBound2743)))).join (((rowBound2744.join
      (rowBound2745.join rowBound2746)).join (rowBound2747.join (rowBound2748.join
      rowBound2749))).join ((rowBound2750.join (rowBound2751.join rowBound2752)).join
      ((rowBound2753.join rowBound2754).join (rowBound2755.join rowBound2756))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
