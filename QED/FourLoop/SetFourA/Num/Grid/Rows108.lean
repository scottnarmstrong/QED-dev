/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 42, part 108

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2782 : RowSum cellPiece42 1075 1096 0x150014a36700565627c4c80daeda8
    0x150014a36700565627c4c81735fc3 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x81000c0f00c0f00c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x81000810008100081000810])) (by decide +kernel)

theorem rowBound2783 : RowSum cellPiece42 1096 1118 0x160007a68104d6ff8ed57fee30fba
    0x160007a68104d6ff8ed57ff82c439 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x810008100081000810008100081000810008100081000810008100000000000000000000000000,
        0x220001b000180001600015000140041200412004110041100411])) (by decide +kernel)

theorem rowBound2784 : RowSum cellPiece42 1118 1139 0x150000010539792b630824468006f
    0x150000010539792b630824500728a :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 569 26)
    (hints := (join 320
        [0x25000250002500025000250002500025000250002500025000250002500025000250002500025,
        0x2500025000250002500025])) (by decide +kernel)

theorem rowBound2785 : RowSum cellPiece42 1139 1161 0x1600000089d2af5467443513bfbd3
    0x1600000089d2af546744351dbb052 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 620 28)
    (hints := (join 320 [0x0,
        0x25000260002600026000260002500025000250002500025000250000000000000000000000000,
        0x310002d0002a0002900028000270002700026000260002600026])) (by decide +kernel)

theorem rowBound2786 : RowSum cellPiece42 1161 1182 0x150015938e3bcd20df031d96af5b6
    0x150015938e3bcd20df031da0367d1 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x810008100081000c0f00c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0140f0180f01c0f,
        0x81000810008100081000810])) (by decide +kernel)

theorem rowBound2787 : RowSum cellPiece42 1182 1204 0x1600080d7a744ce027c23c48bb11a
    0x1600080d7a744ce027c23c52b6599 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x810008100081000810008100081000810008100081000810008100000000000000000000000000,
        0x220001b000180001600015000140041200412004110041100411])) (by decide +kernel)

theorem rowBound2788 : RowSum cellPiece42 1204 1225 0x1500000135659acf824535a34cc48
    0x1500000135659acf824535acd3e63 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 592 27)
    (hints := (join 320
        [0x25000250002500025000250002500025000250002500025000250002500025000250002500025,
        0x2500025000250002500025])) (by decide +kernel)

theorem rowBound2789 : RowSum cellPiece42 1225 1247 0x16000000a30501670a43fa1cfeaeb
    0x16000000a30501670a43fa26f9f6a :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 620 28)
    (hints := (join 320 [0x0,
        0x25000250002500025000250002500025000250002500025000250000000000000000000000000,
        0x310002c0002a0002900028000270002600026000260002600025])) (by decide +kernel)

theorem rowBound2790 : RowSum cellPiece42 1247 1268 0x15001661d47f918e10b6d8b3aae0d
    0x15001661d47f918e10b6d8bd32028 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x810008100081000810008100081000c0f00c0f00c0f0100f0100f0100f0100f0140f0180f01c0f,
        0x81000810008100081000810])) (by decide +kernel)

theorem rowBound2791 : RowSum cellPiece42 1268 1290 0x1600086a3dc04f8d04615447eec21
    0x1600086a3dc04f8d04615451ea0a0 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x810008100081000810008100081000810008100081000810008100000000000000000000000000,
        0x220001b000180001600015000140041200412004110041100411])) (by decide +kernel)

theorem rowBound2792 : RowSum cellPiece42 1290 1311 0x150000016ecd6eec88d72eb1d50bd
    0x150000016ecd6eec88d72ebb5c2d8 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 592 27)
    (hints := (join 320
        [0x25000250002500025000250002500025000250002500025000250002500025000250002500025,
        0x2500025000250002500025])) (by decide +kernel)

theorem rowBound2793 : RowSum cellPiece42 1311 1333 0x16000000c0fdcbe8b742949f7d646
    0x16000000c0fdcbe8b74294a978ac5 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 620 28)
    (hints := (join 320 [0x0,
        0x25000250002500025000250002500025000250002500025000250000000000000000000000000,
        0x310002c0002a0002900027000260002600026000260002500025])) (by decide +kernel)

theorem rowBound2794 : RowSum cellPiece42 1333 1354 0x1500170db52d0a99112290129935a
    0x1500170db52d0a991122901c20575 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x81000810008100081000810008100081000810008100100f0100f0100f0100f0140f0180f01c0f,
        0x81000810008100081000810])) (by decide +kernel)

theorem rowBound2795 : RowSum cellPiece42 1354 1376 0x160008bc5dafb7d64d1271dae356f
    0x160008bc5dafb7d64d1271e4de9ee :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x411008100081000810008100081000810008100081000810008100000000000000000000000000,
        0x220001b000180001600015000140041200012004110041100411])) (by decide +kernel)

theorem rowBound2796 : RowSum cellPiece42 1376 1397 0x15000001b3650d3c11167aff22faf
    0x15000001b3650d3c11167b08aa1ca :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 592 27)
    (hints := (join 320
        [0x24000240002400024000240002400024000240002400024000240002400024000240002400024,
        0x2500025000250002500025])) (by decide +kernel)

theorem rowBound2797 : RowSum cellPiece42 1397 1419 0x16000000e4bd0582e581227672e0c
    0x16000000e4bd0582e58122806e28b :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 620 28)
    (hints := (join 320 [0x0,
        0x25000250002500025000250002500025000250002500025000250000000000000000000000000,
        0x310002c0002a0002800027000260002600026000250002500025])) (by decide +kernel)

theorem rowBound2798 : RowSum cellPiece42 1419 1440 0x15001796eb4327d6743db6d16e54a
    0x15001796eb4327d6743db6daf5765 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c1000c1000c1000c10010100140f01c0f,
        0x81000810008100081000810])) (by decide +kernel)

theorem rowBound2799 : RowSum cellPiece42 1440 1462 0x160009037097fbfa84f4e3c913e58
    0x160009037097fbfa84f4e3d30f2d7 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x411008100081000810008100081000810008100081000810008100000000000000000000000000,
        0x220001b000180001600015000140041200012004110041100411])) (by decide +kernel)

theorem rowBound2800 : RowSum cellPiece42 1462 1483 0x15000002058868d51859e2964b31b
    0x15000002058868d51859e29fd2536 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 592 27)
    (hints := (join 320
        [0x24000240002400024000240002400024000240002400024000240002400024000240002400024,
        0x2400024000240002400024])) (by decide +kernel)

theorem rowBound2801 : RowSum cellPiece42 1483 1505 0x160000010f7730e2f0e0551b8acbf
    0x160000010f7730e2f0e055258613e :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 619 28)
    (hints := (join 320 [0x0,
        0x25000250002500025000250002500025000250002500025000250000000000000000000000000,
        0x310002c0002a0002800027000260002600026000250002500025])) (by decide +kernel)

theorem rowBound2802 : RowSum cellPiece42 1505 1526 0x150017fd65abf37b2a77340a91f4b
    0x150017fd65abf37b2a77341419166 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c1000c1000c1000c10010100101001810,
        0x81000810008100081000810])) (by decide +kernel)

theorem rowBound2803 : RowSum cellPiece42 1526 1548 0x1600093f0f3a4a5a4103560a9c715
    0x1600093f0f3a4a5a4103561497b94 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x411004110081000810008100081000810008100081000810008100000000000000000000000000,
        0x220001b000180001600015000140001300012000120041100411])) (by decide +kernel)

theorem rowBound2804 : RowSum cellPiece42 1548 1569 0x15000002680ff759722813c00db1b
    0x15000002680ff759722813c994d36 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 592 27)
    (hints := (join 320
        [0x24000240002400024000240002400024000240002400024000240002400024000240002400024,
        0x2400024000240002400024])) (by decide +kernel)

theorem rowBound2805 : RowSum cellPiece42 1569 1591 0x16000001429fb2a7ba910c2b92b7e
    0x16000001429fb2a7ba910c358dffd :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 619 28)
    (hints := (join 320 [0x0,
        0x25000250002500025000250002500024000240002400024000240000000000000000000000000,
        0x300002c000290002800027000260002600025000250002500025])) (by decide +kernel)

theorem rowBound2806 : RowSum cellPiece42 1591 1612 0x150018413d7aca6d905246d93e804
    0x150018413d7aca6d905246e2c5a1f :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c1000c1000c1000c10010100101001810,
        0x81000810008100081000810])) (by decide +kernel)

theorem fileBound108 : RowSum cellPiece42 1075 1612 0x21900d2a813216cf8e9267dcc397d5
    0x21900d2a813216cf8e9267ebfdd928 :=
  ((((rowBound2782.join (rowBound2783.join rowBound2784)).join (rowBound2785.join (rowBound2786.join
      rowBound2787))).join ((rowBound2788.join (rowBound2789.join rowBound2790)).join
      (rowBound2791.join (rowBound2792.join rowBound2793)))).join (((rowBound2794.join
      (rowBound2795.join rowBound2796)).join (rowBound2797.join (rowBound2798.join
      rowBound2799))).join ((rowBound2800.join (rowBound2801.join rowBound2802)).join
      ((rowBound2803.join rowBound2804).join (rowBound2805.join rowBound2806))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
