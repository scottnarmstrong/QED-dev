/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 42, part 107

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2757 : RowSum cellPiece42 537 559 0x16000000289bd8856939738c70d34
    0x16000000289bd885693973966c1b3 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 622 28)
    (hints := (join 320 [0x0,
        0x26000260002600026000260002600026000260002600026000260000000000000000000000000,
        0x320002d0002b0002a00029000280002700027000270002700027])) (by decide +kernel)

theorem rowBound2758 : RowSum cellPiece42 559 580 0x15000c802c3a1ae4b1be1398e6dce
    0x15000c802c3a1ae4b1be13a26dfe9 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0xc0f00c0f0100f0100f0100f0100f0100f0100f0100f0140e0180e0180e0180e01c0e01c0e0200e,
        0xc0f00c0f00c0f00c0f00c0f])) (by decide +kernel)

theorem rowBound2759 : RowSum cellPiece42 580 602 0x16000481f97cf89e019b5ae270c48
    0x16000481f97cf89e019b5aec6c0c7 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0xc1000c1000c10008100081000c0f00c0f00c0f00c0f00c0f00c0f0000000000000000000000000,
        0x220001b000180001600015000140001300412008110081100c10])) (by decide +kernel)

theorem rowBound2760 : RowSum cellPiece42 602 623 0x150000005c99c305b9664074fbf7d
    0x150000005c99c305b966407e83198 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 570 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2761 : RowSum cellPiece42 623 645 0x1600000031294919b637d7ad10dc5
    0x1600000031294919b637d7b70c244 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 621 28)
    (hints := (join 320 [0x0,
        0x26000260002600026000260002600026000260002600026000260000000000000000000000000,
        0x320002d0002b0002a00029000280002700027000270002700026])) (by decide +kernel)

theorem rowBound2762 : RowSum cellPiece42 645 666 0x15000e1eb203ccfad91e8550289fd
    0x15000e1eb203ccfad91e8559afc18 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0140e0180e0180e0180e01c0e0200e,
        0xc0f00c0f00c0f00c0f00c0f])) (by decide +kernel)

theorem rowBound2763 : RowSum cellPiece42 666 688 0x1600051b6c0604e65dfe83dd4b57c
    0x1600051b6c0604e65dfe83e7469fb :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0xc100081000810008100081000c0f00c0f00c0f00c0f00c0f00c0f0000000000000000000000000,
        0x220001b000180001600015000140041200412008110081100c10])) (by decide +kernel)

theorem rowBound2764 : RowSum cellPiece42 688 709 0x150000006f17b37720c96b884d44e
    0x150000006f17b37720c96b91d4669 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 569 26)
    (hints := (join 320
        [0x26000260002600026000260002600026000260002600026000260002600026000260002600026,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2765 : RowSum cellPiece42 709 731 0x160000003aee5f33dca430c50bea0
    0x160000003aee5f33dca430cf0731f :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 621 28)
    (hints := (join 320 [0x0,
        0x26000260002600026000260002600026000260002600026000260000000000000000000000000,
        0x320002d0002b0002a00028000280002700027000270002700026])) (by decide +kernel)

theorem rowBound2766 : RowSum cellPiece42 731 752 0x15000fa547ef486abbe5f38fd45d3
    0x15000fa547ef486abbe5f3995b7ee :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0180e0180e01c0e0200e,
        0xc0f00c0f00c0f00c0f00c0f])) (by decide +kernel)

theorem rowBound2767 : RowSum cellPiece42 752 774 0x160005adfa2772c3734d71f84f5ba
    0x160005adfa2772c3734d72024aa39 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x810008100081000810008100081000c0f00c0f00c0f00c0f00c0f0000000000000000000000000,
        0x220001b000180001600015000140041200412008110081100c10])) (by decide +kernel)

theorem rowBound2768 : RowSum cellPiece42 774 795 0x150000008471c291197fb2ca1cbc9
    0x150000008471c291197fb2d3a3de4 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 570 26)
    (hints := (join 320
        [0x26000260002600026000260002600025000250002500025000250002500025000250002500025,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2769 : RowSum cellPiece42 795 817 0x160000004631c5474c86020b58ac6
    0x160000004631c5474c86021553f45 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 621 28)
    (hints := (join 320 [0x0,
        0x26000260002600026000260002600026000260002600026000260000000000000000000000000,
        0x320002d0002b0002900028000270002700027000270002600026])) (by decide +kernel)

theorem rowBound2770 : RowSum cellPiece42 817 838 0x1500111174179755f4ada83387dbd
    0x1500111174179755f4ada83d0efd8 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x81000c0f00c0f00c0f00c0f])) (by decide +kernel)

theorem rowBound2771 : RowSum cellPiece42 838 860 0x16000638f5884b9c1243226b7d5eb
    0x16000638f5884b9c1243227578a6a :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x810008100081000810008100081000810008100081000810008100000000000000000000000000,
        0x220001b000180001600015000140041200412008110081100810])) (by decide +kernel)

theorem rowBound2772 : RowSum cellPiece42 860 881 0x150000009d4a6d87bde8cffa9ffd8
    0x150000009d4a6d87bde8d004271f3 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 570 26)
    (hints := (join 320
        [0x26000250002500025000250002500025000250002500025000250002500025000250002500025,
        0x2600026000260002600026])) (by decide +kernel)

theorem rowBound2773 : RowSum cellPiece42 881 903 0x160000005347add5f2a0e0a5e4c3e
    0x160000005347add5f2a0e0afe00bd :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 621 28)
    (hints := (join 320 [0x0,
        0x26000260002600026000260002600026000260002600026000260000000000000000000000000,
        0x320002d0002b0002900028000270002700027000270002600026])) (by decide +kernel)

theorem rowBound2774 : RowSum cellPiece42 903 924 0x1500126108f5f7c291370a36fe4b2
    0x1500126108f5f7c291370a40856cd :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x810008100081000c0f00c0f])) (by decide +kernel)

theorem rowBound2775 : RowSum cellPiece42 924 946 0x160006bbbeb3c21f9349887d3fa4a
    0x160006bbbeb3c21f934988873aec9 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x810008100081000810008100081000810008100081000810008100000000000000000000000000,
        0x220001b000180001600015000140041200412008110041100810])) (by decide +kernel)

theorem rowBound2776 : RowSum cellPiece42 946 967 0x15000000ba64ad289d1fcba9e2fa2
    0x15000000ba64ad289d1fcbb36a1bd :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 569 26)
    (hints := (join 320
        [0x25000250002500025000250002500025000250002500025000250002500025000250002500025,
        0x2600026000250002500025])) (by decide +kernel)

theorem rowBound2777 : RowSum cellPiece42 967 989 0x160000006294eaafca2c83c48aebe
    0x160000006294eaafca2c83ce8633d :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 621 28)
    (hints := (join 320 [0x0,
        0x26000260002600026000260002600026000260002600026000260000000000000000000000000,
        0x320002d0002b0002900028000270002700027000260002600026])) (by decide +kernel)

theorem rowBound2778 : RowSum cellPiece42 989 1010 0x150013922e8a531fbf8d4a072a9b2
    0x150013922e8a531fbf8d4a10b1bcd :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x81000810008100081000810])) (by decide +kernel)

theorem rowBound2779 : RowSum cellPiece42 1010 1032 0x16000735c43494f3c840b42eea7bd
    0x16000735c43494f3c840b438e5c3c :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x810008100081000810008100081000810008100081000810008100000000000000000000000000,
        0x220001b000180001600015000140041200412004110041100810])) (by decide +kernel)

theorem rowBound2780 : RowSum cellPiece42 1032 1053 0x15000000dcab42ebaa49005f1e2d5
    0x15000000dcab42ebaa490068a54f0 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 569 26)
    (hints := (join 320
        [0x25000250002500025000250002500025000250002500025000250002500025000250002500025,
        0x2500025000250002500025])) (by decide +kernel)

theorem rowBound2781 : RowSum cellPiece42 1053 1075 0x1600000074929fc230b839594e79a
    0x1600000074929fc230b8396349c19 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 621 28)
    (hints := (join 320 [0x0,
        0x26000260002600026000260002600026000260002600026000250000000000000000000000000,
        0x310002d0002b0002900028000270002700026000260002600026])) (by decide +kernel)

theorem fileBound107 : RowSum cellPiece42 537 1075 0x21a0084c433b23a85fc0b4f52f3207
    0x21a0084c433b23a85fc0b50470b5be :=
  ((((rowBound2757.join (rowBound2758.join rowBound2759)).join (rowBound2760.join (rowBound2761.join
      rowBound2762))).join ((rowBound2763.join (rowBound2764.join rowBound2765)).join
      (rowBound2766.join (rowBound2767.join rowBound2768)))).join (((rowBound2769.join
      (rowBound2770.join rowBound2771)).join (rowBound2772.join (rowBound2773.join
      rowBound2774))).join ((rowBound2775.join (rowBound2776.join rowBound2777)).join
      ((rowBound2778.join rowBound2779).join (rowBound2780.join rowBound2781))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
