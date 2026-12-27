/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 42, part 110

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound2832 : RowSum cellPiece42 2150 2171 0x150000086d9513aeaf3a381adaa1a
    0x150000086d9513aeaf3a382461c35 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 565 26)
    (hints := (join 320
        [0x22000220002200022000220002200022000220002200022000220002200022000220002200022,
        0x2200022000220002200022])) (by decide +kernel)

theorem rowBound2833 : RowSum cellPiece42 2171 2193 0x160000045c05b86c35e839981bb1a
    0x160000045c05b86c35e839a216f99 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 616 28)
    (hints := (join 320 [0x0,
        0x23000230002300023000230002300023000230002300023000230000000000000000000000000,
        0x2f0002a000280002600025000240002400023000230002300023])) (by decide +kernel)

theorem rowBound2834 : RowSum cellPiece42 2193 2214 0x1500167b792c992dac625279858e5
    0x1500167b792c992dac6252830cb00 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x411004110041100411004110041100411004110081100811008110081100c1100c110101101411,
        0x41100411004110041100411])) (by decide +kernel)

theorem rowBound2835 : RowSum cellPiece42 2214 2236 0x16000958d9292bd9fd43c7e5ac426
    0x16000958d9292bd9fd43c7efa78a5 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x12000120001200012000120001200012000120041100411004110000000000000000000000000,
        0x220001c000190001700015000140001300013000130001300012])) (by decide +kernel)

theorem rowBound2836 : RowSum cellPiece42 2236 2257 0x1500000a1b98e320ca1e6c11c0daf
    0x1500000a1b98e320ca1e6c1b47fca :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 589 27)
    (hints := (join 320
        [0x22000220002200022000220002200022000220002200022000220002200022000220002200022,
        0x2200022000220002200022])) (by decide +kernel)

theorem rowBound2837 : RowSum cellPiece42 2257 2279 0x160000053809608d5456ca951b919
    0x160000053809608d5456ca9f16d98 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 592 27)
    (hints := (join 320 [0x0,
        0x22000220002200022000220002200022000220002200022000220000000000000000000000000,
        0x2e00029000270002600025000240002300023000230002300023])) (by decide +kernel)

theorem rowBound2838 : RowSum cellPiece42 2279 2300 0x150015c29260da643f29ccd70ff9c
    0x150015c29260da643f29cce0971b7 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x12000120001200012000120001200411008110081100811008110081100c1100c110101101411,
        0x1200012000120001200012])) (by decide +kernel)

theorem rowBound2839 : RowSum cellPiece42 2300 2322 0x1600092220282986e44b7d2b9df8c
    0x1600092220282986e44b7d359940b :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x12000120001200012000120001200012000120001200012000120000000000000000000000000,
        0x220001c000190001700015000140001400013000130001300013])) (by decide +kernel)

theorem rowBound2840 : RowSum cellPiece42 2322 2343 0x1500000c1f6f00ac78862aa055c15
    0x1500000c1f6f00ac78862aa9dce30 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 588 27)
    (hints := (join 320
        [0x22000220002200022000220002200022000210002100021000210002100021000210002100021,
        0x2200022000220002200022])) (by decide +kernel)

theorem rowBound2841 : RowSum cellPiece42 2343 2365 0x160000063f810a9214aa4337e3342
    0x160000063f810a9214aa4341de7c1 :=
  rowCheck_sound constants128_valid (E := rowFormat 176 394 592 27)
    (hints := (join 320 [0x0,
        0x22000220002200022000220002200022000220002200022000220000000000000000000000000,
        0x2e00029000270002500024000230002300023000230002200022])) (by decide +kernel)

theorem rowBound2842 : RowSum cellPiece42 2365 2386 0x150014f13ad40d1d8a0bc089ad5d9
    0x150014f13ad40d1d8a0bc093347f4 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x120001200012000120001200012000120041200412004120041200412008120081200c1201012,
        0x1200012000120001200012])) (by decide +kernel)

theorem rowBound2843 : RowSum cellPiece42 2386 2408 0x160008df89af782b9809a263e1607
    0x160008df89af782b9809a26ddca86 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x13000120001200012000120001200012000120001200012000120000000000000000000000000,
        0x220001c000190001700015000140001400014000130001300013])) (by decide +kernel)

theorem rowBound2844 : RowSum cellPiece42 2408 2429 0x1500000e897aa5121e39e4a4055b0
    0x1500000e897aa5121e39e4ad8c7cb :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 564 26)
    (hints := (join 320
        [0x21000210002100021000210002100021000210002100021000210002100021000210002100021,
        0x2200022000210002100021])) (by decide +kernel)

theorem rowBound2845 : RowSum cellPiece42 2429 2451 0x160000077aa31f17403cba7c170c7
    0x160000077aa31f17403cba8612546 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 615 28)
    (hints := (join 320 [0x0,
        0x22000220002200022000220002200022000220002200022000220000000000000000000000000,
        0x2e00029000270002500024000230002300023000220002200022])) (by decide +kernel)

theorem rowBound2846 : RowSum cellPiece42 2451 2472 0x1500140a49a273106bbb07da8e268
    0x1500140a49a273106bbb07e415483 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x120001200012000120001200012004120041200412004120041200412008120081200c1201012,
        0x1200012000120001200012])) (by decide +kernel)

theorem rowBound2847 : RowSum cellPiece42 2472 2494 0x16000891f3a463b9b0d9dfcfee54c
    0x16000891f3a463b9b0d9dfd9e99cb :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x13000130001300013000120001200012000120001200012000120000000000000000000000000,
        0x220001c000190001700016000150001400014000130001300013])) (by decide +kernel)

theorem rowBound2848 : RowSum cellPiece42 2494 2515 0x150000116d02e3ec15d06ef1f93ba
    0x150000116d02e3ec15d06efb805d5 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 563 26)
    (hints := (join 320
        [0x21000210002100021000210002100021000210002100021000210002100021000210002100021,
        0x2100021000210002100021])) (by decide +kernel)

theorem rowBound2849 : RowSum cellPiece42 2515 2537 0x16000008f31440a9bc960bc963f93
    0x16000008f31440a9bc960bd35f412 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 615 28)
    (hints := (join 320 [0x0,
        0x21000210002100021000210002100021000210002100021000210000000000000000000000000,
        0x2d00029000260002500024000230002300022000220002200022])) (by decide +kernel)

theorem rowBound2850 : RowSum cellPiece42 2537 2558 0x15001310f3dc53cf01c77d232dfc0
    0x15001310f3dc53cf01c77d2cb51db :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x120001200012000120001200412004120041200412004120041200812008120081200c1201012,
        0x1200012000120001200012])) (by decide +kernel)

theorem rowBound2851 : RowSum cellPiece42 2558 2580 0x1600083a73e06d110dadaf519add8
    0x1600083a73e06d110dadaf5b96257 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x13000130001300013000130001300013000130001200012000120000000000000000000000000,
        0x220001c000190001700016000150001400014000140001300013])) (by decide +kernel)

theorem rowBound2852 : RowSum cellPiece42 2580 2601 0x15000014e0aaf30e600b7eed10e7d
    0x15000014e0aaf30e600b7ef698098 :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 563 26)
    (hints := (join 320
        [0x21000210002100021000210002100021000210002100021000210002100021000210002100021,
        0x2100021000210002100021])) (by decide +kernel)

theorem rowBound2853 : RowSum cellPiece42 2601 2623 0x1600000ab42190cde1dc2f332e668
    0x1600000ab42190cde1dc2f3d29ae7 :=
  rowCheck_sound constants128_valid (E := rowFormat 184 410 615 28)
    (hints := (join 320 [0x0,
        0x21000210002100021000210002100021000210002100021000210000000000000000000000000,
        0x2d00028000260002500023000220002200022000220002100021])) (by decide +kernel)

theorem rowBound2854 : RowSum cellPiece42 2623 2644 0x15001208bb49e2d5897030fd77949
    0x15001208bb49e2d589703106feb64 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320
        [0x120001200012000120001200412004120041200412004120041200812008120081200c1201012,
        0x1200012000120001200012])) (by decide +kernel)

theorem rowBound2855 : RowSum cellPiece42 2644 2666 0x160007da52aa83a72cc4f47ca0456
    0x160007da52aa83a72cc4f4869b8d5 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 23)
    (hints := (join 320 [0x0,
        0x13000130001300013000130001300013000130001300013000130000000000000000000000000,
        0x220001c000190001700016000150001400014000140001400014])) (by decide +kernel)

theorem rowBound2856 : RowSum cellPiece42 2666 2687 0x15000018fefcc33e8cf844422e341
    0x15000018fefcc33e8cf8444bb555c :=
  rowCheck_sound constants112_valid (E := rowFormat 168 378 563 26)
    (hints := (join 320
        [0x20000200002000020000200002000020000200002000020000200002000020000200002000020,
        0x2100021000200002000020])) (by decide +kernel)

theorem fileBound110 : RowSum cellPiece42 2150 2687 0x21900aeebf085974461f52358be83b
    0x21900aeebf085974461f5244c6298e :=
  ((((rowBound2832.join (rowBound2833.join rowBound2834)).join (rowBound2835.join (rowBound2836.join
      rowBound2837))).join ((rowBound2838.join (rowBound2839.join rowBound2840)).join
      (rowBound2841.join (rowBound2842.join rowBound2843)))).join (((rowBound2844.join
      (rowBound2845.join rowBound2846)).join (rowBound2847.join (rowBound2848.join
      rowBound2849))).join ((rowBound2850.join (rowBound2851.join rowBound2852)).join
      ((rowBound2853.join rowBound2854).join (rowBound2855.join rowBound2856))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
