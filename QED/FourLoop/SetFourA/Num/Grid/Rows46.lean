/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 12, part 46

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound969 : RowSum cellPiece12 0 37 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250081e000250081e000250081e0002600c1d0002600c1d000260101d000260141d000270181d,
        0x210001f000220001f000220001f000220001f000230041e000230041e000240041e000240041e,
        0x2000021000200002100020])) (by decide +kernel)

theorem rowBound970 : RowSum cellPiece12 37 74 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x3c000370003c000370003d000370003d000370003d000370003d000370003d000370003e00037,
        0x3a000380003a000380003a000380003a000380003b000370003b000370003b000370003c00037,
        0x3900039000390003900038])) (by decide +kernel)

theorem rowBound971 : RowSum cellPiece12 74 111 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250041e000260081d000260081d0002600c1d0002600c1d000270101d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000021000200002100020])) (by decide +kernel)

theorem rowBound972 : RowSum cellPiece12 111 148 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x3500030000350003000035000300003600030000360002f000360002f000360002f000360002f,
        0x32000310003300031000330003100033000300003400030000340003000034000300003500030,
        0x3200032000310003200031])) (by decide +kernel)

theorem rowBound973 : RowSum cellPiece12 148 185 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250001e000260041d000260081d000260081d0002600c1d000270101d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000021000200002100020])) (by decide +kernel)

theorem rowBound974 : RowSum cellPiece12 185 222 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x310002c000310002c000320002c000320002c000320002c000320002c000320002c000320002c,
        0x2f0002d0002f0002d0002f0002d0002f0002d000300002c000300002c000300002c000310002c,
        0x2e0002e0002e0002e0002d])) (by decide +kernel)

theorem rowBound975 : RowSum cellPiece12 222 259 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250001e000260041d000260041d000260081d000260081d0002700c1d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000021000200002100020])) (by decide +kernel)

theorem rowBound976 : RowSum cellPiece12 259 296 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e000290002f000290002f000290002f000290002f00029000300002900030000290003000029,
        0x2c0002a0002c0002a0002c0002a0002d0002a0002d0002a0002d0002a0002e000290002e00029,
        0x2b0002b0002b0002c0002b])) (by decide +kernel)

theorem rowBound977 : RowSum cellPiece12 296 333 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250001d000260001d000260041d000260041d000260081d0002700c1d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000021000200002100020])) (by decide +kernel)

theorem rowBound978 : RowSum cellPiece12 333 370 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x2c000270002d000270002d000270002d000270002d000270002e000270002e000270002e00027,
        0x2a000280002a000280002a000280002b000280002b000280002b000280002c000270002c00027,
        0x2900029000290002a00029])) (by decide +kernel)

theorem rowBound979 : RowSum cellPiece12 370 407 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250001d000260001d000260041d000260041d000260081d0002700c1d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000021000200002100020])) (by decide +kernel)

theorem rowBound980 : RowSum cellPiece12 407 444 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x2b000260002b000260002b000260002c000250002c000250002c000250002c000250002c00025,
        0x28000270002900027000290002600029000260002a000260002a000260002a000260002a00026,
        0x2800028000270002800027])) (by decide +kernel)

theorem rowBound981 : RowSum cellPiece12 444 481 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250001d000260001d000260001d000260041d000260041d0002600c1d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000021000200002100020])) (by decide +kernel)

theorem rowBound982 : RowSum cellPiece12 481 518 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x2a000240002a000240002a000240002b000240002b000240002b000240002b000240002c00024,
        0x27000260002700025000280002500028000250002800025000290002500029000250002900024,
        0x2600026000260002700026])) (by decide +kernel)

theorem rowBound983 : RowSum cellPiece12 518 555 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250001d000260001d000260001d000260041d000260041d000260081d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000020000200002100020])) (by decide +kernel)

theorem rowBound984 : RowSum cellPiece12 555 592 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x290002300029000230002a000230002a000230002a000230002b000230002b000230002b00023,
        0x26000240002600024000260002400027000240002700024000280002400028000230002800023,
        0x2500025000250002600025])) (by decide +kernel)

theorem rowBound985 : RowSum cellPiece12 592 629 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250001d000260001d000260001d000260001d000260041d000260081d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000020000200002100020])) (by decide +kernel)

theorem rowBound986 : RowSum cellPiece12 629 666 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x28000220002900022000290002200029000220002a000220002a000220002a000220002a00022,
        0x25000230002500023000260002300026000230002700023000270002300027000230002800022,
        0x2400024000240002500024])) (by decide +kernel)

theorem rowBound987 : RowSum cellPiece12 666 703 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250001d000260001d000260001d000260001d000260041d000260081d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000020000200002100020])) (by decide +kernel)

theorem fileBound46 : RowSum cellPiece12 0 703 0x2beffffffffffffffffffff945a0f0
    0x2bf000000000000000000006ba5f23 :=
  ((((rowBound969.join rowBound970).join (rowBound971.join rowBound972)).join ((rowBound973.join
      rowBound974).join (rowBound975.join (rowBound976.join rowBound977)))).join (((rowBound978.join
      rowBound979).join (rowBound980.join (rowBound981.join rowBound982))).join ((rowBound983.join
      rowBound984).join (rowBound985.join (rowBound986.join rowBound987))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
