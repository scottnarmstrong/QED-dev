/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 13, part 49

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1026 : RowSum cellPiece13 0 29 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240041e000240041e000250041e000250041e0002600c1d0002600c1d000260101d000270141d,
        0x200002100020000210001f000220001f000220001f000230001f000230041e])) (by decide +kernel)

theorem rowBound1027 : RowSum cellPiece13 29 58 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x3b000370003c000370003c000370003d000370003d000370003d000370003d000370003e00037,
        0x39000390003900039000380003a000380003a000380003b000380003b00037])) (by decide +kernel)

theorem rowBound1028 : RowSum cellPiece13 58 87 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260081d000260081d0002600c1d000270101d,
        0x200002100020000210001f000220001f000220001f000230001f000230001e])) (by decide +kernel)

theorem rowBound1029 : RowSum cellPiece13 87 116 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x34000300003500030000350003000035000300003600030000360002f000360002f000360002f,
        0x32000320003100032000310003300031000330003100033000300003400030])) (by decide +kernel)

theorem rowBound1030 : RowSum cellPiece13 116 145 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260041d000260041d000260081d0002700c1d,
        0x200002100020000210001f000220001f000220001f000230001f000230001e])) (by decide +kernel)

theorem rowBound1031 : RowSum cellPiece13 145 174 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x300002c000310002c000310002c000320002c000320002c000320002c000320002c000320002c,
        0x2e0002e0002d0002e0002d0002f0002d0002f0002d000300002c000300002c])) (by decide +kernel)

theorem rowBound1032 : RowSum cellPiece13 174 203 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260001d000260041d000260081d0002600c1d,
        0x200002100020000210001f000220001f000220001f000230001f000230001e])) (by decide +kernel)

theorem rowBound1033 : RowSum cellPiece13 203 232 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2e0002a0002e000290002f000290002f000290002f00029000300002900030000290003000029,
        0x2b0002b0002b0002c0002b0002c0002a0002d0002a0002d0002a0002d0002a])) (by decide +kernel)

theorem rowBound1034 : RowSum cellPiece13 232 261 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260001d000260041d000260041d000260081d,
        0x200002100020000210001f000220001f000220001f000230001e000230001e])) (by decide +kernel)

theorem rowBound1035 : RowSum cellPiece13 261 290 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2c000280002c000270002d000270002d000270002d000270002e000270002e000270002e00027,
        0x2900029000290002a000290002a000280002b000280002b000280002b00028])) (by decide +kernel)

theorem rowBound1036 : RowSum cellPiece13 290 319 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260001d000260001d000260041d000260081d,
        0x200002100020000210001f000220001f000220001f000230001e000230001e])) (by decide +kernel)

theorem rowBound1037 : RowSum cellPiece13 319 348 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants176_valid (E := rowFormat 208 458 768 34)
    (hints := (join 320
        [0x2a000260002b000260002b000260002b000260002c000250002c000250002c000250002c00025,
        0x28000280002700028000270002900027000290002600029000260002a00026])) (by decide +kernel)

theorem rowBound1038 : RowSum cellPiece13 348 377 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260001d000260001d000260041d000260081d,
        0x200002100020000210001f000220001f000220001f000230001e000230001e])) (by decide +kernel)

theorem rowBound1039 : RowSum cellPiece13 377 406 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x290002500029000240002a000240002a000240002b000240002b000240002b000240002c00024,
        0x26000270002600027000260002700025000280002500028000250002800025])) (by decide +kernel)

theorem rowBound1040 : RowSum cellPiece13 406 435 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260001d000260001d000260001d000260081d,
        0x200002100020000210001f000220001f000220001f000230001e000230001e])) (by decide +kernel)

theorem rowBound1041 : RowSum cellPiece13 435 464 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x2800023000290002300029000230002a000230002a000230002a000230002b000230002b00023,
        0x25000250002500026000250002600024000260002400027000240002700024])) (by decide +kernel)

theorem rowBound1042 : RowSum cellPiece13 464 493 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260001d000260001d000260001d000260081d,
        0x200002100020000210001f000220001f000220001f000230001e000230001e])) (by decide +kernel)

theorem rowBound1043 : RowSum cellPiece13 493 522 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x270002300028000220002800022000290002200029000220002a000220002a000220002a00022,
        0x24000240002400025000240002500023000260002300026000230002700023])) (by decide +kernel)

theorem rowBound1044 : RowSum cellPiece13 522 551 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002100020000210001f000220001f000220001f000230001e000230001e])) (by decide +kernel)

theorem rowBound1045 : RowSum cellPiece13 551 580 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x2700022000270002200028000210002800021000290002100029000210002a000210002a00021,
        0x23000240002300024000230002500022000250002200026000220002600022])) (by decide +kernel)

theorem rowBound1046 : RowSum cellPiece13 580 609 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002100020000210001f000210001f000220001f000230001e000230001e])) (by decide +kernel)

theorem rowBound1047 : RowSum cellPiece13 609 638 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x26000210002700021000270002100028000210002800020000290002000029000200002900020,
        0x23000230002300024000220002400022000250002200025000210002600021])) (by decide +kernel)

theorem rowBound1048 : RowSum cellPiece13 638 667 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002100020000210001f000210001f000220001f000230001e000230001e])) (by decide +kernel)

theorem rowBound1049 : RowSum cellPiece13 667 696 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x26000200002700020000270002000028000200002800020000280002000029000200002900020,
        0x23000230002200023000220002400021000240002100025000210002500021])) (by decide +kernel)

theorem rowBound1050 : RowSum cellPiece13 696 725 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002100020000210001f000210001f000220001f000230001e000230001e])) (by decide +kernel)

theorem rowBound1051 : RowSum cellPiece13 725 754 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x2600020000260002000027000200002700020000280001f000280001f000280001f000290001f,
        0x22000230002200023000210002400021000240002100025000210002500020])) (by decide +kernel)

theorem rowBound1052 : RowSum cellPiece13 754 783 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002100020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1053 : RowSum cellPiece13 783 812 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x25000200002600020000260001f000270001f000270001f000280001f000280001f000280001f,
        0x22000220002200023000210002300021000240002000024000200002500020])) (by decide +kernel)

theorem rowBound1054 : RowSum cellPiece13 812 841 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002100020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1055 : RowSum cellPiece13 841 870 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001f000260001f000260001f000270001f000270001f000280001f000280001f000280001f,
        0x22000220002100023000210002300021000230002000024000200002500020])) (by decide +kernel)

theorem rowBound1056 : RowSum cellPiece13 870 899 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002100020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1057 : RowSum cellPiece13 899 928 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001f000250001f000260001f000260001f000270001f000270001f000280001e000280001e,
        0x2100022000210002200021000230002000023000200002400020000240001f])) (by decide +kernel)

theorem rowBound1058 : RowSum cellPiece13 928 957 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002100020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1059 : RowSum cellPiece13 957 986 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001f000250001f000260001f000260001f000270001e000270001e000270001e000280001e,
        0x2100022000210002200020000230002000023000200002400020000240001f])) (by decide +kernel)

theorem rowBound1060 : RowSum cellPiece13 986 1015 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002100020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1061 : RowSum cellPiece13 1015 1044 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001f000250001f000260001f000260001e000270001e000270001e000270001e000270001e,
        0x210002100021000220002000022000200002300020000230001f000240001f])) (by decide +kernel)

theorem rowBound1062 : RowSum cellPiece13 1044 1073 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002000020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1063 : RowSum cellPiece13 1073 1102 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001f000250001f000250001e000260001e000260001e000270001e000270001e000270001e,
        0x21000210002000022000200002200020000230001f000230001f000240001f])) (by decide +kernel)

theorem rowBound1064 : RowSum cellPiece13 1102 1131 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002000020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1065 : RowSum cellPiece13 1131 1160 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001f000250001e000250001e000260001e000260001e000270001e000270001e000270001e,
        0x21000210002000022000200002200020000230001f000230001f000240001f])) (by decide +kernel)

theorem rowBound1066 : RowSum cellPiece13 1160 1189 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002000020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1067 : RowSum cellPiece13 1189 1218 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000250001e000250001e000260001e000260001e000260001e000270001e000270001e,
        0x21000210002000021000200002200020000220001f000230001f000240001f])) (by decide +kernel)

theorem rowBound1068 : RowSum cellPiece13 1218 1247 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260041d,
        0x200002000020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1069 : RowSum cellPiece13 1247 1276 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000250001e000250001e000260001e000260001e000260001e000270001e000270001e,
        0x2100021000200002100020000220001f000220001f000230001f000230001f])) (by decide +kernel)

theorem rowBound1070 : RowSum cellPiece13 1276 1305 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260001d,
        0x200002000020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1071 : RowSum cellPiece13 1305 1334 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260001e000260001e000270001e000270001d,
        0x2000021000200002100020000220001f000220001f000230001f000230001e])) (by decide +kernel)

theorem rowBound1072 : RowSum cellPiece13 1334 1363 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260001d,
        0x200002000020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1073 : RowSum cellPiece13 1363 1392 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260001e000260001d000260001d000270001d,
        0x2000021000200002100020000220001f000220001f000230001f000230001e])) (by decide +kernel)

theorem rowBound1074 : RowSum cellPiece13 1392 1421 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260001d,
        0x200002000020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1075 : RowSum cellPiece13 1421 1450 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260001e000260001d000260001d000270001d,
        0x2000021000200002100020000220001f000220001f000230001f000230001e])) (by decide +kernel)

theorem rowBound1076 : RowSum cellPiece13 1450 1479 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260001d,
        0x200002000020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1077 : RowSum cellPiece13 1479 1508 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260001d000260001d000260001d000270001d,
        0x200002100020000210001f000220001f000220001f000230001f000230001e])) (by decide +kernel)

theorem rowBound1078 : RowSum cellPiece13 1508 1537 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260001d,
        0x200002100020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1079 : RowSum cellPiece13 1537 1566 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001e000260001d000260001d000260001d000260001d,
        0x200002100020000210001f000220001f000220001f000230001f000230001e])) (by decide +kernel)

theorem rowBound1080 : RowSum cellPiece13 1566 1595 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260001d,
        0x200002100020000210001f000210001f000220001f000220001e000230001e])) (by decide +kernel)

theorem rowBound1081 : RowSum cellPiece13 1595 1624 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260001d,
        0x200002100020000210001f000220001f000220001f000230001e000230001e])) (by decide +kernel)

theorem rowBound1082 : RowSum cellPiece13 1624 1653 0x1cffffffffffffffffffffff035d0
    0x1d0000000000000000000000fca31 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000240001e000250001e000250001d000260001d000260001d000260001d000260001d,
        0x200002100020000210001f000210001f000220001f000230001e000230001e])) (by decide +kernel)

theorem fileBound49 : RowSum cellPiece13 0 1653 0x674ffffffffffffffffffffc7bfb50
    0x6750000000000000000000038404e9 :=
  (((((rowBound1026.join (rowBound1027.join rowBound1028)).join ((rowBound1029.join
      rowBound1030).join (rowBound1031.join rowBound1032))).join ((rowBound1033.join
      (rowBound1034.join rowBound1035)).join ((rowBound1036.join rowBound1037).join
      (rowBound1038.join rowBound1039)))).join (((rowBound1040.join (rowBound1041.join
      rowBound1042)).join ((rowBound1043.join rowBound1044).join (rowBound1045.join
      rowBound1046))).join ((rowBound1047.join (rowBound1048.join rowBound1049)).join
      ((rowBound1050.join rowBound1051).join (rowBound1052.join rowBound1053))))).join
      ((((rowBound1054.join (rowBound1055.join rowBound1056)).join ((rowBound1057.join
      rowBound1058).join (rowBound1059.join rowBound1060))).join ((rowBound1061.join
      (rowBound1062.join rowBound1063)).join ((rowBound1064.join rowBound1065).join
      (rowBound1066.join rowBound1067)))).join (((rowBound1068.join (rowBound1069.join
      rowBound1070)).join ((rowBound1071.join rowBound1072).join (rowBound1073.join
      rowBound1074))).join (((rowBound1075.join rowBound1076).join (rowBound1077.join
      rowBound1078)).join ((rowBound1079.join rowBound1080).join (rowBound1081.join
      rowBound1082)))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
