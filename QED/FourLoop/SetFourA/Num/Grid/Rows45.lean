/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 11, part 45

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound961 : RowSum cellPiece11 2205 2250 0x2cfffffffffffffffffffff9b5561
    0x2d0000000000000000000006fab6a :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 29)
    (hints := (join 320
        [0x250001e000260001e000260001e000260001d000260001d000260001d000270001d000270081d,
        0x220001f000230001f000230001e000230001e000240001e000240001e000250001e000250001e,
        0x20000210002000021000200002100020000210001f000220001f000220001f])) (by decide +kernel)

theorem rowBound962 : RowSum cellPiece11 2250 2295 0x2cfffffffffffffffffffffa50546
    0x2d000000000000000000000795b4f :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 29)
    (hints := (join 320
        [0x250001d000250001d000260001d000260001d000260001d000260001d000260001d000260081d,
        0x220001f000230001e000230001e000230001e000240001e000240001e000240001e000250001e,
        0x2000020000200002100020000210001f000210001f000220001f000220001f])) (by decide +kernel)

theorem rowBound963 : RowSum cellPiece11 2295 2340 0x2cfffffffffffffffffffff9c6036
    0x2d00000000000000000000070b63f :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 29)
    (hints := (join 320
        [0x250001e000250001e000260001d000260001d000260001d000260001d000260001d000270081d,
        0x220001f000230001f000230001e000230001e000240001e000240001e000240001e000250001e,
        0x2000021000200002100020000210001f000210001f000220001f000220001f])) (by decide +kernel)

theorem rowBound964 : RowSum cellPiece11 2340 2385 0x2cfffffffffffffffffffffa354e4
    0x2d00000000000000000000077aaed :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 29)
    (hints := (join 320
        [0x250001d000250001d000260001d000260001d000260001d000260001d000260001d000260081d,
        0x220001f000230001e000230001e000230001e000240001e000240001e000240001e000250001e,
        0x2000020000200002100020000210001f000210001f000220001f000220001f])) (by decide +kernel)

theorem rowBound965 : RowSum cellPiece11 2385 2430 0x2cfffffffffffffffffffff9d89cf
    0x2d00000000000000000000071dfd8 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 29)
    (hints := (join 320
        [0x250001e000250001d000260001d000260001d000260001d000260001d000260001d000270081d,
        0x220001f000230001e000230001e000230001e000240001e000240001e000240001e000250001e,
        0x2000020000200002100020000210001f000210001f000220001f000220001f])) (by decide +kernel)

theorem rowBound966 : RowSum cellPiece11 2430 2475 0x2cfffffffffffffffffffffa1b9dd
    0x2d000000000000000000000760fe6 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 29)
    (hints := (join 320
        [0x250001d000250001d000260001d000260001d000260001d000260001d000260001d000260081d,
        0x220001f000230001e000230001e000230001e000240001e000240001e000240001e000250001e,
        0x2000020000200002100020000210001f000210001f000220001f000220001f])) (by decide +kernel)

theorem rowBound967 : RowSum cellPiece11 2475 2520 0x2cfffffffffffffffffffff9ed20a
    0x2d000000000000000000000732813 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 29)
    (hints := (join 320
        [0x250001e000250001d000260001d000260001d000260001d000260001d000260001d000260081d,
        0x220001f000230001e000230001e000230001e000240001e000240001e000240001e000250001e,
        0x2000020000200002100020000210001f000210001f000220001f000220001f])) (by decide +kernel)

theorem rowBound968 : RowSum cellPiece11 2520 2565 0x2cfffffffffffffffffffffa037fe
    0x2d000000000000000000000748e07 :=
  rowCheck_sound constants144_valid (E := rowFormat 176 394 640 29)
    (hints := (join 320
        [0x250001e000250001d000260001d000260001d000260001d000260001d000260001d000260081d,
        0x220001f000230001e000230001e000230001e000240001e000240001e000240001e000250001e,
        0x2000020000200002100020000210001f000210001f000220001f000220001f])) (by decide +kernel)

theorem fileBound45 : RowSum cellPiece11 2205 2565 0x167ffffffffffffffffffffcfe5d75
    0x168000000000000000000003a10dbd :=
  (((rowBound961.join rowBound962).join (rowBound963.join rowBound964)).join ((rowBound965.join
      rowBound966).join (rowBound967.join rowBound968))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
