/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 12, part 48

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound1007 : RowSum cellPiece12 1406 1443 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000250001d000250001d000260001d000260001d000260001d000260001d000260041d,
        0x210001f000210001f000220001f000220001e000230001e000230001e000240001e000240001e,
        0x200002000020000210001f])) (by decide +kernel)

theorem rowBound1008 : RowSum cellPiece12 1443 1480 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000260001e000260001e000260001e000270001e000270001e000270001e000270001e,
        0x22000200002200020000230001f000230001f000230001f000240001f000240001f000250001e,
        0x2100021000200002100020])) (by decide +kernel)

theorem rowBound1009 : RowSum cellPiece12 1480 1517 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000250001d000250001d000260001d000260001d000260001d000260001d000260041d,
        0x210001f000210001f000220001f000220001e000230001e000230001e000240001e000240001e,
        0x200002000020000210001f])) (by decide +kernel)

theorem rowBound1010 : RowSum cellPiece12 1517 1554 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000260001e000260001e000260001e000270001e000270001e000270001e,
        0x2200020000220001f000220001f000230001f000230001f000240001f000240001e000250001e,
        0x2100021000200002100020])) (by decide +kernel)

theorem rowBound1011 : RowSum cellPiece12 1554 1591 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000250001d000250001d000260001d000260001d000260001d000260001d000260041d,
        0x210001f000210001f000220001f000220001e000230001e000230001e000240001e000240001e,
        0x200002000020000210001f])) (by decide +kernel)

theorem rowBound1012 : RowSum cellPiece12 1591 1628 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000260001e000260001e000260001e000270001e000270001e000270001e,
        0x2200020000220001f000220001f000230001f000230001f000240001f000240001e000240001e,
        0x2100021000200002100020])) (by decide +kernel)

theorem rowBound1013 : RowSum cellPiece12 1628 1665 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000250001d000250001d000260001d000260001d000260001d000260001d000260041d,
        0x210001f000210001f000220001f000220001e000230001e000230001e000240001e000240001e,
        0x200002000020000210001f])) (by decide +kernel)

theorem rowBound1014 : RowSum cellPiece12 1665 1702 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000260001e000260001e000260001e000260001e000270001d000270041d,
        0x2100020000220001f000220001f000230001f000230001f000240001e000240001e000240001e,
        0x2000021000200002100020])) (by decide +kernel)

theorem rowBound1015 : RowSum cellPiece12 1702 1739 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000250001d000250001d000260001d000260001d000260001d000260001d000260041d,
        0x210001f000210001f000220001f000220001e000230001e000230001e000240001e000240001e,
        0x200002000020000210001f])) (by decide +kernel)

theorem rowBound1016 : RowSum cellPiece12 1739 1776 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000260001e000260001e000260001e000260001d000270001d000270041d,
        0x210001f000220001f000220001f000230001f000230001f000230001e000240001e000240001e,
        0x2000021000200002100020])) (by decide +kernel)

theorem rowBound1017 : RowSum cellPiece12 1776 1813 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000250001d000250001d000260001d000260001d000260001d000260001d000260041d,
        0x210001f000210001f000220001f000220001e000230001e000230001e000240001e000240001e,
        0x200002000020000210001f])) (by decide +kernel)

theorem rowBound1018 : RowSum cellPiece12 1813 1850 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250001e000260001e000260001d000260001d000270001d000270041d,
        0x210001f000220001f000220001f000230001f000230001e000230001e000240001e000240001e,
        0x2000021000200002100020])) (by decide +kernel)

theorem rowBound1019 : RowSum cellPiece12 1850 1887 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000250001d000250001d000260001d000260001d000260001d000260001d000260041d,
        0x210001f000210001f000220001f000220001e000230001e000230001e000240001e000240001e,
        0x200002000020000210001f])) (by decide +kernel)

theorem rowBound1020 : RowSum cellPiece12 1887 1924 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250001e000260001d000260001d000260001d000260001d000270041d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000021000200002100020])) (by decide +kernel)

theorem rowBound1021 : RowSum cellPiece12 1924 1961 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000250001e000250001d000260001d000260001d000260001d000260001d000260041d,
        0x210001f000220001f000220001f000220001e000230001e000230001e000240001e000240001e,
        0x200002000020000210001f])) (by decide +kernel)

theorem rowBound1022 : RowSum cellPiece12 1961 1998 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250001e000260001d000260001d000260001d000260001d000270041d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000021000200002100020])) (by decide +kernel)

theorem rowBound1023 : RowSum cellPiece12 1998 2035 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000250001e000250001d000260001d000260001d000260001d000260001d000260041d,
        0x210001f000220001f000220001f000220001e000230001e000230001e000240001e000240001e,
        0x200002000020000210001f])) (by decide +kernel)

theorem rowBound1024 : RowSum cellPiece12 2035 2072 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x250001e000250001e000250001d000260001d000260001d000260001d000260001d000260041d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000020000200002100020])) (by decide +kernel)

theorem rowBound1025 : RowSum cellPiece12 2072 2109 0x24fffffffffffffffffffffa55950
    0x250000000000000000000005aa6b1 :=
  rowCheck_sound constants160_valid (E := rowFormat 192 426 704 32)
    (hints := (join 320
        [0x240001e000250001e000250001d000260001d000260001d000260001d000260001d000260041d,
        0x210001f000220001f000220001f000220001f000230001e000230001e000240001e000240001e,
        0x2000020000200002100020])) (by decide +kernel)

theorem fileBound48 : RowSum cellPiece12 1406 2109 0x2beffffffffffffffffffff945a0f0
    0x2bf000000000000000000006ba5f23 :=
  ((((rowBound1007.join rowBound1008).join (rowBound1009.join rowBound1010)).join
      ((rowBound1011.join rowBound1012).join (rowBound1013.join (rowBound1014.join
      rowBound1015)))).join (((rowBound1016.join rowBound1017).join (rowBound1018.join
      (rowBound1019.join rowBound1020))).join ((rowBound1021.join rowBound1022).join
      (rowBound1023.join (rowBound1024.join rowBound1025))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
