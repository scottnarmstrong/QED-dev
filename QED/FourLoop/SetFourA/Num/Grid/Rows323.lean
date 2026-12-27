/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 323

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6926 : RowSum cellPiece70 0 31 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b7000b6000b6000b6000b5000b6000b6000b6000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6927 : RowSum cellPiece70 31 62 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x1c0f01c0f0200f0200f0200f0200f0200f0200f0240e0240e0240e0280e0280e0280e02c0e0300e,
        0x200001a004170101401413014120181101c1001c1001c1001c100200f0200f0200f01c0f]))
        (by decide +kernel)

theorem rowBound6928 : RowSum cellPiece70 62 93 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b7000b6000b6000b6000b5000b6000b6000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6929 : RowSum cellPiece70 93 124 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x180f0180f0180f0180f0180f0180f01c0f01c0f0200e0200e0200e0200e0240e0240e0280e02c0e,
        0x200001a0001700c1400c130101201411018100181001810014100180f0180f0180f0180f]))
        (by decide +kernel)

theorem rowBound6930 : RowSum cellPiece70 124 155 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b7000b6000b6000b6000b5000b5000b6000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6931 : RowSum cellPiece70 155 186 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x180f0180f0180f0180f0180f0180f0180f0180f01c0e01c0e01c0e0200e0200e0200e0240e0280e,
        0x200001a000170081400c130101201011014100141001410014100180f0180f0180f0180f]))
        (by decide +kernel)

theorem rowBound6932 : RowSum cellPiece70 186 217 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 472 986 1676 77)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b7000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6933 : RowSum cellPiece70 217 248 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0140f0140f0180f0180f01c0e01c0e01c0e0200e0200e0240e0280e,
        0x200001a00017008140081300c1201011014100141001010010100140f0140f0140f0140f]))
        (by decide +kernel)

theorem rowBound6934 : RowSum cellPiece70 248 279 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1700 78)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b7000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6935 : RowSum cellPiece70 279 310 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0140f0140f0140f0140f01c0e01c0e01c0e01c0e0200e0200e0280e,
        0x200001a00017004140081300c1201011010100101001010010100140f0140f0140f0140f]))
        (by decide +kernel)

theorem rowBound6936 : RowSum cellPiece70 310 341 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1700 78)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b7000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6937 : RowSum cellPiece70 341 372 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0140f0140f0140f0140f0180e0180e01c0e01c0e01c0e0200e0240e,
        0x200001a0001700414008130081200c11010100101001010010100140f0140f0140f0140f]))
        (by decide +kernel)

theorem rowBound6938 : RowSum cellPiece70 372 403 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1700 78)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b7000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6939 : RowSum cellPiece70 403 434 0x1efffffffffffffffffffffb40c90
    0x1f0000000000000000000004bf373 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0140f0140f0140f0140f0180e0180e0180e01c0e01c0e0200e0240e,
        0x200001a0001700414008130081200c11010100101001010010100100f0100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6940 : RowSum cellPiece70 434 465 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1700 78)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b6000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6941 : RowSum cellPiece70 465 496 0x1efffffffffffffffffffffb40c90
    0x1f0000000000000000000004bf373 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0140f0140f0180e0180e0180e01c0e01c0e0200e0240e,
        0x200001a0001700414004130081200c11010100101000c1000c100100f0100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6942 : RowSum cellPiece70 496 527 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1700 78)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem rowBound6943 : RowSum cellPiece70 527 558 0x1efffffffffffffffffffffb40c90
    0x1f0000000000000000000004bf373 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 35)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0140f0140f0180e0180e0180e01c0e0200e0240e,
        0x200001a0001600414004130081200c110101000c1000c1000c1000c100100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6944 : RowSum cellPiece70 558 589 0x1efffffffffffffffffffffb40c8f
    0x1f0000000000000000000004bf372 :=
  rowCheck_sound constants272_valid (E := rowFormat 480 1002 1700 78)
    (hints := (join 320
        [0xb5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5000b5,
        0xc0000bb000b9000b7000b6000b6000b6000b5000b5000b5000b5000b5000b5000b5000b5]))
        (by decide +kernel)

theorem fileBound323 : RowSum cellPiece70 0 589 0x24cffffffffffffffffffffa5ceea0
    0x24d000000000000000000005a31179 :=
  ((((rowBound6926.join rowBound6927).join (rowBound6928.join rowBound6929)).join
      ((rowBound6930.join rowBound6931).join (rowBound6932.join (rowBound6933.join
      rowBound6934)))).join (((rowBound6935.join rowBound6936).join (rowBound6937.join
      (rowBound6938.join rowBound6939))).join ((rowBound6940.join rowBound6941).join
      (rowBound6942.join (rowBound6943.join rowBound6944))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
