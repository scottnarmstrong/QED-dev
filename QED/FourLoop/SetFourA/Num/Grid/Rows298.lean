/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 298

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6460 : RowSum cellPiece68 0 32 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1587 73)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000ab000aa000a9000a9000a9000a9000a9000a9000a9000a9000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6461 : RowSum cellPiece68 32 64 0x1ffffffffffffffffffffffb480dd
    0x200000000000000000000004b7f78 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x200f0200f0200f0200f0200f0200f0200f0200f0240e0240e0240e0280e0280e0280e02c0e0300e,
        0x200001a0081700c150141301412018110181101c1001c1001c1001c100200f0200f0200f0200f]))
        (by decide +kernel)

theorem rowBound6462 : RowSum cellPiece68 64 96 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000ab000aa000a9000a9000a9000a8000a9000a9000a9000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6463 : RowSum cellPiece68 96 128 0x1ffffffffffffffffffffffb48115
    0x200000000000000000000004b7fb0 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x180f0180f0180f0180f0180f01c0f01c0f01c0f0200e0200e0200e0200e0240e0240e0280e02c0e,
        0x200001a000170081501013010120141101411018100181001810014100180f0180f0180f0180f]))
        (by decide +kernel)

theorem rowBound6464 : RowSum cellPiece68 128 160 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 448 938 1587 73)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000ab000aa000a9000a9000a9000a8000a9000a9000a9000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6465 : RowSum cellPiece68 160 192 0x1ffffffffffffffffffffffb4814d
    0x200000000000000000000004b7fe8 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x180f0180f0180f0180f0180f0180f0180f0180f01c0e01c0e0200e0200e0200e0240e0240e0280e,
        0x200001a000170041500c13010120101101011014100141001410014100180f0180f0180f0180f]))
        (by decide +kernel)

theorem rowBound6466 : RowSum cellPiece68 192 224 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000ab000aa000a9000a9000a9000a8000a8000a9000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6467 : RowSum cellPiece68 224 256 0x1ffffffffffffffffffffffb48185
    0x200000000000000000000004b8020 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0140f0180f0180f01c0e01c0e01c0e01c0e0200e0200e0240e0280e,
        0x200001a00017004150081300c120101101011014100141001010010100140f0140f0140f0140f]))
        (by decide +kernel)

theorem rowBound6468 : RowSum cellPiece68 256 288 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000ab000aa000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6469 : RowSum cellPiece68 288 320 0x1ffffffffffffffffffffffb481bc
    0x200000000000000000000004b8057 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0140f0140f0140f0180e01c0e01c0e01c0e01c0e0200e0200e0280e,
        0x200001a00017000150081300c120101100c11010100101001010010100140f0140f0140f0140f]))
        (by decide +kernel)

theorem rowBound6470 : RowSum cellPiece68 320 352 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000aa000aa000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6471 : RowSum cellPiece68 352 384 0x1ffffffffffffffffffffffb481f4
    0x200000000000000000000004b808f :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0140f0140f0140f0140f0180e01c0e01c0e01c0e0200e0200e0240e,
        0x200001a00017000150081300c1200c1100c11010100101001010010100140f0140f0140f0140f]))
        (by decide +kernel)

theorem rowBound6472 : RowSum cellPiece68 384 416 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000aa000aa000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6473 : RowSum cellPiece68 416 448 0x1ffffffffffffffffffffffb4822c
    0x200000000000000000000004b80c7 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0140f0140f0140f0140f0140f0180e0180e01c0e01c0e01c0e0200e0240e,
        0x200001a0001700015008130081200c1100c11010100101001010010100100f0100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6474 : RowSum cellPiece68 448 480 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000aa000aa000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6475 : RowSum cellPiece68 480 512 0x1ffffffffffffffffffffffb48263
    0x200000000000000000000004b80fe :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0140f0140f0180e0180e0180e01c0e01c0e0200e0240e,
        0x200001a0001700015004130081200c1100c11010100101000c1000c100100f0100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6476 : RowSum cellPiece68 512 544 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000aa000aa000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6477 : RowSum cellPiece68 544 576 0x1ffffffffffffffffffffffb4829a
    0x200000000000000000000004b8135 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e0180e01c0e01c0e0200e0240e,
        0x200001a0001700015004130081200c1100c1100c1000c1000c1000c100100f0100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6478 : RowSum cellPiece68 576 608 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000aa000a9000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6479 : RowSum cellPiece68 608 640 0x1ffffffffffffffffffffffb482d1
    0x200000000000000000000004b816c :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e0180e01c0e01c0e0240e,
        0x200001a0001700015004130081200c110081100c1000c1000c1000c100100f0100f0100f0100f]))
        (by decide +kernel)

theorem fileBound298 : RowSum cellPiece68 0 640 0x27fffffffffffffffffffffa1a196c
    0x280000000000000000000005e5fd88 :=
  ((((rowBound6460.join rowBound6461).join (rowBound6462.join (rowBound6463.join
      rowBound6464))).join ((rowBound6465.join rowBound6466).join (rowBound6467.join
      (rowBound6468.join rowBound6469)))).join (((rowBound6470.join rowBound6471).join
      (rowBound6472.join (rowBound6473.join rowBound6474))).join ((rowBound6475.join
      rowBound6476).join (rowBound6477.join (rowBound6478.join rowBound6479))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
