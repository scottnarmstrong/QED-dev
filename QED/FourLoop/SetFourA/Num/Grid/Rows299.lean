/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 299

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6480 : RowSum cellPiece68 640 672 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000aa000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6481 : RowSum cellPiece68 672 704 0x1ffffffffffffffffffffffb48308
    0x200000000000000000000004b81a3 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0180e0180e0180e01c0e01c0e0240e,
        0x200001a0001700015004130081200c110081100c1000c1000c1000c100100f0100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6482 : RowSum cellPiece68 704 736 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1563 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000aa000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6483 : RowSum cellPiece68 736 768 0x1ffffffffffffffffffffffb4833f
    0x200000000000000000000004b81da :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e01c0e01c0e0200e,
        0x200001a00017000150041300812008110081100c1000c1000c1000c100100f0100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6484 : RowSum cellPiece68 768 800 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000aa000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6485 : RowSum cellPiece68 800 832 0x1ffffffffffffffffffffffb48375
    0x200000000000000000000004b8210 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0180e0180e0180e01c0e0200e,
        0x200001a00017000150041300812008110081100c1000c1000c1000c100100f0100f0100f0100f]))
        (by decide +kernel)

theorem rowBound6486 : RowSum cellPiece68 832 864 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8,
        0xb3000ae000ac000aa000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6487 : RowSum cellPiece68 864 896 0x1ffffffffffffffffffffffb483ab
    0x200000000000000000000004b8246 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0xc0f00c0f0100f0100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e01c0e0200e,
        0x200001a00017000150041300412008110081100c1000c1000c1000c100100f0100f00c0f00c0f]))
        (by decide +kernel)

theorem rowBound6488 : RowSum cellPiece68 896 928 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb3000ae000ac000aa000a9000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6489 : RowSum cellPiece68 928 960 0x1ffffffffffffffffffffffb483e1
    0x200000000000000000000004b827c :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0100f0140f0140f0180e01c0e0200e,
        0x200001a00017000150041300412008110081100c1000c1000c1000c1000c0f00c0f00c0f00c0f]))
        (by decide +kernel)

theorem rowBound6490 : RowSum cellPiece68 960 992 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb3000ae000ac000aa000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6491 : RowSum cellPiece68 992 1024 0x1ffffffffffffffffffffffb48416
    0x200000000000000000000004b82b1 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0100f0140f0140f01c0e0200e,
        0x200001a00017000150041300412008110081100c1000c1000c100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6492 : RowSum cellPiece68 1024 1056 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 72)
    (hints := (join 320
        [0xa8000a8000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ae000ab000aa000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6493 : RowSum cellPiece68 1056 1088 0x1ffffffffffffffffffffffb4844b
    0x200000000000000000000004b82e6 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x81000c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x200001a00017000150001300412008110081100c1000c10008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6494 : RowSum cellPiece68 1088 1120 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 72)
    (hints := (join 320
        [0xa8000a8000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ae000ab000aa000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6495 : RowSum cellPiece68 1120 1152 0x1ffffffffffffffffffffffb48480
    0x200000000000000000000004b831b :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x8100081000c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x200001a00017000150001300412008110081100c1000c10008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6496 : RowSum cellPiece68 1152 1184 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 72)
    (hints := (join 320
        [0xa8000a8000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ae000ab000aa000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6497 : RowSum cellPiece68 1184 1216 0x1ffffffffffffffffffffffb484b5
    0x200000000000000000000004b8350 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x200001a00017000150001300412008110081100c1000810008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6498 : RowSum cellPiece68 1216 1248 0x1ffffffffffffffffffffffb480b3
    0x200000000000000000000004b7f4e :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1562 72)
    (hints := (join 320
        [0xa7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7000a7,
        0xb2000ad000ab000aa000a9000a9000a8000a8000a8000a8000a8000a8000a8000a8000a8000a8]))
        (by decide +kernel)

theorem rowBound6499 : RowSum cellPiece68 1248 1280 0x1ffffffffffffffffffffffb484e9
    0x200000000000000000000004b8384 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x200001a00017000150001300412008110081100c1000810008100081000810008100081000810]))
        (by decide +kernel)

theorem fileBound299 : RowSum cellPiece68 640 1280 0x27fffffffffffffffffffffa1a2ec5
    0x280000000000000000000005e612e1 :=
  ((((rowBound6480.join rowBound6481).join (rowBound6482.join (rowBound6483.join
      rowBound6484))).join ((rowBound6485.join rowBound6486).join (rowBound6487.join
      (rowBound6488.join rowBound6489)))).join (((rowBound6490.join rowBound6491).join
      (rowBound6492.join (rowBound6493.join rowBound6494))).join ((rowBound6495.join
      rowBound6496).join (rowBound6497.join (rowBound6498.join rowBound6499))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
