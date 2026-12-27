/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 301

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6520 : RowSum cellPiece68 1920 1952 0x1ffffffffffffffffffffffb480b5
    0x200000000000000000000004b7f50 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1560 72)
    (hints := (join 320
        [0xa6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xb1000ac000aa000a9000a8000a7000a7000a7000a7000a7000a7000a7000a7000a6000a6000a6]))
        (by decide +kernel)

theorem rowBound6521 : RowSum cellPiece68 1952 1984 0x1ffffffffffffffffffffffb48725
    0x200000000000000000000004b85c0 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c1000c1000c1000c10010100101001810,
        0x200001a0001700015000130041200412004110041100411008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6522 : RowSum cellPiece68 1984 2016 0x1ffffffffffffffffffffffb480b5
    0x200000000000000000000004b7f50 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1560 72)
    (hints := (join 320
        [0xa6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xb1000ac000aa000a8000a8000a7000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6]))
        (by decide +kernel)

theorem rowBound6523 : RowSum cellPiece68 2016 2048 0x1ffffffffffffffffffffffb4875a
    0x200000000000000000000004b85f5 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c1000c1000c1000c10010100101001810,
        0x200001a0001700015000130041200412004110041100411008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6524 : RowSum cellPiece68 2048 2080 0x1ffffffffffffffffffffffb480b6
    0x200000000000000000000004b7f51 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1560 72)
    (hints := (join 320
        [0xa6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xb1000ac000aa000a8000a7000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6]))
        (by decide +kernel)

theorem rowBound6525 : RowSum cellPiece68 2080 2112 0x1ffffffffffffffffffffffb4878f
    0x200000000000000000000004b862a :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x810008100081000810008100081000810008100081000c1000c1000c1000c10010100101001810,
        0x200001a0001700015000130041200412004110041100411008100081000810008100081000810]))
        (by decide +kernel)

theorem rowBound6526 : RowSum cellPiece68 2112 2144 0x1ffffffffffffffffffffffb480b6
    0x200000000000000000000004b7f51 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1560 72)
    (hints := (join 320
        [0xa6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6,
        0xb1000ac000aa000a8000a7000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6]))
        (by decide +kernel)

theorem rowBound6527 : RowSum cellPiece68 2144 2176 0x1ffffffffffffffffffffffb487c6
    0x200000000000000000000004b8661 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x411004110081000810008100081000810008100081000c1000c1000c1000c10010100101001810,
        0x200001a0001700015000130041200412004110041100411004110081000810008100081000411]))
        (by decide +kernel)

theorem rowBound6528 : RowSum cellPiece68 2176 2208 0x1ffffffffffffffffffffffb480b6
    0x200000000000000000000004b7f51 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1559 72)
    (hints := (join 320
        [0xa6000a6000a6000a6000a6000a6000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5,
        0xb1000ac000aa000a8000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6]))
        (by decide +kernel)

theorem rowBound6529 : RowSum cellPiece68 2208 2240 0x1ffffffffffffffffffffffb487fc
    0x200000000000000000000004b8697 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x411004110041100411004110081000810008100081000c1000c1000c1000c10010100101001810,
        0x200001a0001700015000130041200412000120041100411004110041100810004110041100411]))
        (by decide +kernel)

theorem rowBound6530 : RowSum cellPiece68 2240 2272 0x1ffffffffffffffffffffffb480b7
    0x200000000000000000000004b7f52 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1559 72)
    (hints := (join 320
        [0xa6000a6000a6000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5,
        0xb0000ac000a9000a8000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6]))
        (by decide +kernel)

theorem rowBound6531 : RowSum cellPiece68 2272 2304 0x1ffffffffffffffffffffffb48834
    0x200000000000000000000004b86cf :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x411004110041100411004110041100411008100081000c1000c1000c1000c10010100101001810,
        0x200001a0001700015000130041200412000120041100411004110041100411004110041100411]))
        (by decide +kernel)

theorem rowBound6532 : RowSum cellPiece68 2304 2336 0x1ffffffffffffffffffffffb480b7
    0x200000000000000000000004b7f52 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1559 72)
    (hints := (join 320
        [0xa5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5,
        0xb0000ab000a9000a8000a7000a7000a6000a6000a6000a6000a6000a6000a6000a6000a6000a6]))
        (by decide +kernel)

theorem rowBound6533 : RowSum cellPiece68 2336 2368 0x1ffffffffffffffffffffffb4886c
    0x200000000000000000000004b8707 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x411004110041100411004110041100411004110041100c1000c1000c1000c10010100101001810,
        0x200001a0001700015000130041200412000120041100411004110041100411004110041100411]))
        (by decide +kernel)

theorem rowBound6534 : RowSum cellPiece68 2368 2400 0x1ffffffffffffffffffffffb480b8
    0x200000000000000000000004b7f53 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1559 72)
    (hints := (join 320
        [0xa5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5,
        0xb0000ab000a9000a8000a7000a6000a6000a6000a6000a6000a6000a6000a6000a5000a5000a5]))
        (by decide +kernel)

theorem rowBound6535 : RowSum cellPiece68 2400 2432 0x1ffffffffffffffffffffffb488a5
    0x200000000000000000000004b8740 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x411004110041100411004110041100411004110041100811008110081100c10010100101001810,
        0x200001a0001700015000130041200412000120041100411004110041100411004110041100411]))
        (by decide +kernel)

theorem rowBound6536 : RowSum cellPiece68 2432 2464 0x1ffffffffffffffffffffffb480b9
    0x200000000000000000000004b7f54 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1559 72)
    (hints := (join 320
        [0xa5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5,
        0xb0000ab000a9000a7000a7000a6000a6000a6000a5000a5000a5000a5000a5000a5000a5000a5]))
        (by decide +kernel)

theorem rowBound6537 : RowSum cellPiece68 2464 2496 0x1ffffffffffffffffffffffb488de
    0x200000000000000000000004b8779 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x41100411004110041100411004110041100411004110081100811008110081100c1100c1101411,
        0x200001a0001700015000130001300412000120001200411004110041100411004110041100411]))
        (by decide +kernel)

theorem rowBound6538 : RowSum cellPiece68 2496 2528 0x1ffffffffffffffffffffffb480b9
    0x200000000000000000000004b7f54 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1559 72)
    (hints := (join 320
        [0xa5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5000a5,
        0xb0000ab000a9000a7000a6000a6000a6000a5000a5000a5000a5000a5000a5000a5000a5000a5]))
        (by decide +kernel)

theorem rowBound6539 : RowSum cellPiece68 2528 2560 0x1ffffffffffffffffffffffb48919
    0x200000000000000000000004b87b4 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 34)
    (hints := (join 320
        [0x41100411004110041100411004110041100411004110081100811008110081100c1100c1101411,
        0x200001a0001700015000130001300412000120001200411004110041100411004110041100411]))
        (by decide +kernel)

theorem fileBound301 : RowSum cellPiece68 1920 2560 0x27fffffffffffffffffffffa1a5830
    0x280000000000000000000005e63c4c :=
  ((((rowBound6520.join rowBound6521).join (rowBound6522.join (rowBound6523.join
      rowBound6524))).join ((rowBound6525.join rowBound6526).join (rowBound6527.join
      (rowBound6528.join rowBound6529)))).join (((rowBound6530.join rowBound6531).join
      (rowBound6532.join (rowBound6533.join rowBound6534))).join ((rowBound6535.join
      rowBound6536).join (rowBound6537.join (rowBound6538.join rowBound6539))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
