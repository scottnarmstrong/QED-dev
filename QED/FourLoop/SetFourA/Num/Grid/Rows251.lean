/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 64, part 251

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound5587 : RowSum cellPiece64 0 34 0x21fffffffffffffffffffffacbdd8
    0x220000000000000000000005357f9 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1360 63)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008e0008e0008e0008e,
        0x9900095])) (by decide +kernel)

theorem rowBound5588 : RowSum cellPiece64 34 68 0x220000000000000000000000d279d
    0x22000000000000000000000b3c1be :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x200f0200f0200f0200f0200f0200f0200f0200f0240e0240e0280e0280e0280e02c0e02c0e0300e,
        0x81700c150141301812018110181101c1001c1001c1001c100200f0200f0200f0200f0200f0200f,
        0x200001a])) (by decide +kernel)

theorem rowBound5589 : RowSum cellPiece64 68 102 0x21fffffffffffffffffffffaccc69
    0x2200000000000000000000053668a :=
  rowCheck_sound constants224_valid (E := rowFormat 392 826 1384 64)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008e0008e0008e0008e,
        0x9900095])) (by decide +kernel)

theorem rowBound5590 : RowSum cellPiece64 102 136 0x220000000000000000000008d2f16
    0x2200000000000000000000133c937 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x180f0180f0180f0180f01c0f01c0f01c0f01c0f0200e0200e0200e0240e0240e0240e0280e02c0e,
        0x170081501013010120141101411018100181001810018100180f0180f0180f0180f0180f0180f,
        0x200001a])) (by decide +kernel)

theorem rowBound5591 : RowSum cellPiece64 136 170 0x21fffffffffffffffffffffacdb34
    0x22000000000000000000000537555 :=
  rowCheck_sound constants224_valid (E := rowFormat 392 826 1384 64)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008f0008f0008f0008f0008f0008f0008e0008e0008e0008e,
        0x9900095])) (by decide +kernel)

theorem rowBound5592 : RowSum cellPiece64 170 204 0x220000000000000000000010d4b0c
    0x22000000000000000000001b3e52d :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x180f0180f0180f0180f0180f0180f0180f0180f01c0e01c0e0200e0200e0200e0240e0240e02c0e,
        0x170041500c13010120141101011014100141001410014100180f0180f0180f0180f0180f0180f,
        0x200001a])) (by decide +kernel)

theorem rowBound5593 : RowSum cellPiece64 204 238 0x21fffffffffffffffffffffacea52
    0x22000000000000000000000538473 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1432 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008f0008f0008f0008f0008f0008e0008e0008e0008e0008e,
        0x9900095])) (by decide +kernel)

theorem rowBound5594 : RowSum cellPiece64 238 272 0x220000000000000000000018d3f32
    0x2200000000000000000000233d953 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0180f0180f0180f01c0e01c0e01c0e01c0e0200e0200e0240e0280e,
        0x170041500c1300c120101101011014100141001410010100140f0140f0140f0140f0140f0140f,
        0x200001a])) (by decide +kernel)

theorem rowBound5595 : RowSum cellPiece64 272 306 0x21fffffffffffffffffffffacf9e3
    0x22000000000000000000000539404 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1432 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008f0008e0008f0008f0008f0008e0008e0008e0008e0008e,
        0x9900095])) (by decide +kernel)

theorem rowBound5596 : RowSum cellPiece64 306 340 0x220000000000000000000020cf847
    0x22000000000000000000002b39268 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0140f0140f0140f01c0e01c0e01c0e01c0e01c0e0200e0240e0280e,
        0x17004150081300c120101101011010100101001010010100140f0140f0140f0140f0140f0140f,
        0x200001a])) (by decide +kernel)

theorem rowBound5597 : RowSum cellPiece64 340 374 0x21fffffffffffffffffffffad0a07
    0x2200000000000000000000053a428 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1432 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900095])) (by decide +kernel)

theorem rowBound5598 : RowSum cellPiece64 374 408 0x220000000000000000000028c65ff
    0x22000000000000000000003330020 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0140f0140f0140f0180e0180e01c0e01c0e01c0e0200e0200e0280e,
        0x17000150081300c1200c1100c11010100101001010010100140f0140f0140f0140f0140f0140f,
        0x200001a])) (by decide +kernel)

theorem rowBound5599 : RowSum cellPiece64 408 442 0x21fffffffffffffffffffffad1ae1
    0x2200000000000000000000053b502 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1432 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem rowBound5600 : RowSum cellPiece64 442 476 0x220000000000000000000030b78c7
    0x22000000000000000000003b212e8 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x100f0100f0100f0140f0140f0140f0140f0140f0180e0180e0180e01c0e01c0e01c0e0200e0240e,
        0x1700015008130081200c1100c1101010010100101001010010100140f0100f0100f0100f0100f,
        0x200001a])) (by decide +kernel)

theorem rowBound5601 : RowSum cellPiece64 476 510 0x21fffffffffffffffffffffad2c97
    0x2200000000000000000000053c6b8 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1408 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem rowBound5602 : RowSum cellPiece64 510 544 0x220000000000000000000038a2193
    0x2200000000000000000000430bbb4 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0140f0140f0140f0180e0180e0180e01c0e01c0e0200e0240e,
        0x1700015008130081200c1100c1101010010100101000c1000c100100f0100f0100f0100f0100f,
        0x200001a])) (by decide +kernel)

theorem rowBound5603 : RowSum cellPiece64 544 578 0x21fffffffffffffffffffffad3f51
    0x2200000000000000000000053d972 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1408 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem rowBound5604 : RowSum cellPiece64 578 612 0x22000000000000000000004085202
    0x22000000000000000000004aeec23 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0140f0140f0180e0180e0180e01c0e01c0e0200e0240e,
        0x1700015004130081200c1100c110101000c1000c1000c1000c100100f0100f0100f0100f0100f,
        0x200001a])) (by decide +kernel)

theorem rowBound5605 : RowSum cellPiece64 612 646 0x21fffffffffffffffffffffad533a
    0x2200000000000000000000053ed5b :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1408 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem fileBound251 : RowSum cellPiece64 0 646 0x28600000000000000000000f2e5947
    0x28600000000000000000001b8bc9ba :=
  ((((rowBound5587.join rowBound5588).join (rowBound5589.join rowBound5590)).join
      ((rowBound5591.join rowBound5592).join (rowBound5593.join (rowBound5594.join
      rowBound5595)))).join (((rowBound5596.join rowBound5597).join (rowBound5598.join
      (rowBound5599.join rowBound5600))).join ((rowBound5601.join rowBound5602).join
      (rowBound5603.join (rowBound5604.join rowBound5605))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
