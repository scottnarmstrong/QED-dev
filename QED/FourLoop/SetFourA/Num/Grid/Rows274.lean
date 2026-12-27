/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 66, part 274

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6013 : RowSum cellPiece66 0 33 0x20fffffffffffffffffffffb224c0
    0x210000000000000000000004ddb4f :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009c0009c0009c0009c0009c0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6014 : RowSum cellPiece66 33 66 0x20fffffffffffffffffffffb25dcb
    0x210000000000000000000004e145a :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x200f0200f0200f0200f0200f0200f0200f0200f0240e0240e0240e0280e0280e02c0e02c0e0300e,
        0x1a0081700c150141301812018110181101c1001c1001c1001c100200f0200f0200f0200f0200f, 0x20]))
        (by decide +kernel)

theorem rowBound6015 : RowSum cellPiece66 66 99 0x20fffffffffffffffffffffb224c9
    0x210000000000000000000004ddb58 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009c0009c0009c0009c0009c0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6016 : RowSum cellPiece66 99 132 0x20fffffffffffffffffffffb2a98d
    0x210000000000000000000004e601c :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x180f0180f0180f0180f0180f01c0f01c0f01c0f0200e0200e0200e0240e0240e0240e0280e02c0e,
        0x1a000170081501013010120141101411018100181001810018100180f0180f0180f0180f0180f, 0x20]))
        (by decide +kernel)

theorem rowBound6017 : RowSum cellPiece66 132 165 0x20fffffffffffffffffffffb224d3
    0x210000000000000000000004ddb62 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009c0009c0009c0009c0009c0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6018 : RowSum cellPiece66 165 198 0x20fffffffffffffffffffffb2f55c
    0x210000000000000000000004eabeb :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x180f0180f0180f0180f0180f0180f0180f0180f01c0e01c0e0200e0200e0200e0240e0240e0280e,
        0x1a000170041500c13010120101101011014100141001410014100180f0180f0180f0180f0180f, 0x20]))
        (by decide +kernel)

theorem rowBound6019 : RowSum cellPiece66 198 231 0x20fffffffffffffffffffffb224dd
    0x210000000000000000000004ddb6c :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009b0009c0009c0009c0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6020 : RowSum cellPiece66 231 264 0x20fffffffffffffffffffffb34114
    0x210000000000000000000004ef7a3 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0140f0180f0180f01c0e01c0e01c0e01c0e0200e0200e0240e0280e,
        0x1a000170041500c1300c120101101011014100141001010010100140f0140f0140f0140f0140f, 0x20]))
        (by decide +kernel)

theorem rowBound6021 : RowSum cellPiece66 264 297 0x20fffffffffffffffffffffb224e8
    0x210000000000000000000004ddb77 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009b0009b0009c0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6022 : RowSum cellPiece66 297 330 0x20fffffffffffffffffffffb38caa
    0x210000000000000000000004f4339 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0140f0140f0140f0180e01c0e01c0e01c0e01c0e0200e0240e0280e,
        0x1a00017004150081300c120101101011010100101001010010100140f0140f0140f0140f0140f, 0x20]))
        (by decide +kernel)

theorem rowBound6023 : RowSum cellPiece66 330 363 0x20fffffffffffffffffffffb224f2
    0x210000000000000000000004ddb81 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6024 : RowSum cellPiece66 363 396 0x20fffffffffffffffffffffb3d816
    0x210000000000000000000004f8ea5 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x140f0140f0140f0140f0140f0140f0140f0140f0180e0180e01c0e01c0e01c0e0200e0200e0240e,
        0x1a00017000150081300c1200c1100c11010100101001010010100140f0140f0140f0140f0140f, 0x20]))
        (by decide +kernel)

theorem rowBound6025 : RowSum cellPiece66 396 429 0x20fffffffffffffffffffffb224fe
    0x210000000000000000000004ddb8d :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1474 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6026 : RowSum cellPiece66 429 462 0x20fffffffffffffffffffffb4234f
    0x210000000000000000000004fd9de :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0140f0140f0140f0140f0140f0140f0180e0180e01c0e01c0e01c0e0200e0240e,
        0x1a0001700015008130081200c1100c11010100101001010010100140f0100f0100f0100f0100f, 0x20]))
        (by decide +kernel)

theorem rowBound6027 : RowSum cellPiece66 462 495 0x20fffffffffffffffffffffb22509
    0x210000000000000000000004ddb98 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6028 : RowSum cellPiece66 495 528 0x20fffffffffffffffffffffb46e4b
    0x210000000000000000000005024da :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0140f0140f0140f0180e0180e0180e01c0e01c0e0200e0240e,
        0x1a0001700015008130081200c1100c11010100101000c1000c100100f0100f0100f0100f0100f, 0x20]))
        (by decide +kernel)

theorem rowBound6029 : RowSum cellPiece66 528 561 0x20fffffffffffffffffffffb22516
    0x210000000000000000000004ddba5 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6030 : RowSum cellPiece66 561 594 0x20fffffffffffffffffffffb4b903
    0x21000000000000000000000506f92 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0140f0140f0180e0180e0180e01c0e01c0e0200e0240e,
        0x1a0001700015004130081200c1100c110101000c1000c1000c100100f0100f0100f0100f0100f, 0x20]))
        (by decide +kernel)

theorem rowBound6031 : RowSum cellPiece66 594 627 0x20fffffffffffffffffffffb22523
    0x210000000000000000000004ddbb2 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1473 68)
    (hints := (join 320
        [0x9b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b0009b,
        0xa10009f0009e0009d0009c0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b, 0xa6]))
        (by decide +kernel)

theorem rowBound6032 : RowSum cellPiece66 627 660 0x20fffffffffffffffffffffb5036f
    0x2100000000000000000000050b9fe :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 32)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e0180e01c0e0200e0240e,
        0x1a0001700015004130081200c1100c1100c1000c1000c1000c100100f0100f0100f0100f0100f, 0x20]))
        (by decide +kernel)

theorem fileBound274 : RowSum cellPiece66 0 660 0x293ffffffffffffffffffff9fa61e7
    0x29400000000000000000000624a513 :=
  ((((rowBound6013.join rowBound6014).join (rowBound6015.join (rowBound6016.join
      rowBound6017))).join ((rowBound6018.join rowBound6019).join (rowBound6020.join
      (rowBound6021.join rowBound6022)))).join (((rowBound6023.join rowBound6024).join
      (rowBound6025.join (rowBound6026.join rowBound6027))).join ((rowBound6028.join
      rowBound6029).join (rowBound6030.join (rowBound6031.join rowBound6032))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
