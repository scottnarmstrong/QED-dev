/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 336

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7178 : RowSum cellPiece70 7812 7843 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1466 70)
    (hints := (join 320
        [0x96000960009600096000960009600096000960009600096000960009600095000950009500095,
        0xa10009c0009a000980009700097000970009600096000960009600096000960009600096]))
        (by decide +kernel)

theorem rowBound7179 : RowSum cellPiece70 7843 7874 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 701 42)
    (hints := (join 320
        [0x2c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002b0002b0002b0002b0002b,
        0x3700032000300002e0002d0002d0002d0002c0002c0002c0002c0002c0002c0002c0002c]))
        (by decide +kernel)

theorem rowBound7180 : RowSum cellPiece70 7874 7905 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1466 70)
    (hints := (join 320
        [0x95000950009500095000950009500095000950009500095000950009500095000950009500095,
        0xa00009b00099000980009700096000960009600096000960009600096000960009600096]))
        (by decide +kernel)

theorem rowBound7181 : RowSum cellPiece70 7905 7936 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 702 42)
    (hints := (join 320
        [0x2c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c,
        0x3700032000300002e0002e0002d0002d0002d0002d0002d0002d0002d0002d0002c0002c]))
        (by decide +kernel)

theorem rowBound7182 : RowSum cellPiece70 7936 7967 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1465 70)
    (hints := (join 320
        [0x95000950009500095000950009500095000950009500095000950009500095000950009500095,
        0xa00009b00099000970009600096000960009500095000950009500095000950009500095]))
        (by decide +kernel)

theorem rowBound7183 : RowSum cellPiece70 7967 7998 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 702 42)
    (hints := (join 320
        [0x2d0002d0002d0002d0002d0002d0002d0002c0002c0002c0002c0002c0002c0002c0002c0002c,
        0x3700033000300002f0002e0002e0002d0002d0002d0002d0002d0002d0002d0002d0002d]))
        (by decide +kernel)

theorem rowBound7184 : RowSum cellPiece70 7998 8029 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1465 70)
    (hints := (join 320
        [0x95000940009400094000940009400094000940009400094000940009400094000940009400094,
        0x9f0009a00098000970009600095000950009500095000950009500095000950009500095]))
        (by decide +kernel)

theorem rowBound7185 : RowSum cellPiece70 8029 8060 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 703 42)
    (hints := (join 320
        [0x2d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d,
        0x3800033000310002f0002f0002e0002e0002e0002d0002e0002e0002e0002d0002d0002d]))
        (by decide +kernel)

theorem rowBound7186 : RowSum cellPiece70 8060 8091 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1440 69)
    (hints := (join 320
        [0x94000940009400094000940009400094000940009400094000940009400094000940009400094,
        0x9f0009a00098000960009500095000950009400094000940009400094000940009400094]))
        (by decide +kernel)

theorem rowBound7187 : RowSum cellPiece70 8091 8122 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 704 42)
    (hints := (join 320
        [0x2e0002e0002e0002e0002e0002e0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d,
        0x380003400031000300002f0002f0002e0002e0002e0002e0002e0002e0002e0002e0002e]))
        (by decide +kernel)

theorem rowBound7188 : RowSum cellPiece70 8122 8153 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1439 69)
    (hints := (join 320
        [0x94000940009300093000930009300093000930009300093000930009300093000930009300093,
        0x9e0009900097000960009500095000940009400094000940009400094000940009400094]))
        (by decide +kernel)

theorem rowBound7189 : RowSum cellPiece70 8153 8184 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 728 43)
    (hints := (join 320
        [0x2e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e,
        0x39000340003200030000300002f0002f0002f0002e0002e0002e0002e0002e0002e0002e]))
        (by decide +kernel)

theorem rowBound7190 : RowSum cellPiece70 8184 8215 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1439 69)
    (hints := (join 320
        [0x93000930009300093000930009300093000930009300093000930009300093000930009300093,
        0x9e0009900097000950009400094000940009300093000930009300093000930009300093]))
        (by decide +kernel)

theorem rowBound7191 : RowSum cellPiece70 8215 8246 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 729 43)
    (hints := (join 320
        [0x2f0002f0002f0002f0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e,
        0x3900035000320003100030000300002f0002f0002f0002f0002f0002f0002f0002f0002f]))
        (by decide +kernel)

theorem rowBound7192 : RowSum cellPiece70 8246 8277 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1438 69)
    (hints := (join 320
        [0x93000930009200092000920009200092000920009200092000920009200092000920009200092,
        0x9d0009800096000950009400094000930009300093000930009300093000930009300093]))
        (by decide +kernel)

theorem rowBound7193 : RowSum cellPiece70 8277 8308 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 730 43)
    (hints := (join 320
        [0x2f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f,
        0x3a000350003300031000310003000030000300002f0002f0002f0002f0002f0002f0002f]))
        (by decide +kernel)

theorem rowBound7194 : RowSum cellPiece70 8308 8339 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1437 69)
    (hints := (join 320
        [0x92000920009200092000920009200092000920009200092000920009200092000920009200092,
        0x9d0009800096000940009300093000930009200092000920009200092000920009200092]))
        (by decide +kernel)

theorem rowBound7195 : RowSum cellPiece70 8339 8370 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 730 43)
    (hints := (join 320
        [0x300003000030000300002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f,
        0x3a0003600033000320003100031000300003000030000300003000030000300003000030]))
        (by decide +kernel)

theorem rowBound7196 : RowSum cellPiece70 8370 8401 0x1efffffffffffffffffffffb40c9e
    0x1f0000000000000000000004bf381 :=
  rowCheck_sound constants240_valid (E := rowFormat 408 858 1437 69)
    (hints := (join 320
        [0x92000920009200091000910009100091000910009100091000910009100091000910009100091,
        0x9c0009700095000940009300093000920009200092000920009200092000920009200092]))
        (by decide +kernel)

theorem rowBound7197 : RowSum cellPiece70 8401 8432 0x1efffffffffffffffffffffb40ca3
    0x1f0000000000000000000004bf386 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 731 43)
    (hints := (join 320
        [0x30000300003000030000300003000030000300003000030000300003000030000300003000030,
        0x3b0003600034000320003100031000310003000030000300003000030000300003000030]))
        (by decide +kernel)

theorem fileBound336 : RowSum cellPiece70 7812 8432 0x26bffffffffffffffffffffa10fc89
    0x26c000000000000000000005ef0645 :=
  ((((rowBound7178.join rowBound7179).join (rowBound7180.join (rowBound7181.join
      rowBound7182))).join ((rowBound7183.join rowBound7184).join (rowBound7185.join
      (rowBound7186.join rowBound7187)))).join (((rowBound7188.join rowBound7189).join
      (rowBound7190.join (rowBound7191.join rowBound7192))).join ((rowBound7193.join
      rowBound7194).join (rowBound7195.join (rowBound7196.join rowBound7197))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
