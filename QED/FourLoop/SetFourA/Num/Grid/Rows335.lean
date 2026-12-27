/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 335

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7158 : RowSum cellPiece70 7192 7223 0x1efffffffffffffffffffffb40c9c
    0x1f0000000000000000000004bf37f :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1521 72)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa5000a00009e0009c0009c0009b0009b0009b0009b0009b0009b0009b0009b0009b0009a]))
        (by decide +kernel)

theorem rowBound7159 : RowSum cellPiece70 7223 7254 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 695 42)
    (hints := (join 320
        [0x27000270002700027000270002700027000270002700027000270002700027000270002700027,
        0x320002d0002b0002a0002900028000280002800028000280002800028000280002800027]))
        (by decide +kernel)

theorem rowBound7160 : RowSum cellPiece70 7254 7285 0x1efffffffffffffffffffffb40c9c
    0x1f0000000000000000000004bf37f :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1520 72)
    (hints := (join 320
        [0x9a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a,
        0xa5000a00009e0009c0009b0009b0009b0009a0009a0009a0009a0009a0009a0009a0009a]))
        (by decide +kernel)

theorem rowBound7161 : RowSum cellPiece70 7285 7316 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 696 42)
    (hints := (join 320
        [0x28000280002800028000280002800028000280002700027000270002700027000270002700027,
        0x320002e0002b0002a0002900029000280002800028000280002800028000280002800028]))
        (by decide +kernel)

theorem rowBound7162 : RowSum cellPiece70 7316 7347 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1519 72)
    (hints := (join 320
        [0x9a000990009900099000990009900099000990009900099000990009900099000990009900099,
        0xa40009f0009d0009c0009b0009a0009a0009a0009a0009a0009a0009a0009a0009a0009a]))
        (by decide +kernel)

theorem rowBound7163 : RowSum cellPiece70 7347 7378 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 696 42)
    (hints := (join 320
        [0x28000280002800028000280002800028000280002800028000280002800028000280002800028,
        0x330002e0002c0002a0002a00029000290002900028000290002900028000280002800028]))
        (by decide +kernel)

theorem rowBound7164 : RowSum cellPiece70 7378 7409 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1519 72)
    (hints := (join 320
        [0x99000990009900099000990009900099000990009900099000990009900099000990009900099,
        0xa40009f0009d0009b0009a0009a0009a0009900099000990009900099000990009900099]))
        (by decide +kernel)

theorem rowBound7165 : RowSum cellPiece70 7409 7440 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 721 43)
    (hints := (join 320
        [0x29000290002900029000290002800028000280002800028000280002800028000280002800028,
        0x330002f0002c0002b0002a0002a000290002900029000290002900029000290002900029]))
        (by decide +kernel)

theorem rowBound7166 : RowSum cellPiece70 7440 7471 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1542 73)
    (hints := (join 320
        [0x99000990009900098000980009800098000980009800098000980009800098000980009800098,
        0xa30009e0009c0009b0009a0009a000990009900099000990009900099000990009900099]))
        (by decide +kernel)

theorem rowBound7167 : RowSum cellPiece70 7471 7502 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 673 41)
    (hints := (join 320
        [0x29000290002900029000290002900029000290002900029000290002900029000290002900029,
        0x340002f0002d0002b0002a0002a0002a0002a00029000290002900029000290002900029]))
        (by decide +kernel)

theorem rowBound7168 : RowSum cellPiece70 7502 7533 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants256_valid (E := rowFormat 440 922 1541 73)
    (hints := (join 320
        [0x98000980009800098000980009800098000980009800098000980009800098000980009800098,
        0xa30009e0009c0009a0009900099000990009900098000980009800098000980009800098]))
        (by decide +kernel)

theorem rowBound7169 : RowSum cellPiece70 7533 7564 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants144_valid (E := rowFormat 200 442 674 41)
    (hints := (join 320
        [0x2a0002a0002a00029000290002900029000290002900029000290002900029000290002900029,
        0x340002f0002d0002c0002b0002b0002a0002a0002a0002a0002a0002a0002a0002a0002a]))
        (by decide +kernel)

theorem rowBound7170 : RowSum cellPiece70 7564 7595 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1517 72)
    (hints := (join 320
        [0x98000980009800098000980009700097000970009700097000970009700097000970009700097,
        0xa20009e0009b0009a0009900099000980009800098000980009800098000980009800098]))
        (by decide +kernel)

theorem rowBound7171 : RowSum cellPiece70 7595 7626 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 699 42)
    (hints := (join 320
        [0x2a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a,
        0x35000300002e0002c0002b0002b0002b0002a0002a0002a0002a0002a0002a0002a0002a]))
        (by decide +kernel)

theorem rowBound7172 : RowSum cellPiece70 7626 7657 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1516 72)
    (hints := (join 320
        [0x97000970009700097000970009700097000970009700097000970009700097000970009700097,
        0xa20009d0009b000990009900098000980009800097000970009700097000970009700097]))
        (by decide +kernel)

theorem rowBound7173 : RowSum cellPiece70 7657 7688 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 699 42)
    (hints := (join 320
        [0x2b0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a0002a,
        0x35000300002e0002d0002c0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b]))
        (by decide +kernel)

theorem rowBound7174 : RowSum cellPiece70 7688 7719 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants256_valid (E := rowFormat 432 906 1516 72)
    (hints := (join 320
        [0x97000970009700097000970009700097000960009600096000960009600096000960009600096,
        0xa10009d0009a000990009800098000970009700097000970009700097000970009700097]))
        (by decide +kernel)

theorem rowBound7175 : RowSum cellPiece70 7719 7750 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 700 42)
    (hints := (join 320
        [0x2b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b,
        0x36000310002f0002d0002c0002c0002c0002b0002b0002b0002b0002b0002b0002b0002b]))
        (by decide +kernel)

theorem rowBound7176 : RowSum cellPiece70 7750 7781 0x1efffffffffffffffffffffb40c9d
    0x1f0000000000000000000004bf380 :=
  rowCheck_sound constants240_valid (E := rowFormat 416 874 1467 70)
    (hints := (join 320
        [0x96000960009600096000960009600096000960009600096000960009600096000960009600096,
        0xa10009c0009a000980009800097000970009700097000970009700097000970009600096]))
        (by decide +kernel)

theorem rowBound7177 : RowSum cellPiece70 7781 7812 0x1efffffffffffffffffffffb40ca2
    0x1f0000000000000000000004bf385 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 700 42)
    (hints := (join 320
        [0x2b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b0002b,
        0x36000310002f0002e0002d0002c0002c0002c0002c0002c0002c0002c0002c0002c0002c]))
        (by decide +kernel)

theorem fileBound335 : RowSum cellPiece70 7192 7812 0x26bffffffffffffffffffffa10fc73
    0x26c000000000000000000005ef062f :=
  ((((rowBound7158.join rowBound7159).join (rowBound7160.join (rowBound7161.join
      rowBound7162))).join ((rowBound7163.join rowBound7164).join (rowBound7165.join
      (rowBound7166.join rowBound7167)))).join (((rowBound7168.join rowBound7169).join
      (rowBound7170.join (rowBound7171.join rowBound7172))).join ((rowBound7173.join
      rowBound7174).join (rowBound7175.join (rowBound7176.join rowBound7177))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
