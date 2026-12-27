/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 64, part 252

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound5606 : RowSum cellPiece64 646 680 0x2200000000000000000000485fc8f
    0x220000000000000000000052c96b0 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e0180e0180e01c0e0200e0240e,
        0x1700015004130081200c1100c1100c1000c1000c1000c1000c100100f0100f0100f0100f0100f,
        0x200001a])) (by decide +kernel)

theorem rowBound5607 : RowSum cellPiece64 680 714 0x21fffffffffffffffffffffad6880
    0x220000000000000000000005402a1 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1408 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem rowBound5608 : RowSum cellPiece64 714 748 0x220000000000000000000050314db
    0x22000000000000000000005a9aefc :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e0180e01c0e01c0e0240e,
        0x1700015004130081200c110081100c1000c1000c1000c1000c100100f0100f0100f0100f0100f,
        0x200001a])) (by decide +kernel)

theorem rowBound5609 : RowSum cellPiece64 748 782 0x21fffffffffffffffffffffad7f5a
    0x2200000000000000000000054197b :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1408 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9200091000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem rowBound5610 : RowSum cellPiece64 782 816 0x220000000000000000000057f8ffa
    0x22000000000000000000006262a1b :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0180e0180e0180e01c0e01c0e0240e,
        0x1700015004130081200c110081100c1000c1000c1000c1000c100100f0100f0100f0100f0100f,
        0x200001a])) (by decide +kernel)

theorem rowBound5611 : RowSum cellPiece64 816 850 0x21fffffffffffffffffffffad97ff
    0x22000000000000000000000543220 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1408 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x92000910008f0008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem rowBound5612 : RowSum cellPiece64 850 884 0x22000000000000000000005fb64cc
    0x22000000000000000000006a1feed :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0140f0180e0180e01c0e01c0e0200e,
        0x17000150041300812008110081100c1000c1000c1000c1000c100100f0100f0100f0100f0100f,
        0x200001a])) (by decide +kernel)

theorem rowBound5613 : RowSum cellPiece64 884 918 0x21fffffffffffffffffffffadb2af
    0x22000000000000000000000544cd0 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1408 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x92000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem rowBound5614 : RowSum cellPiece64 918 952 0x22000000000000000000006768c55
    0x220000000000000000000071d2676 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0100f0140f0180e01c0e01c0e0200e,
        0x17000150041300812008110081100c1000c1000c1000c1000c100100f0100f0100f0100f0100f,
        0x200001a])) (by decide +kernel)

theorem rowBound5615 : RowSum cellPiece64 952 986 0x21fffffffffffffffffffffadcfb1
    0x220000000000000000000005469d2 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1408 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d,
        0x92000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem rowBound5616 : RowSum cellPiece64 986 1020 0x22000000000000000000006f10220
    0x22000000000000000000007979c41 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0xc0f00c0f00c0f0100f0100f0100f0100f0100f0100f0100f0100f0140f0140f0180e01c0e0200e,
        0x17000150041300412008110081100c1000c1000c1000c1000c100100f00c0f00c0f00c0f00c0f,
        0x200001a])) (by decide +kernel)

theorem rowBound5617 : RowSum cellPiece64 1020 1054 0x21fffffffffffffffffffffadef52
    0x22000000000000000000000548973 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1408 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x92000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem rowBound5618 : RowSum cellPiece64 1054 1088 0x220000000000000000000076ac498
    0x22000000000000000000008115eb9 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0100f0140f0140f0140f0180f0200e,
        0x17000150041300412008110081100c1000c1000c1000c100081000c0f00810008100081000c0f,
        0x200001a])) (by decide +kernel)

theorem rowBound5619 : RowSum cellPiece64 1088 1122 0x21fffffffffffffffffffffae11ed
    0x2200000000000000000000054ac0e :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1408 65)
    (hints := (join 320
        [0x8e0008e0008e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x92000900008f0008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem rowBound5620 : RowSum cellPiece64 1122 1156 0x22000000000000000000007e3d561
    0x220000000000000000000088a6f82 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0xc0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0140f0140f0140f0180f01c0f,
        0x17000150041300412008110081100c1000c1000c1000810008100081000810008100081000810,
        0x200001a])) (by decide +kernel)

theorem rowBound5621 : RowSum cellPiece64 1156 1190 0x21fffffffffffffffffffffae37e1
    0x2200000000000000000000054d202 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1407 65)
    (hints := (join 320
        [0x8e0008e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x92000900008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem rowBound5622 : RowSum cellPiece64 1190 1224 0x220000000000000000000085c399f
    0x2200000000000000000000902d3c0 :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x81000c0f00c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x17000150041300412008110081100c1000c1000c1000810008100081000810008100081000810,
        0x200001a])) (by decide +kernel)

theorem rowBound5623 : RowSum cellPiece64 1224 1258 0x21fffffffffffffffffffffae619f
    0x2200000000000000000000054fbc0 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1407 65)
    (hints := (join 320
        [0x8e0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d0008d,
        0x92000900008f0008f0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e0008e,
        0x9900094])) (by decide +kernel)

theorem rowBound5624 : RowSum cellPiece64 1258 1292 0x22000000000000000000008d3fa3a
    0x220000000000000000000097a945b :=
  rowCheck_sound constants112_valid (E := rowFormat 144 330 512 31)
    (hints := (join 320
        [0x8100081000c0f00c0f00c0f00c0f0100f0100f0100f0100f0100f0100f0140f0140f0180f01c0f,
        0x17000150001300412008110081100c1000c100081000810008100081000810008100081000810,
        0x200001a])) (by decide +kernel)

theorem fileBound252 : RowSum cellPiece64 646 1292 0x28600000000000000000004006ff6f
    0x28600000000000000000004c646fe2 :=
  ((((rowBound5606.join rowBound5607).join (rowBound5608.join rowBound5609)).join
      ((rowBound5610.join rowBound5611).join (rowBound5612.join (rowBound5613.join
      rowBound5614)))).join (((rowBound5615.join rowBound5616).join (rowBound5617.join
      (rowBound5618.join rowBound5619))).join ((rowBound5620.join rowBound5621).join
      (rowBound5622.join (rowBound5623.join rowBound5624))))).round (by decide +kernel)
      (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
