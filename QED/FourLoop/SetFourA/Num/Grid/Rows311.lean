/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 311

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6720 : RowSum cellPiece68 8320 8352 0x1ffffffffffffffffffffffb49563
    0x200000000000000000000004b93fe :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1399 67)
    (hints := (join 320
        [0x87000870008700087000870008700087000870008700087000870008700087000870008700087,
        0x920008d0008b00089000890008800088000880008700087000870008700087000870008700087]))
        (by decide +kernel)

theorem rowBound6721 : RowSum cellPiece68 8352 8384 0x1ffffffffffffffffffffffb49b8d
    0x200000000000000000000004b9a28 :=
  rowCheck_sound constants144_valid (E := rowFormat 208 458 703 41)
    (hints := (join 320
        [0x2e0002e0002e0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d0002d,
        0x380003400031000300002f0002f0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e]))
        (by decide +kernel)

theorem rowBound6722 : RowSum cellPiece68 8384 8416 0x1ffffffffffffffffffffffb49588
    0x200000000000000000000004b9423 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1350 65)
    (hints := (join 320
        [0x87000870008700087000860008600086000860008600086000860008600086000860008600086,
        0x910008d0008a00089000880008800087000870008700087000870008700087000870008700087]))
        (by decide +kernel)

theorem rowBound6723 : RowSum cellPiece68 8416 8448 0x1ffffffffffffffffffffffb49ba8
    0x200000000000000000000004b9a43 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 728 42)
    (hints := (join 320
        [0x2e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e,
        0x390003400032000300002f0002f0002f0002f0002e0002e0002e0002e0002e0002e0002e0002e]))
        (by decide +kernel)

theorem rowBound6724 : RowSum cellPiece68 8448 8480 0x1ffffffffffffffffffffffb495ac
    0x200000000000000000000004b9447 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1350 65)
    (hints := (join 320
        [0x86000860008600086000860008600086000860008600086000860008600086000860008600086,
        0x910008c0008a00088000880008700087000870008600086000860008600086000860008600086]))
        (by decide +kernel)

theorem rowBound6725 : RowSum cellPiece68 8480 8512 0x1ffffffffffffffffffffffb49bc2
    0x200000000000000000000004b9a5d :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 729 42)
    (hints := (join 320
        [0x2f0002f0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e0002e,
        0x3900035000320003100030000300002f0002f0002f0002f0002f0002f0002f0002f0002f0002f]))
        (by decide +kernel)

theorem rowBound6726 : RowSum cellPiece68 8512 8544 0x1ffffffffffffffffffffffb495cf
    0x200000000000000000000004b946a :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1349 65)
    (hints := (join 320
        [0x86000860008600086000860008500085000850008500085000850008500085000850008500085,
        0x910008c0008a00088000870008700086000860008600086000860008600086000860008600086]))
        (by decide +kernel)

theorem rowBound6727 : RowSum cellPiece68 8544 8576 0x1ffffffffffffffffffffffb49bdd
    0x200000000000000000000004b9a78 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 729 42)
    (hints := (join 320
        [0x2f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f,
        0x3a0003500033000310003000030000300002f0002f0002f0002f0002f0002f0002f0002f0002f]))
        (by decide +kernel)

theorem rowBound6728 : RowSum cellPiece68 8576 8608 0x1ffffffffffffffffffffffb495f3
    0x200000000000000000000004b948e :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1348 65)
    (hints := (join 320
        [0x85000850008500085000850008500085000850008500085000850008500085000850008500085,
        0x900008b0008900088000870008600086000860008500085000860008600085000850008500085]))
        (by decide +kernel)

theorem rowBound6729 : RowSum cellPiece68 8608 8640 0x1ffffffffffffffffffffffb49bf6
    0x200000000000000000000004b9a91 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 730 42)
    (hints := (join 320
        [0x300002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f0002f,
        0x3a000360003300032000310003100030000300003000030000300003000030000300003000030]))
        (by decide +kernel)

theorem rowBound6730 : RowSum cellPiece68 8640 8672 0x1ffffffffffffffffffffffb49616
    0x200000000000000000000004b94b1 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1347 65)
    (hints := (join 320
        [0x85000850008500085000850008500084000840008400084000840008400084000840008400084,
        0x900008b0008900087000860008600086000850008500085000850008500085000850008500085]))
        (by decide +kernel)

theorem rowBound6731 : RowSum cellPiece68 8672 8704 0x1ffffffffffffffffffffffb49c0f
    0x200000000000000000000004b9aaa :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 731 42)
    (hints := (join 320
        [0x30000300003000030000300003000030000300003000030000300003000030000300003000030,
        0x3b000360003400032000310003100031000300003000030000300003000030000300003000030]))
        (by decide +kernel)

theorem rowBound6732 : RowSum cellPiece68 8704 8736 0x1ffffffffffffffffffffffb49639
    0x200000000000000000000004b94d4 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1347 65)
    (hints := (join 320
        [0x84000840008400084000840008400084000840008400084000840008400084000840008400084,
        0x8f0008a0008800087000860008500085000850008500085000850008500085000840008400084]))
        (by decide +kernel)

theorem rowBound6733 : RowSum cellPiece68 8736 8768 0x1ffffffffffffffffffffffb49c28
    0x200000000000000000000004b9ac3 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 731 42)
    (hints := (join 320
        [0x30000300003000030000300003000030000300003000030000300003000030000300003000030,
        0x3b000360003400033000320003200031000310003100031000310003100031000310003100031]))
        (by decide +kernel)

theorem rowBound6734 : RowSum cellPiece68 8768 8800 0x1ffffffffffffffffffffffb4965c
    0x200000000000000000000004b94f7 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1322 64)
    (hints := (join 320
        [0x84000840008400084000840008400084000840008300083000830008300083000830008300083,
        0x8f0008a0008800086000850008500085000840008400084000840008400084000840008400084]))
        (by decide +kernel)

theorem rowBound6735 : RowSum cellPiece68 8800 8832 0x1ffffffffffffffffffffffb49c40
    0x200000000000000000000004b9adb :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 732 42)
    (hints := (join 320
        [0x31000310003100031000310003100031000310003100031000310003100031000310003100031,
        0x3c000370003500033000320003200032000310003100031000310003100031000310003100031]))
        (by decide +kernel)

theorem rowBound6736 : RowSum cellPiece68 8832 8864 0x1ffffffffffffffffffffffb4967e
    0x200000000000000000000004b9519 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1322 64)
    (hints := (join 320
        [0x83000830008300083000830008300083000830008300083000830008300083000830008300083,
        0x8e000890008700086000850008400084000840008400084000840008400084000840008300083]))
        (by decide +kernel)

theorem rowBound6737 : RowSum cellPiece68 8864 8896 0x1ffffffffffffffffffffffb49c57
    0x200000000000000000000004b9af2 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 733 42)
    (hints := (join 320
        [0x31000310003100031000310003100031000310003100031000310003100031000310003100031,
        0x3c000370003500034000330003200032000320003200032000320003200032000320003200031]))
        (by decide +kernel)

theorem rowBound6738 : RowSum cellPiece68 8896 8928 0x1ffffffffffffffffffffffb496a0
    0x200000000000000000000004b953b :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1321 64)
    (hints := (join 320
        [0x83000830008300083000830008300083000830008300082000820008200082000820008200082,
        0x8e000890008700085000840008400084000830008300083000830008300083000830008300083]))
        (by decide +kernel)

theorem rowBound6739 : RowSum cellPiece68 8928 8960 0x1ffffffffffffffffffffffb49c6e
    0x200000000000000000000004b9b09 :=
  rowCheck_sound constants144_valid (E := rowFormat 216 474 733 42)
    (hints := (join 320
        [0x32000320003200032000320003200032000320003200032000320003200032000320003200032,
        0x3d000380003600034000330003300033000320003200032000320003200032000320003200032]))
        (by decide +kernel)

theorem rowBound6740 : RowSum cellPiece68 8960 8992 0x1ffffffffffffffffffffffb496c2
    0x200000000000000000000004b955d :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1320 64)
    (hints := (join 320
        [0x82000820008200082000820008200082000820008200082000820008200082000820008200082,
        0x8d000880008600085000840008300083000830008300083000830008300083000830008200082]))
        (by decide +kernel)

theorem fileBound311 : RowSum cellPiece68 8320 8992 0x29fffffffffffffffffffff9d08aea
    0x2a0000000000000000000006336da1 :=
  ((((rowBound6720.join rowBound6721).join (rowBound6722.join (rowBound6723.join
      rowBound6724))).join ((rowBound6725.join rowBound6726).join (rowBound6727.join
      (rowBound6728.join rowBound6729)))).join (((rowBound6730.join rowBound6731).join
      (rowBound6732.join (rowBound6733.join rowBound6734))).join ((rowBound6735.join
      (rowBound6736.join rowBound6737)).join (rowBound6738.join (rowBound6739.join
      rowBound6740))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
