/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 314

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6782 : RowSum cellPiece68 10304 10336 0x1ffffffffffffffffffffffb4995c
    0x200000000000000000000004b97f7 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1306 64)
    (hints := (join 320
        [0x78000780007800077000770007700077000770007700077000770007700077000770007700077,
        0x820007e0007b0007a000790007900078000780007800078000780007800078000780007800078]))
        (by decide +kernel)

theorem rowBound6783 : RowSum cellPiece68 10336 10368 0x1ffffffffffffffffffffffb49de9
    0x200000000000000000000004b9c84 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 844 47)
    (hints := (join 320
        [0x3d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d,
        0x4800043000410003f0003f0003e0003e0003e0003d0003d0003d0003d0003d0003d0003d0003d]))
        (by decide +kernel)

theorem rowBound6784 : RowSum cellPiece68 10368 10400 0x1ffffffffffffffffffffffb49979
    0x200000000000000000000004b9814 :=
  rowCheck_sound constants224_valid (E := rowFormat 368 778 1282 63)
    (hints := (join 320
        [0x77000770007700077000770007700077000770007700077000770007700077000770007700077,
        0x820007d0007b00079000780007800078000780007700077000770007700077000770007700077]))
        (by decide +kernel)

theorem rowBound6785 : RowSum cellPiece68 10400 10432 0x1ffffffffffffffffffffffb49df4
    0x200000000000000000000004b9c8f :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 845 47)
    (hints := (join 320
        [0x3e0003e0003e0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d,
        0x480004400041000400003f0003f0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e]))
        (by decide +kernel)

theorem rowBound6786 : RowSum cellPiece68 10432 10464 0x1ffffffffffffffffffffffb49996
    0x200000000000000000000004b9831 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1233 60)
    (hints := (join 320
        [0x77000770007600076000760007600076000760007600076000760007600076000760007600076,
        0x810007d0007a00079000780007800077000770007700077000770007700077000770007700077]))
        (by decide +kernel)

theorem rowBound6787 : RowSum cellPiece68 10464 10496 0x1ffffffffffffffffffffffb49dff
    0x200000000000000000000004b9c9a :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 846 47)
    (hints := (join 320
        [0x3e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e,
        0x49000440004200040000400003f0003f0003f0003e0003e0003e0003e0003e0003e0003e0003e]))
        (by decide +kernel)

theorem rowBound6788 : RowSum cellPiece68 10496 10528 0x1ffffffffffffffffffffffb499b3
    0x200000000000000000000004b984e :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1232 60)
    (hints := (join 320
        [0x76000760007600076000760007600076000760007600076000760007600076000760007600076,
        0x810007c0007a00078000770007700077000760007600076000760007600076000760007600076]))
        (by decide +kernel)

theorem rowBound6789 : RowSum cellPiece68 10528 10560 0x1ffffffffffffffffffffffb49e09
    0x200000000000000000000004b9ca4 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 870 48)
    (hints := (join 320
        [0x3f0003f0003f0003f0003f0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e,
        0x4a00045000420004100040000400003f0003f0003f0003f0003f0003f0003f0003f0003f0003f]))
        (by decide +kernel)

theorem rowBound6790 : RowSum cellPiece68 10560 10592 0x1ffffffffffffffffffffffb499cf
    0x200000000000000000000004b986a :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1231 60)
    (hints := (join 320
        [0x76000750007500075000750007500075000750007500075000750007500075000750007500075,
        0x800007c0007900078000770007700076000760007600076000760007600076000760007600076]))
        (by decide +kernel)

theorem rowBound6791 : RowSum cellPiece68 10592 10624 0x1ffffffffffffffffffffffb49e13
    0x200000000000000000000004b9cae :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 871 48)
    (hints := (join 320
        [0x3f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f,
        0x4a000450004300042000410004000040000400003f0003f000400003f0003f0003f0003f0003f]))
        (by decide +kernel)

theorem rowBound6792 : RowSum cellPiece68 10624 10656 0x1ffffffffffffffffffffffb499eb
    0x200000000000000000000004b9886 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1231 60)
    (hints := (join 320
        [0x75000750007500075000750007500075000750007500075000750007500075000750007500075,
        0x800007b0007900077000760007600076000750007500075000750007500075000750007500075]))
        (by decide +kernel)

theorem rowBound6793 : RowSum cellPiece68 10656 10688 0x1ffffffffffffffffffffffb49e1d
    0x200000000000000000000004b9cb8 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 871 48)
    (hints := (join 320
        [0x400004000040000400004000040000400003f0003f0003f0003f0003f0003f0003f0003f0003f,
        0x4b000460004400042000410004100041000400004000040000400004000040000400004000040]))
        (by decide +kernel)

theorem rowBound6794 : RowSum cellPiece68 10688 10720 0x1ffffffffffffffffffffffb49a07
    0x200000000000000000000004b98a2 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1230 60)
    (hints := (join 320
        [0x74000740007400074000740007400074000740007400074000740007400074000740007400074,
        0x7f0007a0007800077000760007500075000750007500075000750007500075000750007500075]))
        (by decide +kernel)

theorem rowBound6795 : RowSum cellPiece68 10720 10752 0x1ffffffffffffffffffffffb49e26
    0x200000000000000000000004b9cc1 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 848 47)
    (hints := (join 320
        [0x40000400004000040000400004000040000400004000040000400004000040000400004000040,
        0x4b000460004400043000420004100041000410004100041000410004100041000410004000040]))
        (by decide +kernel)

theorem rowBound6796 : RowSum cellPiece68 10752 10784 0x1ffffffffffffffffffffffb49a23
    0x200000000000000000000004b98be :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1229 60)
    (hints := (join 320
        [0x74000740007400074000740007400074000740007400074000740007400074000740007400074,
        0x7f0007a0007800076000750007500075000740007400074000740007400074000740007400074]))
        (by decide +kernel)

theorem rowBound6797 : RowSum cellPiece68 10784 10816 0x1ffffffffffffffffffffffb49e2e
    0x200000000000000000000004b9cc9 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 849 47)
    (hints := (join 320
        [0x41000410004100041000410004100041000410004100041000410004000040000400004000040,
        0x4c000470004500043000420004200042000410004100041000410004100041000410004100041]))
        (by decide +kernel)

theorem rowBound6798 : RowSum cellPiece68 10816 10848 0x1ffffffffffffffffffffffb49a3e
    0x200000000000000000000004b98d9 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1204 59)
    (hints := (join 320
        [0x73000730007300073000730007300073000730007300073000730007300073000730007300073,
        0x7e000790007700076000750007400074000740007400074000740007400074000740007300073]))
        (by decide +kernel)

theorem rowBound6799 : RowSum cellPiece68 10848 10880 0x1ffffffffffffffffffffffb49e36
    0x200000000000000000000004b9cd1 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 850 47)
    (hints := (join 320
        [0x41000410004100041000410004100041000410004100041000410004100041000410004100041,
        0x4c000470004500044000430004200042000420004200042000420004200042000420004200041]))
        (by decide +kernel)

theorem rowBound6800 : RowSum cellPiece68 10880 10912 0x1ffffffffffffffffffffffb49a59
    0x200000000000000000000004b98f4 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1203 59)
    (hints := (join 320
        [0x73000730007300073000730007300073000720007200072000720007200072000720007200072,
        0x7e000790007700075000740007400074000730007300073000730007300073000730007300073]))
        (by decide +kernel)

theorem rowBound6801 : RowSum cellPiece68 10912 10944 0x1ffffffffffffffffffffffb49e3e
    0x200000000000000000000004b9cd9 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 850 47)
    (hints := (join 320
        [0x42000420004200042000420004200042000420004200042000420004200042000420004200042,
        0x4d000480004600044000430004300043000420004200042000420004200042000420004200042]))
        (by decide +kernel)

theorem rowBound6802 : RowSum cellPiece68 10944 10976 0x1ffffffffffffffffffffffb49a74
    0x200000000000000000000004b990f :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1203 59)
    (hints := (join 320
        [0x72000720007200072000720007200072000720007200072000720007200072000720007200072,
        0x7d000780007600075000740007300073000730007200073000730007300072000720007200072]))
        (by decide +kernel)

theorem fileBound314 : RowSum cellPiece68 10304 10976 0x29fffffffffffffffffffff9d0c9ea
    0x2a000000000000000000000633aca1 :=
  ((((rowBound6782.join rowBound6783).join (rowBound6784.join (rowBound6785.join
      rowBound6786))).join ((rowBound6787.join rowBound6788).join (rowBound6789.join
      (rowBound6790.join rowBound6791)))).join (((rowBound6792.join rowBound6793).join
      (rowBound6794.join (rowBound6795.join rowBound6796))).join ((rowBound6797.join
      (rowBound6798.join rowBound6799)).join (rowBound6800.join (rowBound6801.join
      rowBound6802))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
