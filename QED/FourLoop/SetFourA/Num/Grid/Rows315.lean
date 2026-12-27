/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 68, part 315

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6803 : RowSum cellPiece68 10976 11008 0x1ffffffffffffffffffffffb49e45
    0x200000000000000000000004b9ce0 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 851 47)
    (hints := (join 320
        [0x43000420004200042000420004200042000420004200042000420004200042000420004200042,
        0x4d000490004600045000440004400043000430004300043000430004300043000430004300043]))
        (by decide +kernel)

theorem rowBound6804 : RowSum cellPiece68 11008 11040 0x1ffffffffffffffffffffffb49a8e
    0x200000000000000000000004b9929 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1202 59)
    (hints := (join 320
        [0x72000720007200072000720007100071000710007100071000710007100071000710007100071,
        0x7d000780007500074000730007300072000720007200072000720007200072000720007200072]))
        (by decide +kernel)

theorem rowBound6805 : RowSum cellPiece68 11040 11072 0x1ffffffffffffffffffffffb49e4b
    0x200000000000000000000004b9ce6 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 852 47)
    (hints := (join 320
        [0x43000430004300043000430004300043000430004300043000430004300043000430004300043,
        0x4e000490004700045000440004400044000430004300043000430004300043000430004300043]))
        (by decide +kernel)

theorem rowBound6806 : RowSum cellPiece68 11072 11104 0x1ffffffffffffffffffffffb49aa9
    0x200000000000000000000004b9944 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1202 59)
    (hints := (join 320
        [0x71000710007100071000710007100071000710007100071000710007100071000710007100071,
        0x7c000770007500073000730007200072000720007100071000710007100071000710007100071]))
        (by decide +kernel)

theorem rowBound6807 : RowSum cellPiece68 11104 11136 0x1ffffffffffffffffffffffb49e51
    0x200000000000000000000004b9cec :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 877 48)
    (hints := (join 320
        [0x44000440004300043000430004300043000430004300043000430004300043000430004300043,
        0x4e0004a0004700046000450004500044000440004400044000440004400044000440004400044]))
        (by decide +kernel)

theorem rowBound6808 : RowSum cellPiece68 11136 11168 0x1ffffffffffffffffffffffb49ac3
    0x200000000000000000000004b995e :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1225 60)
    (hints := (join 320
        [0x71000710007100070000700007000070000700007000070000700007000070000700007000070,
        0x7b000770007400073000720007200071000710007100071000710007100071000710007100071]))
        (by decide +kernel)

theorem rowBound6809 : RowSum cellPiece68 11168 11200 0x1ffffffffffffffffffffffb49e57
    0x200000000000000000000004b9cf2 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 878 48)
    (hints := (join 320
        [0x44000440004400044000440004400044000440004400044000440004400044000440004400044,
        0x4f0004a0004800046000460004500045000450004400044000440004400044000440004400044]))
        (by decide +kernel)

theorem rowBound6810 : RowSum cellPiece68 11200 11232 0x1ffffffffffffffffffffffb49adc
    0x200000000000000000000004b9977 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1224 60)
    (hints := (join 320
        [0x70000700007000070000700007000070000700007000070000700007000070000700007000070,
        0x7b000760007400072000710007100071000710007000070000700007000070000700007000070]))
        (by decide +kernel)

theorem rowBound6811 : RowSum cellPiece68 11232 11264 0x1ffffffffffffffffffffffb49e5c
    0x200000000000000000000004b9cf7 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 878 48)
    (hints := (join 320
        [0x45000450004500045000440004400044000440004400044000440004400044000440004400044,
        0x4f0004b0004800047000460004600045000450004500045000450004500045000450004500045]))
        (by decide +kernel)

theorem rowBound6812 : RowSum cellPiece68 11264 11296 0x1ffffffffffffffffffffffb49af6
    0x200000000000000000000004b9991 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1223 60)
    (hints := (join 320
        [0x700006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f,
        0x7a000760007300072000710007100070000700007000070000700007000070000700007000070]))
        (by decide +kernel)

theorem rowBound6813 : RowSum cellPiece68 11296 11328 0x1ffffffffffffffffffffffb49e60
    0x200000000000000000000004b9cfb :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 879 48)
    (hints := (join 320
        [0x45000450004500045000450004500045000450004500045000450004500045000450004500045,
        0x500004b0004900047000470004600046000460004500045000450004500045000450004500045]))
        (by decide +kernel)

theorem rowBound6814 : RowSum cellPiece68 11328 11360 0x1ffffffffffffffffffffffb49b0f
    0x200000000000000000000004b99aa :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1199 59)
    (hints := (join 320
        [0x6f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f,
        0x7a0007500073000710007000070000700006f0006f0006f0006f0006f0006f0006f0006f0006f]))
        (by decide +kernel)

theorem rowBound6815 : RowSum cellPiece68 11360 11392 0x1ffffffffffffffffffffffb49e65
    0x200000000000000000000004b9d00 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 879 48)
    (hints := (join 320
        [0x46000460004600046000460004600045000450004500045000450004500045000450004500045,
        0x510004c0004a00048000470004700047000460004600046000460004600046000460004600046]))
        (by decide +kernel)

theorem rowBound6816 : RowSum cellPiece68 11392 11424 0x1ffffffffffffffffffffffb49b28
    0x200000000000000000000004b99c3 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1198 59)
    (hints := (join 320
        [0x6e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e,
        0x79000740007200071000700006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f]))
        (by decide +kernel)

theorem rowBound6817 : RowSum cellPiece68 11424 11456 0x1ffffffffffffffffffffffb49e68
    0x200000000000000000000004b9d03 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 880 48)
    (hints := (join 320
        [0x46000460004600046000460004600046000460004600046000460004600046000460004600046,
        0x510004c0004a00049000480004700047000470004700047000470004700047000470004600046]))
        (by decide +kernel)

theorem rowBound6818 : RowSum cellPiece68 11456 11488 0x1ffffffffffffffffffffffb49b40
    0x200000000000000000000004b99db :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1197 59)
    (hints := (join 320
        [0x6e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006d0006d0006d0006d,
        0x790007400072000700006f0006f0006f0006e0006e0006e0006e0006e0006e0006e0006e0006e]))
        (by decide +kernel)

theorem rowBound6819 : RowSum cellPiece68 11488 11520 0x1ffffffffffffffffffffffb49e6b
    0x200000000000000000000004b9d06 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 953 51)
    (hints := (join 320
        [0x47000470004700047000470004700047000470004700047000470004700047000470004700047,
        0x520004d0004b00049000480004800048000470004700047000470004700047000470004700047]))
        (by decide +kernel)

theorem rowBound6820 : RowSum cellPiece68 11520 11552 0x1ffffffffffffffffffffffb49b59
    0x200000000000000000000004b99f4 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1196 59)
    (hints := (join 320
        [0x6d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d,
        0x780007300071000700006f0006e0006e0006e0006e0006e0006e0006e0006e0006e0006d0006d]))
        (by decide +kernel)

theorem rowBound6821 : RowSum cellPiece68 11552 11584 0x1ffffffffffffffffffffffb49e6e
    0x200000000000000000000004b9d09 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 954 51)
    (hints := (join 320
        [0x47000470004700047000470004700047000470004700047000470004700047000470004700047,
        0x520004d0004b0004a000490004800048000480004800048000480004800048000480004800048]))
        (by decide +kernel)

theorem rowBound6822 : RowSum cellPiece68 11584 11616 0x1ffffffffffffffffffffffb49b71
    0x200000000000000000000004b9a0c :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1195 59)
    (hints := (join 320
        [0x6d0006d0006d0006d0006d0006d0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c,
        0x7800073000710006f0006e0006e0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d]))
        (by decide +kernel)

theorem rowBound6823 : RowSum cellPiece68 11616 11648 0x1ffffffffffffffffffffffb49e70
    0x200000000000000000000004b9d0b :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 955 51)
    (hints := (join 320
        [0x48000480004800048000480004800048000480004800048000480004800048000480004800048,
        0x530004e0004c0004a000490004900049000480004800048000480004800048000480004800048]))
        (by decide +kernel)

theorem fileBound315 : RowSum cellPiece68 10976 11648 0x29fffffffffffffffffffff9d0dc17
    0x2a000000000000000000000633bece :=
  ((((rowBound6803.join rowBound6804).join (rowBound6805.join (rowBound6806.join
      rowBound6807))).join ((rowBound6808.join rowBound6809).join (rowBound6810.join
      (rowBound6811.join rowBound6812)))).join (((rowBound6813.join rowBound6814).join
      (rowBound6815.join (rowBound6816.join rowBound6817))).join ((rowBound6818.join
      (rowBound6819.join rowBound6820)).join (rowBound6821.join (rowBound6822.join
      rowBound6823))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
