/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 66, part 290

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6335 : RowSum cellPiece66 10626 10659 0x20fffffffffffffffffffffd2fb7f
    0x210000000000000000000006eb20e :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1168 57)
    (hints := (join 320
        [0x6b0006b0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a,
        0x710006f0006d0006c0006c0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b, 0x76]))
        (by decide +kernel)

theorem rowBound6336 : RowSum cellPiece66 10659 10692 0x20fffffffffffffffffffffd81994
    0x2100000000000000000000073d023 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 844 46)
    (hints := (join 320
        [0x3d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d,
        0x4300041000400003f0003e0003e0003e0003d0003d0003d0003d0003d0003d0003d0003d0003d, 0x48]))
        (by decide +kernel)

theorem rowBound6337 : RowSum cellPiece66 10692 10725 0x20fffffffffffffffffffffd3201b
    0x210000000000000000000006ed6aa :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1168 57)
    (hints := (join 320
        [0x6a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a,
        0x700006e0006c0006c0006b0006b0006b0006a0006a0006a0006a0006a0006a0006a0006a0006a, 0x75]))
        (by decide +kernel)

theorem rowBound6338 : RowSum cellPiece66 10725 10758 0x20fffffffffffffffffffffd82355
    0x2100000000000000000000073d9e4 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 845 46)
    (hints := (join 320
        [0x3e0003e0003e0003e0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d,
        0x4400042000400003f0003f0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e, 0x49]))
        (by decide +kernel)

theorem rowBound6339 : RowSum cellPiece66 10758 10791 0x20fffffffffffffffffffffd34454
    0x210000000000000000000006efae3 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1167 57)
    (hints := (join 320
        [0x6a000690006900069000690006900069000690006900069000690006900069000690006900069,
        0x700006d0006c0006b0006b0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a, 0x74]))
        (by decide +kernel)

theorem rowBound6340 : RowSum cellPiece66 10791 10824 0x20fffffffffffffffffffffd82c65
    0x2100000000000000000000073e2f4 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 846 46)
    (hints := (join 320
        [0x3e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e,
        0x440004200041000400003f0003f0003f0003e0003e0003e0003e0003e0003e0003e0003e0003e, 0x49]))
        (by decide +kernel)

theorem rowBound6341 : RowSum cellPiece66 10824 10857 0x20fffffffffffffffffffffd36828
    0x210000000000000000000006f1eb7 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1191 59)
    (hints := (join 320
        [0x69000690006900069000690006900069000690006900069000690006900069000690006900069,
        0x6f0006d0006b0006a0006a0006a0006a000690006900069000690006900069000690006900069, 0x74]))
        (by decide +kernel)

theorem rowBound6342 : RowSum cellPiece66 10857 10890 0x20fffffffffffffffffffffd834c3
    0x2100000000000000000000073eb52 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 846 46)
    (hints := (join 320
        [0x3f0003f0003f0003f0003f0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e,
        0x4500043000410004000040000400003f0003f0003f0003f0003f0003f0003f0003f0003f0003f, 0x4a]))
        (by decide +kernel)

theorem rowBound6343 : RowSum cellPiece66 10890 10923 0x20fffffffffffffffffffffd38b96
    0x210000000000000000000006f4225 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1190 59)
    (hints := (join 320
        [0x68000680006800068000680006800068000680006800068000680006800068000680006800068,
        0x6f0006c0006b0006a0006a0006900069000690006900069000690006900069000690006900069, 0x73]))
        (by decide +kernel)

theorem rowBound6344 : RowSum cellPiece66 10923 10956 0x20fffffffffffffffffffffd83c71
    0x2100000000000000000000073f300 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 871 47)
    (hints := (join 320
        [0x3f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f,
        0x450004300042000410004000040000400003f0003f00040000400003f0003f0003f0003f0003f, 0x4a]))
        (by decide +kernel)

theorem rowBound6345 : RowSum cellPiece66 10956 10989 0x20fffffffffffffffffffffd3ae9e
    0x210000000000000000000006f652d :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1189 59)
    (hints := (join 320
        [0x68000680006800068000680006800068000680006800068000680006800068000680006800068,
        0x6e0006c0006a00069000690006900068000680006800068000680006800068000680006800068, 0x73]))
        (by decide +kernel)

theorem rowBound6346 : RowSum cellPiece66 10989 11022 0x20fffffffffffffffffffffd84370
    0x2100000000000000000000073f9ff :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 872 47)
    (hints := (join 320
        [0x4000040000400004000040000400003f0003f0003f0003f0003f0003f0003f0003f0003f0003f,
        0x46000440004200041000410004100040000400004000040000400004000040000400004000040, 0x4b]))
        (by decide +kernel)

theorem rowBound6347 : RowSum cellPiece66 11022 11055 0x20fffffffffffffffffffffd3d13e
    0x210000000000000000000006f87cd :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1165 57)
    (hints := (join 320
        [0x67000670006700067000670006700067000670006700067000670006700067000670006700067,
        0x6e0006b0006a00069000690006800068000680006800068000680006800068000680006800067, 0x72]))
        (by decide +kernel)

theorem rowBound6348 : RowSum cellPiece66 11055 11088 0x20fffffffffffffffffffffd849be
    0x2100000000000000000000074004d :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 848 46)
    (hints := (join 320
        [0x40000400004000040000400004000040000400004000040000400004000040000400004000040,
        0x46000440004300042000410004100041000410004100041000410004100041000400004000040, 0x4b]))
        (by decide +kernel)

theorem rowBound6349 : RowSum cellPiece66 11088 11121 0x20fffffffffffffffffffffd3f375
    0x210000000000000000000006faa04 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1164 57)
    (hints := (join 320
        [0x67000670006700067000670006700067000670006700067000670006700067000670006700067,
        0x6d0006b0006900068000680006800067000670006700067000670006700067000670006700067, 0x72]))
        (by decide +kernel)

theorem rowBound6350 : RowSum cellPiece66 11121 11154 0x20fffffffffffffffffffffd84f5e
    0x210000000000000000000007405ed :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 849 46)
    (hints := (join 320
        [0x41000410004100041000410004100041000410004100040000400004000040000400004000040,
        0x47000450004300042000420004200041000410004100041000410004100041000410004100041, 0x4c]))
        (by decide +kernel)

theorem rowBound6351 : RowSum cellPiece66 11154 11187 0x20fffffffffffffffffffffd41542
    0x210000000000000000000006fcbd1 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1115 55)
    (hints := (join 320
        [0x66000660006600066000660006600066000660006600066000660006600066000660006600066,
        0x6d0006a0006900068000670006700067000670006700067000670006700067000670006600066, 0x71]))
        (by decide +kernel)

theorem rowBound6352 : RowSum cellPiece66 11187 11220 0x20fffffffffffffffffffffd85450
    0x21000000000000000000000740adf :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 850 46)
    (hints := (join 320
        [0x41000410004100041000410004100041000410004100041000410004100041000410004100041,
        0x48000450004400043000420004200042000420004200042000420004200042000420004100041, 0x4c]))
        (by decide +kernel)

theorem rowBound6353 : RowSum cellPiece66 11220 11253 0x20fffffffffffffffffffffd436a3
    0x210000000000000000000006fed32 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1114 55)
    (hints := (join 320
        [0x66000660006600066000660006600066000660006600066000650006500065000650006500065,
        0x6c0006a0006800067000670006700066000660006600066000660006600066000660006600066, 0x71]))
        (by decide +kernel)

theorem rowBound6354 : RowSum cellPiece66 11253 11286 0x20fffffffffffffffffffffd85894
    0x21000000000000000000000740f23 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 851 46)
    (hints := (join 320
        [0x42000420004200042000420004200042000420004200042000420004200042000420004200042,
        0x48000460004400043000430004300042000420004200042000420004200042000420004200042, 0x4d]))
        (by decide +kernel)

theorem rowBound6355 : RowSum cellPiece66 11286 11319 0x20fffffffffffffffffffffd45798
    0x21000000000000000000000700e27 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1114 55)
    (hints := (join 320
        [0x65000650006500065000650006500065000650006500065000650006500065000650006500065,
        0x6b000690006800067000660006600066000660006600066000660006600066000650006500065, 0x70]))
        (by decide +kernel)

theorem fileBound290 : RowSum cellPiece66 10626 11319 0x2b4ffffffffffffffffffffc8ace6c
    0x2b500000000000000000000950c827 :=
  ((((rowBound6335.join rowBound6336).join (rowBound6337.join (rowBound6338.join
      rowBound6339))).join ((rowBound6340.join rowBound6341).join (rowBound6342.join
      (rowBound6343.join rowBound6344)))).join (((rowBound6345.join rowBound6346).join
      (rowBound6347.join (rowBound6348.join rowBound6349))).join ((rowBound6350.join
      (rowBound6351.join rowBound6352)).join (rowBound6353.join (rowBound6354.join
      rowBound6355))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
