/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 344

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7340 : RowSum cellPiece70 12834 12865 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1168 59)
    (hints := (join 320
        [0x6a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a,
        0x75000700006e0006c0006b0006b0006b0006a0006a0006a0006a0006a0006a0006a0006a]))
        (by decide +kernel)

theorem rowBound7341 : RowSum cellPiece70 12865 12896 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1071 56)
    (hints := (join 320
        [0x58000580005800058000570005700057000570005700057000570005700057000570005700057,
        0x620005e0005b0005a0005900059000580005800058000580005800058000580005800058]))
        (by decide +kernel)

theorem rowBound7342 : RowSum cellPiece70 12896 12927 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1167 59)
    (hints := (join 320
        [0x6a000690006900069000690006900069000690006900069000690006900069000690006900069,
        0x740006f0006d0006c0006b0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a]))
        (by decide +kernel)

theorem rowBound7343 : RowSum cellPiece70 12927 12958 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1072 56)
    (hints := (join 320
        [0x58000580005800058000580005800058000580005800058000580005800058000580005800058,
        0x630005e0005c0005a0005a00059000590005900059000590005900059000580005800058]))
        (by decide +kernel)

theorem rowBound7344 : RowSum cellPiece70 12958 12989 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1166 59)
    (hints := (join 320
        [0x69000690006900069000690006900069000690006900069000690006900068000680006800068,
        0x740006f0006d0006b0006a0006a0006a0006900069000690006900069000690006900069]))
        (by decide +kernel)

theorem rowBound7345 : RowSum cellPiece70 12989 13020 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1049 55)
    (hints := (join 320
        [0x59000590005900059000590005900059000590005900059000590005800058000580005800058,
        0x640005f0005c0005b0005a0005a0005a0005900059000590005900059000590005900059]))
        (by decide +kernel)

theorem rowBound7346 : RowSum cellPiece70 13020 13051 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1190 60)
    (hints := (join 320
        [0x68000680006800068000680006800068000680006800068000680006800068000680006800068,
        0x730006e0006c0006a0006a00069000690006900069000690006900069000680006800068]))
        (by decide +kernel)

theorem rowBound7347 : RowSum cellPiece70 13051 13082 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1050 55)
    (hints := (join 320
        [0x5a000590005900059000590005900059000590005900059000590005900059000590005900059,
        0x640005f0005d0005c0005b0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a]))
        (by decide +kernel)

theorem rowBound7348 : RowSum cellPiece70 13082 13113 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1189 60)
    (hints := (join 320
        [0x68000680006800068000680006700067000670006700067000670006700067000670006700067,
        0x720006e0006b0006a0006900069000680006800068000680006800068000680006800068]))
        (by decide +kernel)

theorem rowBound7349 : RowSum cellPiece70 13113 13144 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1051 55)
    (hints := (join 320
        [0x5a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a,
        0x65000600005e0005c0005b0005b0005b0005a0005a0005a0005a0005a0005a0005a0005a]))
        (by decide +kernel)

theorem rowBound7350 : RowSum cellPiece70 13144 13175 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1188 60)
    (hints := (join 320
        [0x67000670006700067000670006700067000670006700067000670006700067000670006700067,
        0x720006d0006b000690006800068000680006700067000670006700067000670006700067]))
        (by decide +kernel)

theorem rowBound7351 : RowSum cellPiece70 13175 13206 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1051 55)
    (hints := (join 320
        [0x5b0005b0005b0005b0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a0005a,
        0x65000610005e0005d0005c0005c0005b0005b0005b0005b0005b0005b0005b0005b0005b]))
        (by decide +kernel)

theorem rowBound7352 : RowSum cellPiece70 13206 13237 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1163 59)
    (hints := (join 320
        [0x67000660006600066000660006600066000660006600066000660006600066000660006600066,
        0x710006c0006a000690006800067000670006700067000670006700067000670006700067]))
        (by decide +kernel)

theorem rowBound7353 : RowSum cellPiece70 13237 13268 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1076 56)
    (hints := (join 320
        [0x5b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b0005b,
        0x66000610005f0005d0005d0005c0005c0005c0005b0005b0005b0005b0005b0005b0005b]))
        (by decide +kernel)

theorem rowBound7354 : RowSum cellPiece70 13268 13299 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1114 57)
    (hints := (join 320
        [0x66000660006600066000660006600066000660006600066000660006600066000660006600066,
        0x710006c0006a000680006700067000670006600066000660006600066000660006600066]))
        (by decide +kernel)

theorem rowBound7355 : RowSum cellPiece70 13299 13330 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1077 56)
    (hints := (join 320
        [0x5c0005c0005c0005c0005c0005c0005c0005c0005b0005b0005b0005b0005b0005b0005b0005b,
        0x66000620005f0005e0005d0005d0005c0005c0005c0005c0005c0005c0005c0005c0005c]))
        (by decide +kernel)

theorem rowBound7356 : RowSum cellPiece70 13330 13361 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1114 57)
    (hints := (join 320
        [0x65000650006500065000650006500065000650006500065000650006500065000650006500065,
        0x700006b00069000670006700066000660006600066000660006600066000660006500065]))
        (by decide +kernel)

theorem rowBound7357 : RowSum cellPiece70 13361 13392 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1078 56)
    (hints := (join 320
        [0x5c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c0005c,
        0x6700062000600005f0005e0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d]))
        (by decide +kernel)

theorem rowBound7358 : RowSum cellPiece70 13392 13423 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 320 682 1113 57)
    (hints := (join 320
        [0x65000650006500065000650006400064000640006400064000640006400064000640006400064,
        0x6f0006b00068000670006600066000650006500065000650006500065000650006500065]))
        (by decide +kernel)

theorem rowBound7359 : RowSum cellPiece70 13423 13454 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1079 56)
    (hints := (join 320
        [0x5d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d0005d,
        0x6800063000610005f0005e0005e0005e0005d0005d0005d0005d0005d0005d0005d0005d]))
        (by decide +kernel)

theorem fileBound344 : RowSum cellPiece70 12834 13454 0x26bffffffffffffffffffffa10fce0
    0x26c000000000000000000005ef069c :=
  ((((rowBound7340.join rowBound7341).join (rowBound7342.join (rowBound7343.join
      rowBound7344))).join ((rowBound7345.join rowBound7346).join (rowBound7347.join
      (rowBound7348.join rowBound7349)))).join (((rowBound7350.join rowBound7351).join
      (rowBound7352.join (rowBound7353.join rowBound7354))).join ((rowBound7355.join
      rowBound7356).join (rowBound7357.join (rowBound7358.join rowBound7359))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
