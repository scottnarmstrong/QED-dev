/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 343

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7319 : RowSum cellPiece70 12183 12214 0x1efffffffffffffffffffffb40ca6
    0x1f0000000000000000000004bf389 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 967 52)
    (hints := (join 320
        [0x51000510005100051000510005100051000510005100051000510005100051000510005100051,
        0x5c0005700055000530005300052000520005200051000510005100051000510005100051]))
        (by decide +kernel)

theorem rowBound7320 : RowSum cellPiece70 12214 12245 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1224 61)
    (hints := (join 320
        [0x70000700007000070000700007000070000700007000070000700007000070000700007000070,
        0x7b0007600074000720007100071000710007000070000700007000070000700007000070]))
        (by decide +kernel)

theorem rowBound7321 : RowSum cellPiece70 12245 12276 0x1efffffffffffffffffffffb40ca6
    0x1f0000000000000000000004bf389 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 968 52)
    (hints := (join 320
        [0x52000520005200052000520005200052000510005100051000510005100051000510005100051,
        0x5c0005800055000540005300053000520005200052000520005200052000520005200052]))
        (by decide +kernel)

theorem rowBound7322 : RowSum cellPiece70 12276 12307 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1223 61)
    (hints := (join 320
        [0x6f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f,
        0x7a000750007300071000710007000070000700007000070000700007000070000700006f]))
        (by decide +kernel)

theorem rowBound7323 : RowSum cellPiece70 12307 12338 0x1efffffffffffffffffffffb40ca6
    0x1f0000000000000000000004bf389 :=
  rowCheck_sound constants176_valid (E := rowFormat 280 602 968 52)
    (hints := (join 320
        [0x52000520005200052000520005200052000520005200052000520005200052000520005200052,
        0x5d0005800056000550005400053000530005300053000530005300053000530005300052]))
        (by decide +kernel)

theorem rowBound7324 : RowSum cellPiece70 12338 12369 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1198 60)
    (hints := (join 320
        [0x6f0006f0006f0006f0006f0006f0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e,
        0x7900075000720007100070000700006f0006f0006f0006f0006f0006f0006f0006f0006f]))
        (by decide +kernel)

theorem rowBound7325 : RowSum cellPiece70 12369 12400 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 993 53)
    (hints := (join 320
        [0x53000530005300053000530005300053000530005300053000530005300053000530005300053,
        0x5e0005900057000550005400054000540005300053000530005300053000530005300053]))
        (by decide +kernel)

theorem rowBound7326 : RowSum cellPiece70 12400 12431 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1198 60)
    (hints := (join 320
        [0x6e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e,
        0x79000740007200070000700006f0006f0006f0006e0006e0006e0006e0006e0006e0006e]))
        (by decide +kernel)

theorem rowBound7327 : RowSum cellPiece70 12431 12462 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 994 53)
    (hints := (join 320
        [0x54000540005300053000530005300053000530005300053000530005300053000530005300053,
        0x5e0005900057000560005500055000540005400054000540005400054000540005400054]))
        (by decide +kernel)

theorem rowBound7328 : RowSum cellPiece70 12462 12493 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1197 60)
    (hints := (join 320
        [0x6e0006e0006e0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d,
        0x780007300071000700006f0006f0006e0006e0006e0006e0006e0006e0006e0006e0006e]))
        (by decide +kernel)

theorem rowBound7329 : RowSum cellPiece70 12493 12524 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 995 53)
    (hints := (join 320
        [0x54000540005400054000540005400054000540005400054000540005400054000540005400054,
        0x5f0005a00058000560005500055000550005500054000540005400054000540005400054]))
        (by decide +kernel)

theorem rowBound7330 : RowSum cellPiece70 12524 12555 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1196 60)
    (hints := (join 320
        [0x6d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d,
        0x7800073000710006f0006e0006e0006e0006d0006d0006d0006d0006d0006d0006d0006d]))
        (by decide +kernel)

theorem rowBound7331 : RowSum cellPiece70 12555 12586 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 996 53)
    (hints := (join 320
        [0x55000550005500055000550005500054000540005400054000540005400054000540005400054,
        0x5f0005b00058000570005600056000550005500055000550005500055000550005500055]))
        (by decide +kernel)

theorem rowBound7332 : RowSum cellPiece70 12586 12617 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1195 60)
    (hints := (join 320
        [0x6c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c,
        0x7700072000700006f0006e0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d]))
        (by decide +kernel)

theorem rowBound7333 : RowSum cellPiece70 12617 12648 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 997 53)
    (hints := (join 320
        [0x55000550005500055000550005500055000550005500055000550005500055000550005500055,
        0x600005b00059000570005700056000560005600056000560005600056000560005500055]))
        (by decide +kernel)

theorem rowBound7334 : RowSum cellPiece70 12648 12679 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1194 60)
    (hints := (join 320
        [0x6c0006c0006c0006c0006c0006c0006c0006c0006b0006b0006b0006b0006b0006b0006b0006b,
        0x76000720006f0006e0006d0006d0006c0006c0006c0006c0006c0006c0006c0006c0006c]))
        (by decide +kernel)

theorem rowBound7335 : RowSum cellPiece70 12679 12710 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants176_valid (E := rowFormat 288 618 997 53)
    (hints := (join 320
        [0x56000560005600056000560005600056000560005600056000560005600056000560005600056,
        0x610005c0005a000580005700057000570005600056000560005600056000560005600056]))
        (by decide +kernel)

theorem rowBound7336 : RowSum cellPiece70 12710 12741 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1194 60)
    (hints := (join 320
        [0x6b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b,
        0x76000710006f0006d0006d0006c0006c0006c0006b0006b0006b0006b0006b0006b0006b]))
        (by decide +kernel)

theorem rowBound7337 : RowSum cellPiece70 12741 12772 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 304 650 1046 55)
    (hints := (join 320
        [0x57000560005600056000560005600056000560005600056000560005600056000560005600056,
        0x610005c0005a000590005800057000570005700057000570005700057000570005700057]))
        (by decide +kernel)

theorem rowBound7338 : RowSum cellPiece70 12772 12803 0x1efffffffffffffffffffffb40ca4
    0x1f0000000000000000000004bf387 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1169 59)
    (hints := (join 320
        [0x6b0006b0006b0006b0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a0006a,
        0x75000710006e0006d0006c0006c0006b0006b0006b0006b0006b0006b0006b0006b0006b]))
        (by decide +kernel)

theorem rowBound7339 : RowSum cellPiece70 12803 12834 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants192_valid (E := rowFormat 312 666 1071 56)
    (hints := (join 320
        [0x57000570005700057000570005700057000570005700057000570005700057000570005700057,
        0x620005d0005b000590005800058000580005700057000570005700057000570005700057]))
        (by decide +kernel)

theorem fileBound343 : RowSum cellPiece70 12183 12834 0x28affffffffffffffffffff9c50982
    0x28b0000000000000000000063afa21 :=
  ((((rowBound7319.join rowBound7320).join (rowBound7321.join (rowBound7322.join
      rowBound7323))).join ((rowBound7324.join rowBound7325).join (rowBound7326.join
      (rowBound7327.join rowBound7328)))).join (((rowBound7329.join rowBound7330).join
      (rowBound7331.join (rowBound7332.join rowBound7333))).join ((rowBound7334.join
      (rowBound7335.join rowBound7336)).join (rowBound7337.join (rowBound7338.join
      rowBound7339))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
