/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 6, part 27

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound621 : RowSum cellPiece6 3078 3106 0x1c00000000000001fe2461b4800c2
    0x1c00000000000001fe2461bcc1f8b :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 25)
    (hints := (join 320
        [0x1c00c140001c010140001d010140001d010140001d010140001d014140001d014140001d01c14,
        0x1b00c140001b00c140001b00c140001b00c140001c00c140001c00c14])) (by decide +kernel)

theorem rowBound622 : RowSum cellPiece6 3106 3135 0x1d00000000000002f1ccade7c2269
    0x1d00000000000002f1ccadf04f926 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 25)
    (hints := (join 320 [0x0,
        0x1a008150001a00c14000000000000000000000000000000000000000000000000000000000000,
        0x1800416000180041600018008150001900815000190081500019008150001a008150001a00815,
        0x170001700017000170041600017004160001800416])) (by decide +kernel)

theorem rowBound623 : RowSum cellPiece6 3135 3163 0x1c0000000000000182ac2880118fd
    0x1c0000000000000182ac2888537c6 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 25)
    (hints := (join 320
        [0x1c00c140001c010140001d010140001d010140001d010140001d014140001d014140001d01c14,
        0x1b00c140001b00c140001b00c140001c00c140001c00c140001c00c14])) (by decide +kernel)

theorem rowBound624 : RowSum cellPiece6 3163 3192 0x1d000000000000023b57509893576
    0x1d000000000000023b5750a120c33 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 25)
    (hints := (join 320 [0x0,
        0x1a008150001a00c14000000000000000000000000000000000000000000000000000000000000,
        0x1800416000180041600018008150001900815000190081500019008150001a008150001a00815,
        0x170001700017000170041600017004160001800416])) (by decide +kernel)

theorem rowBound625 : RowSum cellPiece6 3192 3220 0x1c00000000000001be26eb068149b
    0x1c00000000000001be26eb0ec3364 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 25)
    (hints := (join 320
        [0x1c00c140001c010140001d010140001d010140001d010140001d014140001d014140001d01c14,
        0x1b00c140001b00c140001b00c140001b00c140001c00c140001c00c14])) (by decide +kernel)

theorem rowBound626 : RowSum cellPiece6 3220 3249 0x1d00000000000002933ca7896bc39
    0x1d00000000000002933ca791f92f6 :=
  rowCheck_sound constants128_valid (E := rowFormat 160 362 576 25)
    (hints := (join 320 [0x0,
        0x1a008150001a00c14000000000000000000000000000000000000000000000000000000000000,
        0x1800416000180041600018008150001900815000190081500019008150001a008150001a00815,
        0x170001700017000170041600017004160001800416])) (by decide +kernel)

theorem fileBound27 : RowSum cellPiece6 3078 3249 0xab0000000000000cff581b44d4272
    0xab0000000000000cff581b7742304 :=
  ((rowBound621.join (rowBound622.join rowBound623)).join (rowBound624.join (rowBound625.join
      rowBound626))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
