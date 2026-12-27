/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 66, part 289

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound6314 : RowSum cellPiece66 9933 9966 0x20fffffffffffffffffffffd78003
    0x21000000000000000000000733692 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 813 45)
    (hints := (join 320
        [0x38000370003700037000370003700037000370003700037000370003700037000370003700037,
        0x3e0003b0003a00039000390003800038000380003800038000380003800038000380003800038, 0x42]))
        (by decide +kernel)

theorem rowBound6315 : RowSum cellPiece66 9966 9999 0x20fffffffffffffffffffffd1790c
    0x210000000000000000000006d2f9b :=
  rowCheck_sound constants208_valid (E := rowFormat 352 746 1223 60)
    (hints := (join 320
        [0x70000700007000070000700006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f,
        0x76000740007200071000710007100070000700007000070000700007000070000700007000070, 0x7b]))
        (by decide +kernel)

theorem rowBound6316 : RowSum cellPiece66 9999 10032 0x20fffffffffffffffffffffd79182
    0x21000000000000000000000734811 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 813 45)
    (hints := (join 320
        [0x38000380003800038000380003800038000380003800038000380003800038000380003800038,
        0x3e0003c0003a00039000390003900039000380003800038000380003800038000380003800038, 0x43]))
        (by decide +kernel)

theorem rowBound6317 : RowSum cellPiece66 10032 10065 0x20fffffffffffffffffffffd1a14b
    0x210000000000000000000006d57da :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1199 59)
    (hints := (join 320
        [0x6f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f0006f,
        0x750007300072000710007000070000700006f0006f0006f0006f0006f0006f0006f0006f0006f, 0x7a]))
        (by decide +kernel)

theorem rowBound6318 : RowSum cellPiece66 10065 10098 0x20fffffffffffffffffffffd7a24a
    0x210000000000000000000007358d9 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 814 45)
    (hints := (join 320
        [0x39000380003800038000380003800038000380003800038000380003800038000380003800038,
        0x3f0003c0003b0003a0003a0003900039000390003900039000390003900039000390003900039, 0x43]))
        (by decide +kernel)

theorem rowBound6319 : RowSum cellPiece66 10098 10131 0x20fffffffffffffffffffffd1c932
    0x210000000000000000000006d7fc1 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1198 59)
    (hints := (join 320
        [0x6f0006f0006f0006f0006f0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e,
        0x7500073000710007000070000700006f0006f0006f0006f0006f0006f0006f0006f0006f0006f, 0x7a]))
        (by decide +kernel)

theorem rowBound6320 : RowSum cellPiece66 10131 10164 0x20fffffffffffffffffffffd7b25d
    0x210000000000000000000007368ec :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 815 45)
    (hints := (join 320
        [0x39000390003900039000390003900039000390003900039000390003900039000390003900039,
        0x3f0003d0003b0003a0003a0003a0003a000390003900039000390003900039000390003900039, 0x44]))
        (by decide +kernel)

theorem rowBound6321 : RowSum cellPiece66 10164 10197 0x20fffffffffffffffffffffd1f0c0
    0x210000000000000000000006da74f :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1198 59)
    (hints := (join 320
        [0x6e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e,
        0x740007200071000700006f0006f0006f0006e0006e0006e0006e0006e0006e0006e0006e0006e, 0x79]))
        (by decide +kernel)

theorem rowBound6322 : RowSum cellPiece66 10197 10230 0x20fffffffffffffffffffffd7c1bb
    0x2100000000000000000000073784a :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 815 45)
    (hints := (join 320
        [0x3a000390003900039000390003900039000390003900039000390003900039000390003900039,
        0x400003d0003c0003b0003b0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a, 0x44]))
        (by decide +kernel)

theorem rowBound6323 : RowSum cellPiece66 10230 10263 0x20fffffffffffffffffffffd217f3
    0x210000000000000000000006dce82 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1197 59)
    (hints := (join 320
        [0x6e0006e0006e0006e0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d,
        0x7400072000700006f0006f0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e0006e, 0x79]))
        (by decide +kernel)

theorem rowBound6324 : RowSum cellPiece66 10263 10296 0x20fffffffffffffffffffffd7d064
    0x210000000000000000000007386f3 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 816 45)
    (hints := (join 320
        [0x3a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a,
        0x400003e0003c0003c0003b0003b0003b0003a0003a0003a0003a0003a0003a0003a0003a0003a, 0x45]))
        (by decide +kernel)

theorem rowBound6325 : RowSum cellPiece66 10296 10329 0x20fffffffffffffffffffffd23ecb
    0x210000000000000000000006df55a :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1196 59)
    (hints := (join 320
        [0x6d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d,
        0x7300071000700006f0006e0006e0006e0006d0006d0006d0006d0006d0006d0006d0006d0006d, 0x78]))
        (by decide +kernel)

theorem rowBound6326 : RowSum cellPiece66 10329 10362 0x20fffffffffffffffffffffd7de58
    0x210000000000000000000007394e7 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 817 45)
    (hints := (join 320
        [0x3b0003b0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a0003a,
        0x410003e0003d0003c0003c0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b, 0x45]))
        (by decide +kernel)

theorem rowBound6327 : RowSum cellPiece66 10362 10395 0x20fffffffffffffffffffffd26546
    0x210000000000000000000006e1bd5 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1195 59)
    (hints := (join 320
        [0x6d0006d0006d0006d0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c,
        0x73000710006f0006e0006e0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d0006d, 0x78]))
        (by decide +kernel)

theorem rowBound6328 : RowSum cellPiece66 10395 10428 0x20fffffffffffffffffffffd7eb97
    0x2100000000000000000000073a226 :=
  rowCheck_sound constants160_valid (E := rowFormat 240 522 818 45)
    (hints := (join 320
        [0x3b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b,
        0x410003f0003d0003d0003c0003c0003c0003b0003b0003b0003b0003b0003b0003b0003b0003b, 0x46]))
        (by decide +kernel)

theorem rowBound6329 : RowSum cellPiece66 10428 10461 0x20fffffffffffffffffffffd28b63
    0x210000000000000000000006e41f2 :=
  rowCheck_sound constants208_valid (E := rowFormat 344 730 1195 59)
    (hints := (join 320
        [0x6c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c,
        0x72000700006f0006e0006d0006d0006d0006c0006c0006c0006c0006c0006c0006c0006c0006c, 0x77]))
        (by decide +kernel)

theorem rowBound6330 : RowSum cellPiece66 10461 10494 0x20fffffffffffffffffffffd7f823
    0x2100000000000000000000073aeb2 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 842 46)
    (hints := (join 320
        [0x3c0003c0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b,
        0x42000400003e0003d0003d0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c, 0x47]))
        (by decide +kernel)

theorem rowBound6331 : RowSum cellPiece66 10494 10527 0x20fffffffffffffffffffffd2b122
    0x210000000000000000000006e67b1 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1170 57)
    (hints := (join 320
        [0x6c0006c0006c0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b,
        0x72000700006e0006d0006d0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c0006c, 0x77]))
        (by decide +kernel)

theorem rowBound6332 : RowSum cellPiece66 10527 10560 0x20fffffffffffffffffffffd803fc
    0x2100000000000000000000073ba8b :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 843 46)
    (hints := (join 320
        [0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c,
        0x42000400003f0003e0003d0003d0003d0003c0003c0003c0003c0003c0003c0003c0003c0003c, 0x47]))
        (by decide +kernel)

theorem rowBound6333 : RowSum cellPiece66 10560 10593 0x20fffffffffffffffffffffd2d681
    0x210000000000000000000006e8d10 :=
  rowCheck_sound constants208_valid (E := rowFormat 336 714 1169 57)
    (hints := (join 320
        [0x6b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b0006b,
        0x710006f0006e0006d0006c0006c0006c0006b0006b0006b0006b0006b0006b0006b0006b0006b, 0x76]))
        (by decide +kernel)

theorem rowBound6334 : RowSum cellPiece66 10593 10626 0x20fffffffffffffffffffffd80f21
    0x2100000000000000000000073c5b0 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 843 46)
    (hints := (join 320
        [0x3d0003d0003d0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c,
        0x43000410003f0003e0003e0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d, 0x48]))
        (by decide +kernel)

theorem fileBound289 : RowSum cellPiece66 9933 10626 0x2b4ffffffffffffffffffffc7b70cd
    0x2b5000000000000000000009416a88 :=
  ((((rowBound6314.join rowBound6315).join (rowBound6316.join (rowBound6317.join
      rowBound6318))).join ((rowBound6319.join rowBound6320).join (rowBound6321.join
      (rowBound6322.join rowBound6323)))).join (((rowBound6324.join rowBound6325).join
      (rowBound6326.join (rowBound6327.join rowBound6328))).join ((rowBound6329.join
      (rowBound6330.join rowBound6331)).join (rowBound6332.join (rowBound6333.join
      rowBound6334))))).round (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
