/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Grid.Cells
public import QED.FourLoop.SetFourA.Num.Grid.Constants1

/-!
# Group IV(a), the sum over the grid: rows of the piece 70, part 339

The numbers are written by a script. The kernel tests all of them.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.SetFourA.Num.Eval QED.FourLoop.SetFourA.Num.NodeRule
open QED.FourLoop.SetFourA.Num.NodeRow QED.FourLoop.SetFourA.Num.NodeGrid
open QED.FourLoop.SetFourA.Num.NodePiece QED.FourLoop.SetFourA.Num.NodeChunk
open QED.Quadrature.Residual (join)

namespace QED.FourLoop.SetFourA.Num.GridData

theorem rowBound7238 : RowSum cellPiece70 9672 9703 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants240_valid (E := rowFormat 400 842 1398 68)
    (hints := (join 320
        [0x87000870008700087000870008700087000870008700087000870008700087000870008700087,
        0x920008d0008b000890008800088000880008700087000870008700087000870008700087]))
        (by decide +kernel)

theorem rowBound7239 : RowSum cellPiece70 9703 9734 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 841 48)
    (hints := (join 320
        [0x3b0003b0003b0003b0003b0003b0003b0003a0003a0003a0003a0003a0003a0003a0003a0003a,
        0x45000410003e0003d0003c0003c0003b0003b0003b0003b0003b0003b0003b0003b0003b]))
        (by decide +kernel)

theorem rowBound7240 : RowSum cellPiece70 9734 9765 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1350 66)
    (hints := (join 320
        [0x86000860008600086000860008600086000860008600086000860008600086000860008600086,
        0x910008c0008a000890008800087000870008700087000870008700087000870008700087]))
        (by decide +kernel)

theorem rowBound7241 : RowSum cellPiece70 9765 9796 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 842 48)
    (hints := (join 320
        [0x3b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b0003b,
        0x46000410003f0003d0003d0003c0003c0003c0003c0003c0003c0003c0003c0003b0003b]))
        (by decide +kernel)

theorem rowBound7242 : RowSum cellPiece70 9796 9827 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1349 66)
    (hints := (join 320
        [0x86000860008600086000860008600086000860008600086000860008500085000850008500085,
        0x910008c0008a000880008700087000870008600086000860008600086000860008600086]))
        (by decide +kernel)

theorem rowBound7243 : RowSum cellPiece70 9827 9858 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 842 48)
    (hints := (join 320
        [0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003b0003b0003b0003b0003b,
        0x4700042000400003e0003d0003d0003d0003c0003c0003c0003c0003c0003c0003c0003c]))
        (by decide +kernel)

theorem rowBound7244 : RowSum cellPiece70 9858 9889 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1349 66)
    (hints := (join 320
        [0x85000850008500085000850008500085000850008500085000850008500085000850008500085,
        0x900008b00089000870008700086000860008600086000860008600086000860008500085]))
        (by decide +kernel)

theorem rowBound7245 : RowSum cellPiece70 9889 9920 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 843 48)
    (hints := (join 320
        [0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c,
        0x4700042000400003f0003e0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d]))
        (by decide +kernel)

theorem rowBound7246 : RowSum cellPiece70 9920 9951 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1348 66)
    (hints := (join 320
        [0x85000850008500085000850008500085000840008400084000840008400084000840008400084,
        0x8f0008b00088000870008600086000850008500085000850008500085000850008500085]))
        (by decide +kernel)

theorem rowBound7247 : RowSum cellPiece70 9951 9982 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 844 48)
    (hints := (join 320
        [0x3d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d,
        0x4800043000410003f0003e0003e0003e0003d0003d0003d0003d0003d0003d0003d0003d]))
        (by decide +kernel)

theorem rowBound7248 : RowSum cellPiece70 9982 10013 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1347 66)
    (hints := (join 320
        [0x84000840008400084000840008400084000840008400084000840008400084000840008400084,
        0x8f0008a00088000860008600085000850008500084000850008500084000840008400084]))
        (by decide +kernel)

theorem rowBound7249 : RowSum cellPiece70 10013 10044 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 845 48)
    (hints := (join 320
        [0x3e0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d0003d,
        0x480004300041000400003f0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e]))
        (by decide +kernel)

theorem rowBound7250 : RowSum cellPiece70 10044 10075 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants224_valid (E := rowFormat 384 810 1346 66)
    (hints := (join 320
        [0x84000840008400084000840008300083000830008300083000830008300083000830008300083,
        0x8e0008a00087000860008500085000840008400084000840008400084000840008400084]))
        (by decide +kernel)

theorem rowBound7251 : RowSum cellPiece70 10075 10106 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 845 48)
    (hints := (join 320
        [0x3e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e,
        0x490004400042000400003f0003f0003f0003e0003e0003e0003e0003e0003e0003e0003e]))
        (by decide +kernel)

theorem rowBound7252 : RowSum cellPiece70 10106 10137 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1322 65)
    (hints := (join 320
        [0x83000830008300083000830008300083000830008300083000830008300083000830008300083,
        0x8e0008900087000850008500084000840008400083000830008300083000830008300083]))
        (by decide +kernel)

theorem rowBound7253 : RowSum cellPiece70 10137 10168 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 870 49)
    (hints := (join 320
        [0x3f0003f0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e,
        0x4900044000420004100040000400003f0003f0003f0003f0003f0003f0003f0003f0003f]))
        (by decide +kernel)

theorem rowBound7254 : RowSum cellPiece70 10168 10199 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1321 65)
    (hints := (join 320
        [0x83000830008300083000820008200082000820008200082000820008200082000820008200082,
        0x8d0008900086000850008400084000830008300083000830008300083000830008300083]))
        (by decide +kernel)

theorem rowBound7255 : RowSum cellPiece70 10199 10230 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 256 554 871 49)
    (hints := (join 320
        [0x3f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f,
        0x4a0004500043000410004000040000400003f0003f0003f0003f0003f0003f0003f0003f]))
        (by decide +kernel)

theorem rowBound7256 : RowSum cellPiece70 10230 10261 0x1efffffffffffffffffffffb40ca1
    0x1f0000000000000000000004bf384 :=
  rowCheck_sound constants224_valid (E := rowFormat 376 794 1320 65)
    (hints := (join 320
        [0x82000820008200082000820008200082000820008200082000820008200082000820008200082,
        0x8d0008800086000840008300083000830008200082000820008200082000820008200082]))
        (by decide +kernel)

theorem rowBound7257 : RowSum cellPiece70 10261 10292 0x1efffffffffffffffffffffb40ca5
    0x1f0000000000000000000004bf388 :=
  rowCheck_sound constants160_valid (E := rowFormat 248 538 847 48)
    (hints := (join 320
        [0x400004000040000400003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f0003f,
        0x4a0004600043000420004100041000400004000040000400004000040000400004000040]))
        (by decide +kernel)

theorem fileBound339 : RowSum cellPiece70 9672 10292 0x26bffffffffffffffffffffa10fcbc
    0x26c000000000000000000005ef0678 :=
  ((((rowBound7238.join rowBound7239).join (rowBound7240.join (rowBound7241.join
      rowBound7242))).join ((rowBound7243.join rowBound7244).join (rowBound7245.join
      (rowBound7246.join rowBound7247)))).join (((rowBound7248.join rowBound7249).join
      (rowBound7250.join (rowBound7251.join rowBound7252))).join ((rowBound7253.join
      rowBound7254).join (rowBound7255.join (rowBound7256.join rowBound7257))))).round
      (by decide +kernel) (by decide +kernel)

end QED.FourLoop.SetFourA.Num.GridData
