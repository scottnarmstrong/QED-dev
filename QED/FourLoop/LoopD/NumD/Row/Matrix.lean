/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCheck
public import QED.FourLoop.LoopD.NumD.Row.MatrixA

/-!
# The system of the row, as stored numbers
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The factors of a leading coefficient. -/
def f30 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f31 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f32 : ℤ × List (List ℤ) :=
  (378,
    [[-1, 4], [0, 1]])

/-- The factors of a leading coefficient. -/
def f33 : ℤ × List (List ℤ) :=
  (189,
    [[-1, 4], [0, 1]])

/-- The factors of a leading coefficient. -/
def f34 : ℤ × List (List ℤ) :=
  (189,
    [[-4, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f35 : ℤ × List (List ℤ) :=
  (63,
    [[-4, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f36 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f37 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f38 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f39 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f40 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f41 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f42 : ℤ × List (List ℤ) :=
  (378,
    [[-1, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f43 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f44 : ℤ × List (List ℤ) :=
  (1512,
    [[-1, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f45 : ℤ × List (List ℤ) :=
  (1512,
    [[-1, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f46 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f47 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f48 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f49 : ℤ × List (List ℤ) :=
  (756,
    [[-1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f50 : ℤ × List (List ℤ) :=
  (1512,
    [[-1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f51 : ℤ × List (List ℤ) :=
  (378,
    [[-1, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f52 : ℤ × List (List ℤ) :=
  (756,
    [[-1, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f53 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f54 : ℤ × List (List ℤ) :=
  (1512,
    [[-1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f55 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f56 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f57 : ℤ × List (List ℤ) :=
  (378,
    [[-1, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f58 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f59 : ℤ × List (List ℤ) :=
  (378,
    [[-1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f60 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f61 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f62 : ℤ × List (List ℤ) :=
  (126,
    [[-1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f63 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f64 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f65 : ℤ × List (List ℤ) :=
  (7,
    [[0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f66 : ℤ × List (List ℤ) :=
  (756,
    [[1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f67 : ℤ × List (List ℤ) :=
  (1512,
    [[1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f68 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f69 : ℤ × List (List ℤ) :=
  (756,
    [[-1, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f70 : ℤ × List (List ℤ) :=
  (189,
    [[0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f71 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f72 : ℤ × List (List ℤ) :=
  (378,
    [[-1, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f73 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f74 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f75 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f76 : ℤ × List (List ℤ) :=
  (189,
    [[-1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f77 : ℤ × List (List ℤ) :=
  (756,
    [[-1, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f78 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f79 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f80 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f81 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f82 : ℤ × List (List ℤ) :=
  (189,
    [[-1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f83 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f84 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f85 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [-1, 1], [-1, 1], [1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f86 : ℤ × List (List ℤ) :=
  (756,
    [[-1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f87 : ℤ × List (List ℤ) :=
  (378,
    [[-1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f88 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [0, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f89 : ℤ × List (List ℤ) :=
  (756,
    [[-1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f90 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [-1, 1], [-1, 1], [1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f91 : ℤ × List (List ℤ) :=
  (6048,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f92 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f93 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f94 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f95 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f96 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f97 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f98 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f99 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f100 : ℤ × List (List ℤ) :=
  (6048,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f101 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f102 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f103 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f104 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f105 : ℤ × List (List ℤ) :=
  (6048,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f106 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f107 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f108 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f109 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f110 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f111 : ℤ × List (List ℤ) :=
  (4536,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f112 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f113 : ℤ × List (List ℤ) :=
  (2,
    [[-1, 1]])

/-- The factors of a leading coefficient. -/
def f114 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [1, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f115 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f116 : ℤ × List (List ℤ) :=
  (12096,
    [[0, 1], [0, 1], [0, 1], [-1, 1], [-1, 1], [1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f117 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f118 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [-1, 1], [1, 1]])

/-- The factors of a leading coefficient. -/
def f119 : ℤ × List (List ℤ) :=
  (189,
    [[0, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f120 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f121 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f122 : ℤ × List (List ℤ) :=
  (2268,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f123 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f124 : ℤ × List (List ℤ) :=
  (2268,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f125 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f126 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f127 : ℤ × List (List ℤ) :=
  (4536,
    [[0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f128 : ℤ × List (List ℤ) :=
  (2268,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f129 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f130 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f131 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f132 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f133 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f134 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f135 : ℤ × List (List ℤ) :=
  (2,
    [[-1, 1]])

/-- The factors of a leading coefficient. -/
def f136 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f137 : ℤ × List (List ℤ) :=
  (378,
    [[-1, 1], [0, 1], [0, 1]])

/-- The factors of a leading coefficient. -/
def f138 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f139 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f140 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f141 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f142 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [1, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f143 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [1, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f144 : ℤ × List (List ℤ) :=
  (4536,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f145 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f146 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f147 : ℤ × List (List ℤ) :=
  (4536,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f148 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f149 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f150 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f151 : ℤ × List (List ℤ) :=
  (12096,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f152 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f153 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f154 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f155 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f156 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f157 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f158 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f159 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f160 : ℤ × List (List ℤ) :=
  (6048,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f161 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f162 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f163 : ℤ × List (List ℤ) :=
  (4536,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f164 : ℤ × List (List ℤ) :=
  (2268,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f165 : ℤ × List (List ℤ) :=
  (2268,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f166 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f167 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f168 : ℤ × List (List ℤ) :=
  (6048,
    [[0, 1], [0, 1], [1, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f169 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f170 : ℤ × List (List ℤ) :=
  (4536,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f171 : ℤ × List (List ℤ) :=
  (4536,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f172 : ℤ × List (List ℤ) :=
  (12096,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f173 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f174 : ℤ × List (List ℤ) :=
  (504,
    [[0, 1], [0, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f175 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f176 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f177 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f178 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f179 : ℤ × List (List ℤ) :=
  (6048,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f180 : ℤ × List (List ℤ) :=
  (6048,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f181 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f182 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [1, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f183 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f184 : ℤ × List (List ℤ) :=
  (1161216,
    [[0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f185 : ℤ × List (List ℤ) :=
  (580608,
    [[0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f186 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f187 : ℤ × List (List ℤ) :=
  (4536,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f188 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f189 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f190 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f191 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f192 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f193 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f194 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f195 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f196 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f197 : ℤ × List (List ℤ) :=
  (378,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f198 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f199 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f200 : ℤ × List (List ℤ) :=
  (12096,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f201 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f202 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f203 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f204 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f205 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f206 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f207 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f208 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f209 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f210 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f211 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f212 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f213 : ℤ × List (List ℤ) :=
  (2268,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f214 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f215 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f216 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f217 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f218 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f219 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f220 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f221 : ℤ × List (List ℤ) :=
  (2268,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f222 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [0, 1], [1, 1], [4, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f223 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f224 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f225 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f226 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f227 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f228 : ℤ × List (List ℤ) :=
  (1,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f229 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f230 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f231 : ℤ × List (List ℤ) :=
  (4536,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f232 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f233 : ℤ × List (List ℤ) :=
  (3024,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f234 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f235 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f236 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f237 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f238 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f239 : ℤ × List (List ℤ) :=
  (756,
    [[0, 1], [0, 1], [0, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f240 : ℤ × List (List ℤ) :=
  (1,
    [])

/-- The factors of a leading coefficient. -/
def f241 : ℤ × List (List ℤ) :=
  (12096,
    [[0, 1], [0, 1], [0, 1], [0, 1], [-1, 1], [1, 4]])

/-- The factors of a leading coefficient. -/
def f242 : ℤ × List (List ℤ) :=
  (27216,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f243 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f244 : ℤ × List (List ℤ) :=
  (1512,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f245 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f246 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f247 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f248 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f249 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f250 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f251 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f252 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f253 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f254 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f255 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f256 : ℤ × List (List ℤ) :=
  (18144,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f257 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f258 : ℤ × List (List ℤ) :=
  (290304,
    [[0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f259 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f260 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f261 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f262 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f263 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f264 : ℤ × List (List ℤ) :=
  (145152,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f265 : ℤ × List (List ℤ) :=
  (4536,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f266 : ℤ × List (List ℤ) :=
  (2939328,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f267 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f268 : ℤ × List (List ℤ) :=
  (326592,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f269 : ℤ × List (List ℤ) :=
  (326592,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f270 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f271 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f272 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f273 : ℤ × List (List ℤ) :=
  (81648,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f274 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f275 : ℤ × List (List ℤ) :=
  (2939328,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f276 : ℤ × List (List ℤ) :=
  (3919104,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f277 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f278 : ℤ × List (List ℤ) :=
  (36288,
    [[0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f279 : ℤ × List (List ℤ) :=
  (11757312,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f280 : ℤ × List (List ℤ) :=
  (54432,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f281 : ℤ × List (List ℤ) :=
  (4536,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f282 : ℤ × List (List ℤ) :=
  (11757312,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f283 : ℤ × List (List ℤ) :=
  (2939328,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f284 : ℤ × List (List ℤ) :=
  (2,
    [[0, 1]])

/-- The factors of a leading coefficient. -/
def f285 : ℤ × List (List ℤ) :=
  (23514624,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f286 : ℤ × List (List ℤ) :=
  (23514624,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f287 : ℤ × List (List ℤ) :=
  (11757312,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f288 : ℤ × List (List ℤ) :=
  (6967296,
    [[0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [1, 1], [-1, 1], [-1, 1],
     [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f289 : ℤ × List (List ℤ) :=
  (6967296,
    [[0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [4, 1], [1, 1], [1, 1], [-1, 1],
     [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f290 : ℤ × List (List ℤ) :=
  (72576,
    [[0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f291 : ℤ × List (List ℤ) :=
  (145152,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [4, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f292 : ℤ × List (List ℤ) :=
  (145152,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f293 : ℤ × List (List ℤ) :=
  (1741824,
    [[0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [4, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f294 : ℤ × List (List ℤ) :=
  (435456,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f295 : ℤ × List (List ℤ) :=
  (870912,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f296 : ℤ × List (List ℤ) :=
  (145152,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f297 : ℤ × List (List ℤ) :=
  (9072,
    [[0, 1], [0, 1], [0, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of a leading coefficient. -/
def f298 : ℤ × List (List ℤ) :=
  (7838208,
    [[0, 1], [0, 1], [0, 1], [0, 1], [1, 1], [1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1], [-1, 1]])

/-- The factors of the leading coefficients. -/
def factors : List (ℤ × List (List ℤ)) :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
   f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39,
   f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53, f54, f55, f56, f57, f58,
   f59, f60, f61, f62, f63, f64, f65, f66, f67, f68, f69, f70, f71, f72, f73, f74, f75, f76, f77,
   f78, f79, f80, f81, f82, f83, f84, f85, f86, f87, f88, f89, f90, f91, f92, f93, f94, f95, f96,
   f97, f98, f99, f100, f101, f102, f103, f104, f105, f106, f107, f108, f109, f110, f111, f112,
   f113, f114, f115, f116, f117, f118, f119, f120, f121, f122, f123, f124, f125, f126, f127, f128,
   f129, f130, f131, f132, f133, f134, f135, f136, f137, f138, f139, f140, f141, f142, f143, f144,
   f145, f146, f147, f148, f149, f150, f151, f152, f153, f154, f155, f156, f157, f158, f159, f160,
   f161, f162, f163, f164, f165, f166, f167, f168, f169, f170, f171, f172, f173, f174, f175, f176,
   f177, f178, f179, f180, f181, f182, f183, f184, f185, f186, f187, f188, f189, f190, f191, f192,
   f193, f194, f195, f196, f197, f198, f199, f200, f201, f202, f203, f204, f205, f206, f207, f208,
   f209, f210, f211, f212, f213, f214, f215, f216, f217, f218, f219, f220, f221, f222, f223, f224,
   f225, f226, f227, f228, f229, f230, f231, f232, f233, f234, f235, f236, f237, f238, f239, f240,
   f241, f242, f243, f244, f245, f246, f247, f248, f249, f250, f251, f252, f253, f254, f255, f256,
   f257, f258, f259, f260, f261, f262, f263, f264, f265, f266, f267, f268, f269, f270, f271, f272,
   f273, f274, f275, f276, f277, f278, f279, f280, f281, f282, f283, f284, f285, f286, f287, f288,
   f289, f290, f291, f292, f293, f294, f295, f296, f297, f298]

end

end QED.FourLoop.LoopD.NumD.Row
