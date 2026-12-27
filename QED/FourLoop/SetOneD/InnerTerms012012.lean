/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerCheckProof
public import QED.FourLoop.SetOneD.InnerWeights

/-!
# The subtraction terms of the table `012012`

The data of the check of `QED.FourLoop.SetOneD.InnerCheck` for each term, and the proof that the
terms are those of `sub012012`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine

namespace QED.FourLoop.QuenchedLoop.Electron.W012012

/-- Loop 1 of term 1. -/
def loop1_1 : LoopData where
  word := [.leg]
  table := plainTable (n := 0) [.leg]
  lines := [[2], [7]]
  light := []
  cov := [[[(1, [8])], [(1, [8])]], [[(1, [8])], [(1, [8])]]]
  mean := [[(1, [9])], [(1, [10])]]
  weight := [(-8, [2, 2, 3, 4]), (16, [2, 2, 3, 6]), (-8, [2, 2, 3, 7]), (-8, [2, 2, 4, 5]),
    (16, [2, 2, 4, 6]), (16, [2, 2, 5, 6]), (-8, [2, 2, 5, 7]), (16, [2, 2, 6, 7])]
  deg := 2
  full := [(-8, [0, 1]), (16, [0, 4]), (16, [0, 5]), (-8, [0, 6]), (-8, [1, 3]), (16, [1, 4]),
    (16, [1, 5]), (16, [3, 4]), (16, [3, 5]), (-8, [3, 6]), (16, [4, 6]), (16, [5, 6])]

/-- The data of term 1. -/
def check1 : TermData where
  inn := [(1, [0, 1]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [1, 3]), (1, [1, 4]), (1,
    [1, 5]), (1, [3, 4]), (1, [3, 5]), (1, [3, 6]), (1, [4, 6]), (1, [5, 6])]
  out := [(1, [2]), (1, [7])]
  letters := [⟨[(1, [2, 7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 0,
    0⟩, ⟨[(1, [1])], 0, 0⟩, ⟨[(1, [3])], 0, 0⟩, ⟨[(1, [4]), (1, [5])], 0, 0⟩, ⟨[(1, [6])], 0, 0⟩,
    ⟨[(1, [])], 0, 1⟩, ⟨[(1, [7])], 0, 1⟩, ⟨[(-1, [2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, some [(1, [0])], some [(1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 7])],
    some [(1, [2, 3]), (1, [2, 5])], some [(-1, [2, 6])], some [(1, [2, 4]), (1, [2, 7])], some
    [(1, [9])], some [(1, [10])], some [(1, [8])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop1_1]

/-- **Term 1 is a sum of weights times loops.** -/
theorem term1 : TermForm data 1 (sub012012[0]'(by decide)) := by
  refine TermData.termForm_of_check (C := check1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fun p hp y hy => ⟨by fits_energy check1, ?_⟩
  refine .cons ?_ .nil
  · exact ⟨rfl, rfl, by fits_var loop1_1, by fits_line loop1_1,
      by fits_pair (crossedDet p.1.1 p.1.2 ![p.2 1, p.2 2 + p.2 3, p.2 4]) p y hp hy
        loop1_1 check1⟩

/-- Loop 1 of term 2. -/
def loop2_1 : LoopData where
  word := [.leg]
  table := plainTable (n := 0) [.leg]
  lines := [[4], [5]]
  light := []
  cov := [[[(1, [8])], [(1, [8])]], [[(1, [8])], [(1, [8])]]]
  mean := [[(1, [9])], [(1, [10])]]
  weight := [(-8, [2, 2, 3, 4]), (16, [2, 2, 3, 6]), (-8, [2, 2, 3, 7]), (-8, [2, 2, 4, 5]),
    (16, [2, 2, 4, 6]), (16, [2, 2, 5, 6]), (-8, [2, 2, 5, 7]), (16, [2, 2, 6, 7])]
  deg := 2
  full := [(-8, [0, 1]), (16, [0, 2]), (-8, [0, 3]), (16, [0, 7]), (16, [1, 2]), (-8, [1, 6]),
    (16, [1, 7]), (16, [2, 3]), (16, [2, 6]), (-8, [3, 6]), (16, [3, 7]), (16, [6, 7])]

/-- The data of term 2. -/
def check2 : TermData where
  inn := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 7]), (1, [1, 2]), (1, [1, 6]), (1,
    [1, 7]), (1, [2, 3]), (1, [2, 6]), (1, [3, 6]), (1, [3, 7]), (1, [6, 7])]
  out := [(1, [4]), (1, [5])]
  letters := [⟨[(1, [4, 5])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 0,
    0⟩, ⟨[(1, [1])], 0, 0⟩, ⟨[(1, [6])], 0, 0⟩, ⟨[(1, [2]), (1, [7])], 0, 0⟩, ⟨[(1, [3])], 0, 0⟩,
    ⟨[(1, [])], 0, 1⟩, ⟨[(1, [5])], 0, 1⟩, ⟨[(-1, [4])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, some [(1, [0])], some [(-1,
    [2, 6])], some [(1, [2, 3]), (1, [2, 5])], some [(1, [2, 4]), (1, [2, 7])], some [(1, [2, 3]),
    (1, [2, 4]), (1, [2, 5]), (1, [2, 7])], some [(1, [8])], some [(1, [10])], some [(1, [9])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop2_1]

/-- **Term 2 is a sum of weights times loops.** -/
theorem term2 : TermForm data 2 (sub012012[1]'(by decide)) := by
  refine TermData.termForm_of_check (C := check2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fun p hp y hy => ⟨by fits_energy check2, ?_⟩
  refine .cons ?_ .nil
  · exact ⟨rfl, rfl, by fits_var loop2_1, by fits_line loop2_1,
      by fits_pair (crossedDet p.1.1 p.1.2 ![p.2 4, p.2 5 + p.2 0, p.2 1]) p y hp hy
        loop2_1 check2⟩

end QED.FourLoop.QuenchedLoop.Electron.W012012
end
