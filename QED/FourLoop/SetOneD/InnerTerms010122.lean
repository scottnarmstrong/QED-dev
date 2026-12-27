/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerCheckProof
public import QED.FourLoop.SetOneD.InnerWeights

/-!
# The subtraction terms of the table `010122`

The data of the check of `QED.FourLoop.SetOneD.InnerCheck` for each term, and the proof that the
terms are those of `sub010122`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine

namespace QED.FourLoop.QuenchedLoop.Electron.W010122

/-- Loop 1 of term 1. -/
def loop1_1 : LoopData where
  word := [.leg, .light 0, .light 0]
  table := plainTable (n := 1) [.leg, .light 0, .light 0]
  lines := [[2], [5], [6], [7]]
  light := [1]
  cov := [[[(1, [4])], [(1, [4])], [(1, [5])], [(1, [4])]], [[(1, [4])], [(1, [4])], [(1,
    [5])], [(1, [4])]], [[(1, [5])], [(1, [5])], [(1, [6])], [(1, [5])]], [[(1, [4])], [(1, [4])],
    [(1, [5])], [(1, [4])]]]
  mean := [[(1, [7])], [(1, [8])], [(1, [9])], [(1, [8])]]
  weight := [(2, [2])]
  deg := 1
  full := [(2, [])]

/-- The data of term 1. -/
def check1 : TermData where
  inn := [(1, [0]), (1, [3]), (1, [4])]
  out := [(1, [1, 2]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [2, 6]), (1, [5, 6]), (1,
    [6, 7])]
  letters := [⟨[(1, [1, 2, 5]), (1, [1, 2, 6]), (1, [1, 2, 7]), (1, [2, 5, 6]), (1, [2, 6,
    7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 1, 0⟩, ⟨[(1, [1]), (1,
    [6])], 0, 1⟩, ⟨[(1, [1])], 0, 1⟩, ⟨[(1, [1]), (1, [2]), (1, [5]), (1, [7])], 0, 1⟩, ⟨[(1, [1,
    5]), (1, [1, 6]), (1, [1, 7]), (1, [5, 6]), (1, [6, 7])], 0, 1⟩, ⟨[(-1, [1, 2]), (-1, [2,
    6])], 0, 1⟩, ⟨[(-1, [1, 2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, some [(1,
    [0])], some [(1, [2])], some [(1, [5])], some [(1, [9])], some [(1, [8])], some [(1, [4])],
    some [(1, [7])]]
  y := 0
  energy := [(1, [0])]
  loops := [loop1_1]

/-- **Term 1 is a sum of weights times loops.** -/
theorem term1 : TermForm data 1 (sub010122[0]'(by decide)) := by
  refine TermData.termForm_of_check (C := check1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fun p hp y hy => ⟨by fits_energy check1, ?_⟩
  refine .cons ?_ .nil
  · exact ⟨rfl, rfl, by fits_var loop1_1, by fits_line loop1_1,
      by fits_weight hp loop1_1 check1⟩

/-- Loop 1 of term 2. -/
def loop2_1 : LoopData where
  word := [.leg]
  table := plainTable (n := 0) [.leg]
  lines := [[3], [4]]
  light := []
  cov := [[[(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [9])]]
  weight := [(12, [2, 2, 4, 4]), (12, [2, 2, 4, 6])]
  deg := 2
  full := [(12, [1, 1]), (12, [1, 6])]

/-- The data of term 2. -/
def check2 : TermData where
  inn := [(1, [0, 1]), (1, [0, 6]), (1, [1, 2]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1,
    [2, 6]), (1, [5, 6]), (1, [6, 7])]
  out := [(1, [3]), (1, [4])]
  letters := [⟨[(1, [3, 4])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 0,
    0⟩, ⟨[(1, [1])], 0, 0⟩, ⟨[(1, [2]), (1, [5]), (1, [7])], 0, 0⟩, ⟨[(1, [6])], 0, 0⟩, ⟨[(1,
    [])], 0, 1⟩, ⟨[(1, [4])], 0, 1⟩, ⟨[(-1, [3])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, some [(1, [0])], some [(1, [2, 4])], some [(1, [2, 4]),
    (1, [2, 6])], some [(1, [7])], some [(1, [9])], some [(1, [8])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop2_1]

/-- **Term 2 is a sum of weights times loops.** -/
theorem term2 : TermForm data 2 (sub010122[1]'(by decide)) := by
  refine TermData.termForm_of_check (C := check2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fun p hp y hy => ⟨by fits_energy check2, ?_⟩
  refine .cons ?_ .nil
  · exact ⟨rfl, rfl, by fits_var loop2_1, by fits_line loop2_1,
      by fits_pair ((p.1.1 + (p.2 3 + p.2 5 + p.2 0) + p.2 4)
        * (p.1.2 + p.2 4) - p.2 4 ^ 2) p y hp hy
        loop2_1 check2⟩

/-- Loop 1 of term 3. -/
def loop3_1 : LoopData where
  word := [.light 0, .leg, .light 0, .mass]
  table := massTable (n := 1) [.light 0, .leg, .light 0, .mass]
  lines := [[2], [3], [4], [5], [7]]
  light := [0]
  cov := [[[(1, [4])], [(1, [5])], [(1, [5])], [(1, [4])], [(1, [4])]], [[(1, [5])], [(1,
    [6])], [(1, [6])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [6])], [(1, [6])], [(1, [5])],
    [(1, [5])]], [[(1, [4])], [(1, [5])], [(1, [5])], [(1, [4])], [(1, [4])]], [[(1, [4])], [(1,
    [5])], [(1, [5])], [(1, [4])], [(1, [4])]]]
  mean := [[(1, [7])], [(1, [8])], [(1, [9])], [(1, [10])], [(1, [10])]]
  weight := [(-4, []), (2, [3])]
  deg := 1
  full := [(-2, [1]), (-4, [6])]

/-- Loop 2 of term 3. -/
def loop3_2 : LoopData where
  word := [.light 0, .leg, .light 0]
  table := cutTable 3 (plainTable (n := 1) [.light 0, .leg, .light 0])
  lines := [[2], [3], [4], [5, 7]]
  light := [0]
  cov := [[[(1, [4])], [(1, [5])], [(1, [5])], [(1, [4])]], [[(1, [5])], [(1, [6])], [(1,
    [6])], [(1, [5])]], [[(1, [5])], [(1, [6])], [(1, [6])], [(1, [5])]], [[(1, [4])], [(1, [5])],
    [(1, [5])], [(1, [4])]]]
  mean := [[(1, [7])], [(1, [8])], [(1, [9])], [(1, [10])]]
  weight := [(2, [3])]
  deg := 1
  full := [(2, [1])]

/-- The data of term 3. -/
def check3 : TermData where
  inn := [(1, [1]), (1, [6])]
  out := [(1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 7]), (1, [2, 3]), (1,
    [2, 4]), (1, [3, 5]), (1, [3, 7]), (1, [4, 5]), (1, [4, 7])]
  letters := [⟨[(1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 7]), (1, [0, 3, 4]), (1, [0, 3,
    5]), (1, [0, 3, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2,
    4, 7]), (1, [3, 4, 5]), (1, [3, 4, 7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩,
    ⟨[(1, [1])], 1, 0⟩, ⟨[(1, [0]), (1, [3]), (1, [4])], 0, 1⟩, ⟨[(1, [0])], 0, 1⟩, ⟨[(1, [0]),
    (1, [2]), (1, [5]), (1, [7])], 0, 1⟩, ⟨[(1, [0, 4]), (1, [0, 5]), (1, [0, 7]), (1, [3, 5]),
    (1, [3, 7]), (1, [4, 5]), (1, [4, 7])], 0, 1⟩, ⟨[(1, [0, 4]), (1, [0, 5]), (1, [0, 7]), (1,
    [2, 4]), (1, [4, 5]), (1, [4, 7])], 0, 1⟩, ⟨[(-1, [0, 2]), (-1, [0, 3]), (-1, [2, 3]), (-1,
    [3, 5]), (-1, [3, 7])], 0, 1⟩, ⟨[(-1, [0, 2]), (-1, [0, 3]), (-1, [2, 3]), (-1, [2, 4])], 0,
    1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, none, some [(1, [0])], none,
    some [(1, [10])], some [(1, [3, 10])], some [(1, [4])], some [(1, [3, 4])], some [(1, [9])],
    some [(1, [5])], some [(1, [3, 5])], some [(1, [8])], some [(1, [6])], some [(1, [7])]]
  y := 0
  energy := [(1, [1])]
  loops := [loop3_1, loop3_2]

/-- **Term 3 is a sum of weights times loops.** -/
theorem term3 : TermForm data 3 (sub010122[2]'(by decide)) := by
  refine TermData.termForm_of_check (C := check3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fun p hp y hy => ⟨by fits_energy check3, ?_⟩
  refine .cons ?_ (.cons ?_ .nil)
  · exact ⟨rfl, rfl, by fits_var loop3_1, by fits_line loop3_1,
      by fits_weight hp loop3_1 check3⟩
  · exact ⟨rfl, rfl, by fits_var loop3_2, by fits_line loop3_2,
      by fits_weight hp loop3_2 check3⟩

/-- Loop 1 of term 4. -/
def loop4_1 : LoopData where
  word := [.leg, .mass]
  table := massTable (n := 0) [.leg, .mass]
  lines := [[2], [5], [7]]
  light := []
  cov := [[[(1, [6])], [(1, [6])], [(1, [6])]], [[(1, [6])], [(1, [6])], [(1, [6])]], [[(1,
    [6])], [(1, [6])], [(1, [6])]]]
  mean := [[(1, [7])], [(1, [8])], [(1, [8])]]
  weight := [(-8, [2]), (4, [2, 5])]
  deg := 2
  full := [(-4, [0, 1, 1]), (-12, [0, 1, 6]), (-8, [0, 6, 6]), (-4, [1, 1, 3]), (-4, [1, 1,
    4]), (-12, [1, 3, 6]), (-12, [1, 4, 6]), (-8, [3, 6, 6]), (-8, [4, 6, 6])]

/-- Loop 2 of term 4. -/
def loop4_2 : LoopData where
  word := [.leg]
  table := cutTable 1 (plainTable (n := 0) [.leg])
  lines := [[2], [5, 7]]
  light := []
  cov := [[[(1, [6])], [(1, [6])]], [[(1, [6])], [(1, [6])]]]
  mean := [[(1, [7])], [(1, [8])]]
  weight := [(4, [2, 5])]
  deg := 2
  full := [(4, [0, 1, 1]), (4, [0, 1, 6]), (4, [1, 1, 3]), (4, [1, 1, 4]), (4, [1, 3, 6]), (4,
    [1, 4, 6])]

/-- The data of term 4. -/
def check4 : TermData where
  inn := [(1, [0, 1]), (1, [0, 6]), (1, [1, 3]), (1, [1, 4]), (1, [3, 6]), (1, [4, 6])]
  out := [(1, [2]), (1, [5]), (1, [7])]
  letters := [⟨[(1, [2, 5]), (1, [2, 7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [1]), (1,
    [6])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [0, 6])], 1, 0⟩, ⟨[(1, [0]), (1, [3]), (1, [4])], 1, 0⟩,
    ⟨[(1, [0, 1]), (1, [1, 3]), (1, [1, 4])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [5]), (1, [7])], 0,
    1⟩, ⟨[(-1, [2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none, some
    [(1, [2])], none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, some [(1, [0])], some [(1, [6])],
    some [(1, [5, 6])], some [(1, [8])], some [(1, [5, 8])], some [(1, [7])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop4_1, loop4_2]

/-- **Term 4 is a sum of weights times loops.** -/
theorem term4 : TermForm data 4 (sub010122[3]'(by decide)) := by
  refine TermData.termForm_of_check (C := check4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fun p hp y hy => ⟨by fits_energy check4, ?_⟩
  refine .cons ?_ (.cons ?_ .nil)
  · exact ⟨rfl, rfl, by fits_var loop4_1, by fits_line loop4_1,
      by fits_weight hp loop4_1 check4⟩
  · exact ⟨rfl, rfl, by fits_var loop4_2, by fits_line loop4_2,
      by fits_weight hp loop4_2 check4⟩

/-- Loop 1 of term 5. -/
def loop5_1 : LoopData where
  word := [.leg]
  table := plainTable (n := 0) [.leg]
  lines := [[3], [4]]
  light := []
  cov := [[[(1, [6])], [(1, [6])]], [[(1, [6])], [(1, [6])]]]
  mean := [[(1, [7])], [(1, [8])]]
  weight := [(-12, [3, 4, 4])]
  deg := 3
  full := [(-12, [0, 1, 1, 1]), (-24, [0, 1, 1, 6]), (-12, [0, 1, 6, 6]), (-12, [1, 1, 1, 2]),
    (-12, [1, 1, 1, 5]), (-12, [1, 1, 1, 7]), (-24, [1, 1, 2, 6]), (-24, [1, 1, 5, 6]), (-24, [1,
    1, 6, 7]), (-12, [1, 2, 6, 6]), (-12, [1, 5, 6, 6]), (-12, [1, 6, 6, 7])]

/-- The data of term 5. -/
def check5 : TermData where
  inn := [(1, [0, 1]), (1, [0, 6]), (1, [1, 2]), (1, [1, 5]), (1, [1, 7]), (1, [2, 6]), (1,
    [5, 6]), (1, [6, 7])]
  out := [(1, [3]), (1, [4])]
  letters := [⟨[(1, [3, 4])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [0]), (1, [2]), (1, [5]),
    (1, [7])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [1, 2]), (1, [1, 5]), (1, [1, 7])], 1, 0⟩, ⟨[(1, [1]),
    (1, [6])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [0, 6])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [4])], 0, 1⟩,
    ⟨[(-1, [3])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, some [(1, [0])], none, none, some [(1, [6])], some [(1,
    [8])], some [(1, [7])], none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, some [(1, [4])], some [(1, [3, 4])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop5_1]

/-- **Term 5 is a sum of weights times loops.** -/
theorem term5 : TermForm data 5 (sub010122[4]'(by decide)) := by
  refine TermData.termForm_of_check (C := check5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fun p hp y hy => ⟨by fits_energy check5, ?_⟩
  refine .cons ?_ .nil
  · exact ⟨rfl, rfl, by fits_var loop5_1, by fits_line loop5_1,
      by fits_weight hp loop5_1 check5⟩

end QED.FourLoop.QuenchedLoop.Electron.W010122
end
