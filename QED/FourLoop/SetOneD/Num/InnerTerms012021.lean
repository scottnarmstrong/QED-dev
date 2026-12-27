/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerTactics

/-!
# The subtraction terms of the table `012021` in the dimension `d`

The data of the check of `QED.FourLoop.SetOneD.Num.InnerCheck` for each term, and the proof that the
terms are those of `sub012021`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.FourLoop.QuenchedLoop.Electron (LoopData TermData crossedDet nestedDet)

namespace QED.FourLoop.QuenchedLoop.Num.Inner.W012021

variable {d : ℝ}

/-- Loop 1 of term 1. -/
def loop1_1 : LoopData where
  word := [.leg]
  table := []
  lines := [[2], [7]]
  light := []
  cov := [[[(1, [8])], [(1, [8])]], [[(1, [8])], [(1, [8])]]]
  mean := [[(1, [9])], [(1, [10])]]
  weight := [(-1, [2, 2, 2, 2, 3, 3, 4, 5]), (-1, [2, 2, 2, 2, 3, 3, 4, 7]), (-1, [2, 2, 2, 2,
    3, 3, 5, 5]), (-1, [2, 2, 2, 2, 3, 3, 5, 6]), (-1, [2, 2, 2, 2, 3, 3, 5, 7]), (-1, [2, 2, 2,
    2, 3, 3, 6, 7]), (8, [2, 2, 2, 3, 3, 4, 5]), (8, [2, 2, 2, 3, 3, 4, 7]), (2, [2, 2, 2, 3, 3,
    5, 5]), (8, [2, 2, 2, 3, 3, 5, 6]), (8, [2, 2, 2, 3, 3, 5, 7]), (8, [2, 2, 2, 3, 3, 6, 7]),
    (-24, [2, 2, 3, 3, 4, 5]), (-24, [2, 2, 3, 3, 4, 7]), (4, [2, 2, 3, 3, 5, 5]), (-24, [2, 2, 3,
    3, 5, 6]), (-24, [2, 2, 3, 3, 5, 7]), (-24, [2, 2, 3, 3, 6, 7]), (32, [2, 3, 3, 4, 5]), (32,
    [2, 3, 3, 4, 7]), (-8, [2, 3, 3, 5, 5]), (32, [2, 3, 3, 5, 6]), (32, [2, 3, 3, 5, 7]), (32,
    [2, 3, 3, 6, 7]), (-16, [3, 3, 4, 5]), (-16, [3, 3, 4, 7]), (-16, [3, 3, 5, 6]), (-16, [3, 3,
    5, 7]), (-16, [3, 3, 6, 7])]
  deg := 2
  full := [(-1, [0, 1, 9, 9, 9, 9]), (8, [0, 1, 9, 9, 9]), (-24, [0, 1, 9, 9]), (32, [0, 1,
    9]), (-16, [0, 1]), (-1, [0, 4, 9, 9, 9, 9]), (8, [0, 4, 9, 9, 9]), (-24, [0, 4, 9, 9]), (32,
    [0, 4, 9]), (-16, [0, 4]), (-1, [0, 5, 9, 9, 9, 9]), (8, [0, 5, 9, 9, 9]), (-24, [0, 5, 9,
    9]), (32, [0, 5, 9]), (-16, [0, 5]), (-1, [1, 1, 9, 9, 9, 9]), (2, [1, 1, 9, 9, 9]), (4, [1,
    1, 9, 9]), (-8, [1, 1, 9]), (-1, [1, 3, 9, 9, 9, 9]), (8, [1, 3, 9, 9, 9]), (-24, [1, 3, 9,
    9]), (32, [1, 3, 9]), (-16, [1, 3]), (-1, [1, 4, 9, 9, 9, 9]), (8, [1, 4, 9, 9, 9]), (-24, [1,
    4, 9, 9]), (32, [1, 4, 9]), (-16, [1, 4]), (-1, [1, 5, 9, 9, 9, 9]), (8, [1, 5, 9, 9, 9]),
    (-24, [1, 5, 9, 9]), (32, [1, 5, 9]), (-16, [1, 5]), (-1, [1, 6, 9, 9, 9, 9]), (8, [1, 6, 9,
    9, 9]), (-24, [1, 6, 9, 9]), (32, [1, 6, 9]), (-16, [1, 6]), (-1, [3, 4, 9, 9, 9, 9]), (8, [3,
    4, 9, 9, 9]), (-24, [3, 4, 9, 9]), (32, [3, 4, 9]), (-16, [3, 4]), (-1, [3, 5, 9, 9, 9, 9]),
    (8, [3, 5, 9, 9, 9]), (-24, [3, 5, 9, 9]), (32, [3, 5, 9]), (-16, [3, 5]), (-1, [4, 6, 9, 9,
    9, 9]), (8, [4, 6, 9, 9, 9]), (-24, [4, 6, 9, 9]), (32, [4, 6, 9]), (-16, [4, 6]), (-1, [5, 6,
    9, 9, 9, 9]), (8, [5, 6, 9, 9, 9]), (-24, [5, 6, 9, 9]), (32, [5, 6, 9]), (-16, [5, 6])]

/-- The data of term 1. -/
def check1 : TermData where
  inn := [(1, [0, 1]), (1, [0, 4]), (1, [0, 5]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1,
    [1, 6]), (1, [3, 4]), (1, [3, 5]), (1, [4, 6]), (1, [5, 6])]
  out := [(1, [2]), (1, [7])]
  letters := [⟨[(1, [2, 7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [])], 1,
    0⟩, ⟨[(1, [0])], 0, 0⟩, ⟨[(1, [1])], 0, 0⟩, ⟨[(1, [3]), (1, [6])], 0, 0⟩, ⟨[(1, [4]), (1,
    [5])], 0, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [7])], 0, 1⟩, ⟨[(-1, [2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, some [(1, [0])], some [(1, [3, 5])], some [(1, [3, 4]), (1, [3, 5]), (1, [3, 6])], some
    [(1, [3, 5]), (1, [3, 7])], some [(1, [9])], some [(1, [10])], some [(1, [8])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop1_1]

/-- The tables of the loops of term 1. -/
def tabs1 : List Pairs := [traceTable (n := 0) [.leg]]

/-- **Term 1 is a sum of weights times loops.** -/
theorem term1 (hd : 0 < d) :
    TermForm d Electron.W012021.data 1 ((sub012021 d)[0]'(by simp [sub012021])) := by
  refine termForm_of_check (C := check1) (Q := tabs1) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun p hp y hy => ⟨by
      fits_energy (p.1.1 + p.1.2) p y d check1, ?_⟩
  refine .cons ?_ .nil
  · exact ⟨rfl, rfl, by fits_var loop1_1, by fits_line loop1_1,
      by fits_pair (ringDet p.1.1 p.1.2 (p.2 1 + p.2 4)
        (p.2 2 + p.2 3)) p y d hp hy hd
        loop1_1 check1⟩

/-- Loop 1 of term 2. -/
def loop2_1 : LoopData where
  word := [.light 0, .leg, .light 0]
  table := []
  lines := [[2], [3], [6], [7]]
  light := [0]
  cov := [[[(1, [5])], [(1, [6])], [(1, [6])], [(1, [5])]], [[(1, [6])], [(1, [7])], [(1,
    [7])], [(1, [6])]], [[(1, [6])], [(1, [7])], [(1, [7])], [(1, [6])]], [[(1, [5])], [(1, [6])],
    [(1, [6])], [(1, [5])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [10])], [(1, [11])]]
  weight := [(2, [2, 2, 3]), (-8, [2, 3]), (8, [3])]
  deg := 1
  full := [(2, [9, 9]), (-8, [9]), (8, [])]

/-- The data of term 2. -/
def check2 : TermData where
  inn := [(1, [1]), (1, [4]), (1, [5])]
  out := [(1, [0, 2]), (1, [0, 3]), (1, [0, 6]), (1, [0, 7]), (1, [2, 3]), (1, [2, 6]), (1,
    [3, 7]), (1, [6, 7])]
  letters := [⟨[(1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [2, 3,
    6]), (1, [2, 3, 7]), (1, [2, 6, 7]), (1, [3, 6, 7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1,
    [9])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [1])], 1, 0⟩, ⟨[(1, [0]), (1, [3]), (1, [6])], 0, 1⟩,
    ⟨[(1, [0])], 0, 1⟩, ⟨[(1, [0]), (1, [2]), (1, [7])], 0, 1⟩, ⟨[(1, [0, 6]), (1, [0, 7]), (1,
    [3, 7]), (1, [6, 7])], 0, 1⟩, ⟨[(1, [0, 6]), (1, [0, 7]), (1, [2, 6]), (1, [6, 7])], 0, 1⟩,
    ⟨[(-1, [0, 2]), (-1, [0, 3]), (-1, [2, 3]), (-1, [3, 7])], 0, 1⟩, ⟨[(-1, [0, 2]), (-1, [0,
    3]), (-1, [2, 3]), (-1, [2, 6])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, some [(1, [0])], some [(1, [3])], some [(1,
    [6])], some [(1, [10])], some [(1, [11])], some [(1, [9])], some [(1, [7])], some [(1, [8])],
    some [(1, [5])]]
  y := 0
  energy := [(1, [1])]
  loops := [loop2_1]

/-- The tables of the loops of term 2. -/
def tabs2 : List Pairs := [traceTable (n := 1) [.light 0, .leg, .light 0]]

/-- **Term 2 is a sum of weights times loops.** -/
theorem term2 (hd : 0 < d) :
    TermForm d Electron.W012021.data 2 ((sub012021 d)[1]'(by simp [sub012021])) := by
  refine termForm_of_check (C := check2) (Q := tabs2) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun p hp y hy => ⟨by
      fits_energy p.1.2 p y d check2, ?_⟩
  refine .cons ?_ .nil
  · exact ⟨rfl, rfl, by fits_var loop2_1, by fits_line loop2_1,
      by fits_weight (p.1.2 + (p.2 2 + p.2 3)) p y d hp
        loop2_1 check2⟩

/-- Loop 1 of term 3. -/
def loop3_1 : LoopData where
  word := [.leg]
  table := []
  lines := [[4], [5]]
  light := []
  cov := [[[(1, [8])], [(1, [8])]], [[(1, [8])], [(1, [8])]]]
  mean := [[(1, [9])], [(1, [10])]]
  weight := [(-1, [2, 2, 2, 2, 3, 3, 4, 4]), (-1, [2, 2, 2, 2, 3, 3, 4, 5]), (-1, [2, 2, 2, 2,
    3, 3, 4, 6]), (-1, [2, 2, 2, 2, 3, 3, 4, 7]), (-1, [2, 2, 2, 2, 3, 3, 5, 7]), (-1, [2, 2, 2,
    2, 3, 3, 6, 7]), (2, [2, 2, 2, 3, 3, 4, 4]), (8, [2, 2, 2, 3, 3, 4, 5]), (8, [2, 2, 2, 3, 3,
    4, 6]), (8, [2, 2, 2, 3, 3, 4, 7]), (8, [2, 2, 2, 3, 3, 5, 7]), (8, [2, 2, 2, 3, 3, 6, 7]),
    (4, [2, 2, 3, 3, 4, 4]), (-24, [2, 2, 3, 3, 4, 5]), (-24, [2, 2, 3, 3, 4, 6]), (-24, [2, 2, 3,
    3, 4, 7]), (-24, [2, 2, 3, 3, 5, 7]), (-24, [2, 2, 3, 3, 6, 7]), (-8, [2, 3, 3, 4, 4]), (32,
    [2, 3, 3, 4, 5]), (32, [2, 3, 3, 4, 6]), (32, [2, 3, 3, 4, 7]), (32, [2, 3, 3, 5, 7]), (32,
    [2, 3, 3, 6, 7]), (-16, [3, 3, 4, 5]), (-16, [3, 3, 4, 6]), (-16, [3, 3, 4, 7]), (-16, [3, 3,
    5, 7]), (-16, [3, 3, 6, 7])]
  deg := 2
  full := [(-1, [0, 0, 9, 9, 9, 9]), (2, [0, 0, 9, 9, 9]), (4, [0, 0, 9, 9]), (-8, [0, 0, 9]),
    (-1, [0, 1, 9, 9, 9, 9]), (8, [0, 1, 9, 9, 9]), (-24, [0, 1, 9, 9]), (32, [0, 1, 9]), (-16,
    [0, 1]), (-1, [0, 2, 9, 9, 9, 9]), (8, [0, 2, 9, 9, 9]), (-24, [0, 2, 9, 9]), (32, [0, 2, 9]),
    (-16, [0, 2]), (-1, [0, 3, 9, 9, 9, 9]), (8, [0, 3, 9, 9, 9]), (-24, [0, 3, 9, 9]), (32, [0,
    3, 9]), (-16, [0, 3]), (-1, [0, 6, 9, 9, 9, 9]), (8, [0, 6, 9, 9, 9]), (-24, [0, 6, 9, 9]),
    (32, [0, 6, 9]), (-16, [0, 6]), (-1, [0, 7, 9, 9, 9, 9]), (8, [0, 7, 9, 9, 9]), (-24, [0, 7,
    9, 9]), (32, [0, 7, 9]), (-16, [0, 7]), (-1, [1, 2, 9, 9, 9, 9]), (8, [1, 2, 9, 9, 9]), (-24,
    [1, 2, 9, 9]), (32, [1, 2, 9]), (-16, [1, 2]), (-1, [1, 7, 9, 9, 9, 9]), (8, [1, 7, 9, 9, 9]),
    (-24, [1, 7, 9, 9]), (32, [1, 7, 9]), (-16, [1, 7]), (-1, [2, 3, 9, 9, 9, 9]), (8, [2, 3, 9,
    9, 9]), (-24, [2, 3, 9, 9]), (32, [2, 3, 9]), (-16, [2, 3]), (-1, [2, 6, 9, 9, 9, 9]), (8, [2,
    6, 9, 9, 9]), (-24, [2, 6, 9, 9]), (32, [2, 6, 9]), (-16, [2, 6]), (-1, [3, 7, 9, 9, 9, 9]),
    (8, [3, 7, 9, 9, 9]), (-24, [3, 7, 9, 9]), (32, [3, 7, 9]), (-16, [3, 7]), (-1, [6, 7, 9, 9,
    9, 9]), (8, [6, 7, 9, 9, 9]), (-24, [6, 7, 9, 9]), (32, [6, 7, 9]), (-16, [6, 7])]

/-- The data of term 3. -/
def check3 : TermData where
  inn := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 6]), (1, [0, 7]), (1, [1, 2]), (1,
    [1, 7]), (1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (1, [6, 7])]
  out := [(1, [4]), (1, [5])]
  letters := [⟨[(1, [4, 5])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [])], 1,
    0⟩, ⟨[(1, [0])], 0, 0⟩, ⟨[(1, [1])], 0, 0⟩, ⟨[(1, [3]), (1, [6])], 0, 0⟩, ⟨[(1, [2]), (1,
    [7])], 0, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [5])], 0, 1⟩, ⟨[(-1, [4])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, some [(1, [0])], some [(1, [3, 4])], some [(1, [3, 4]), (1, [3, 7])], some [(1,
    [3, 4]), (1, [3, 5]), (1, [3, 6])], some [(1, [8])], some [(1, [10])], some [(1, [9])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop3_1]

/-- The tables of the loops of term 3. -/
def tabs3 : List Pairs := [traceTable (n := 0) [.leg]]

/-- **Term 3 is a sum of weights times loops.** -/
theorem term3 (hd : 0 < d) :
    TermForm d Electron.W012021.data 3 ((sub012021 d)[2]'(by simp [sub012021])) := by
  refine termForm_of_check (C := check3) (Q := tabs3) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun p hp y hy => ⟨by
      fits_energy (p.1.1 + p.1.2) p y d check3, ?_⟩
  refine .cons ?_ .nil
  · exact ⟨rfl, rfl, by fits_var loop3_1, by fits_line loop3_1,
      by fits_pair (ringDet p.1.2 p.1.1 (p.2 4 + p.2 1)
        (p.2 5 + p.2 0)) p y d hp hy hd
        loop3_1 check3⟩

/-- Loop 1 of term 4. -/
def loop4_1 : LoopData where
  word := [.light 0, .leg, .light 0]
  table := []
  lines := [[3], [4], [5], [6]]
  light := [1]
  cov := [[[(1, [5])], [(1, [6])], [(1, [6])], [(1, [5])]], [[(1, [6])], [(1, [7])], [(1,
    [7])], [(1, [6])]], [[(1, [6])], [(1, [7])], [(1, [7])], [(1, [6])]], [[(1, [5])], [(1, [6])],
    [(1, [6])], [(1, [5])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [10])], [(1, [11])]]
  weight := [(2, [2, 2, 3]), (-8, [2, 3]), (8, [3])]
  deg := 1
  full := [(2, [9, 9]), (-8, [9]), (8, [])]

/-- The data of term 4. -/
def check4 : TermData where
  inn := [(1, [0]), (1, [2]), (1, [7])]
  out := [(1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [3, 4]), (1, [3, 5]), (1,
    [4, 6]), (1, [5, 6])]
  letters := [⟨[(1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 4, 5]), (1, [1, 4, 6]), (1, [3, 4,
    5]), (1, [3, 4, 6]), (1, [3, 5, 6]), (1, [4, 5, 6])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1,
    [9])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 1, 0⟩, ⟨[(1, [1]), (1, [4]), (1, [5])], 0, 1⟩,
    ⟨[(1, [1])], 0, 1⟩, ⟨[(1, [1]), (1, [3]), (1, [6])], 0, 1⟩, ⟨[(1, [1, 5]), (1, [1, 6]), (1,
    [4, 6]), (1, [5, 6])], 0, 1⟩, ⟨[(1, [1, 5]), (1, [1, 6]), (1, [3, 5]), (1, [5, 6])], 0, 1⟩,
    ⟨[(-1, [1, 3]), (-1, [1, 4]), (-1, [3, 4]), (-1, [4, 6])], 0, 1⟩, ⟨[(-1, [1, 3]), (-1, [1,
    4]), (-1, [3, 4]), (-1, [3, 5])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, some [(1, [0])], some [(1, [3])], some
    [(1, [6])], some [(1, [10])], some [(1, [11])], some [(1, [9])], some [(1, [7])], some [(1,
    [5])], some [(1, [8])]]
  y := 0
  energy := [(1, [0])]
  loops := [loop4_1]

/-- The tables of the loops of term 4. -/
def tabs4 : List Pairs := [traceTable (n := 1) [.light 0, .leg, .light 0]]

/-- **Term 4 is a sum of weights times loops.** -/
theorem term4 (hd : 0 < d) :
    TermForm d Electron.W012021.data 4 ((sub012021 d)[3]'(by simp [sub012021])) := by
  refine termForm_of_check (C := check4) (Q := tabs4) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun p hp y hy => ⟨by
      fits_energy p.1.1 p y d check4, ?_⟩
  refine .cons ?_ .nil
  · exact ⟨rfl, rfl, by fits_var loop4_1, by fits_line loop4_1,
      by fits_weight (p.1.1 + (p.2 5 + p.2 0)) p y d hp
        loop4_1 check4⟩

/-- Loop 1 of term 5. -/
def loop5_1 : LoopData where
  word := [.leg]
  table := []
  lines := [[2], [7]]
  light := []
  cov := [[[(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [9])]]
  weight := [(1, [2, 2, 2, 2, 3, 5]), (-8, [2, 2, 2, 3, 5]), (24, [2, 2, 3, 5]), (-32, [2, 3,
    5]), (16, [3, 5])]
  deg := 2
  full := [(1, [0, 1, 9, 9, 9, 9]), (-8, [0, 1, 9, 9, 9]), (24, [0, 1, 9, 9]), (-32, [0, 1,
    9]), (16, [0, 1]), (1, [0, 4, 9, 9, 9, 9]), (-8, [0, 4, 9, 9, 9]), (24, [0, 4, 9, 9]), (-32,
    [0, 4, 9]), (16, [0, 4]), (1, [0, 5, 9, 9, 9, 9]), (-8, [0, 5, 9, 9, 9]), (24, [0, 5, 9, 9]),
    (-32, [0, 5, 9]), (16, [0, 5]), (1, [1, 3, 9, 9, 9, 9]), (-8, [1, 3, 9, 9, 9]), (24, [1, 3, 9,
    9]), (-32, [1, 3, 9]), (16, [1, 3]), (1, [1, 6, 9, 9, 9, 9]), (-8, [1, 6, 9, 9, 9]), (24, [1,
    6, 9, 9]), (-32, [1, 6, 9]), (16, [1, 6]), (1, [3, 4, 9, 9, 9, 9]), (-8, [3, 4, 9, 9, 9]),
    (24, [3, 4, 9, 9]), (-32, [3, 4, 9]), (16, [3, 4]), (1, [3, 5, 9, 9, 9, 9]), (-8, [3, 5, 9, 9,
    9]), (24, [3, 5, 9, 9]), (-32, [3, 5, 9]), (16, [3, 5]), (1, [4, 6, 9, 9, 9, 9]), (-8, [4, 6,
    9, 9, 9]), (24, [4, 6, 9, 9]), (-32, [4, 6, 9]), (16, [4, 6]), (1, [5, 6, 9, 9, 9, 9]), (-8,
    [5, 6, 9, 9, 9]), (24, [5, 6, 9, 9]), (-32, [5, 6, 9]), (16, [5, 6])]

/-- The data of term 5. -/
def check5 : TermData where
  inn := [(1, [0, 1]), (1, [0, 4]), (1, [0, 5]), (1, [1, 3]), (1, [1, 6]), (1, [3, 4]), (1,
    [3, 5]), (1, [4, 6]), (1, [5, 6])]
  out := [(1, [2]), (1, [7])]
  letters := [⟨[(1, [2, 7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [0]),
    (1, [3]), (1, [6])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [1, 3]), (1, [1, 6])], 1, 0⟩, ⟨[(1, [1]), (1,
    [4]), (1, [5])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [0, 4]), (1, [0, 5])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩,
    ⟨[(1, [7])], 0, 1⟩, ⟨[(-1, [2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, some [(1, [0])], none, none, none, some [(1, [8])], some [(1, [9])], some [(1, [7])],
    none, some [(1, [3])], none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, some [(1, [5])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop5_1]

/-- The tables of the loops of term 5. -/
def tabs5 : List Pairs := [traceTable (n := 0) [.leg]]

/-- **Term 5 is a sum of weights times loops.** -/
theorem term5 (hd : 0 < d) :
    TermForm d Electron.W012021.data 5 ((sub012021 d)[4]'(by simp [sub012021])) := by
  refine termForm_of_check (C := check5) (Q := tabs5) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun p hp y hy => ⟨by
      fits_energy (p.1.1 + p.1.2) p y d check5, ?_⟩
  refine .cons ?_ .nil
  · exact ⟨rfl, rfl, by fits_var loop5_1, by fits_line loop5_1,
      by fits_product (p.1.2 + (p.2 2 + p.2 3)) (p.1.1 + (p.2 1 + p.2 4)) p y d hp
        loop5_1 check5⟩

/-- Loop 1 of term 6. -/
def loop6_1 : LoopData where
  word := [.leg]
  table := []
  lines := [[3], [6]]
  light := []
  cov := [[[(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [9])]]
  weight := [(1, [2, 2, 2, 2, 3, 5]), (-8, [2, 2, 2, 3, 5]), (24, [2, 2, 3, 5]), (-32, [2, 3,
    5]), (16, [3, 5])]
  deg := 2
  full := [(1, [0, 1, 9, 9, 9, 9]), (-8, [0, 1, 9, 9, 9]), (24, [0, 1, 9, 9]), (-32, [0, 1,
    9]), (16, [0, 1]), (1, [0, 4, 9, 9, 9, 9]), (-8, [0, 4, 9, 9, 9]), (24, [0, 4, 9, 9]), (-32,
    [0, 4, 9]), (16, [0, 4]), (1, [0, 5, 9, 9, 9, 9]), (-8, [0, 5, 9, 9, 9]), (24, [0, 5, 9, 9]),
    (-32, [0, 5, 9]), (16, [0, 5]), (1, [1, 2, 9, 9, 9, 9]), (-8, [1, 2, 9, 9, 9]), (24, [1, 2, 9,
    9]), (-32, [1, 2, 9]), (16, [1, 2]), (1, [1, 7, 9, 9, 9, 9]), (-8, [1, 7, 9, 9, 9]), (24, [1,
    7, 9, 9]), (-32, [1, 7, 9]), (16, [1, 7]), (1, [2, 4, 9, 9, 9, 9]), (-8, [2, 4, 9, 9, 9]),
    (24, [2, 4, 9, 9]), (-32, [2, 4, 9]), (16, [2, 4]), (1, [2, 5, 9, 9, 9, 9]), (-8, [2, 5, 9, 9,
    9]), (24, [2, 5, 9, 9]), (-32, [2, 5, 9]), (16, [2, 5]), (1, [4, 7, 9, 9, 9, 9]), (-8, [4, 7,
    9, 9, 9]), (24, [4, 7, 9, 9]), (-32, [4, 7, 9]), (16, [4, 7]), (1, [5, 7, 9, 9, 9, 9]), (-8,
    [5, 7, 9, 9, 9]), (24, [5, 7, 9, 9]), (-32, [5, 7, 9]), (16, [5, 7])]

/-- The data of term 6. -/
def check6 : TermData where
  inn := [(1, [0, 1]), (1, [0, 4]), (1, [0, 5]), (1, [1, 2]), (1, [1, 7]), (1, [2, 4]), (1,
    [2, 5]), (1, [4, 7]), (1, [5, 7])]
  out := [(1, [3]), (1, [6])]
  letters := [⟨[(1, [3, 6])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [0]),
    (1, [2]), (1, [7])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [1, 2]), (1, [1, 7])], 1, 0⟩, ⟨[(1, [1]), (1,
    [4]), (1, [5])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [0, 4]), (1, [0, 5])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩,
    ⟨[(1, [6])], 0, 1⟩, ⟨[(-1, [3])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, some [(1, [3])], none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, some [(1, [5])], none, none,
    none, none, none, none, none, none, some [(1, [0])], some [(1, [7])], some [(1, [8])], some
    [(1, [9])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop6_1]

/-- The tables of the loops of term 6. -/
def tabs6 : List Pairs := [traceTable (n := 0) [.leg]]

/-- **Term 6 is a sum of weights times loops.** -/
theorem term6 (hd : 0 < d) :
    TermForm d Electron.W012021.data 6 ((sub012021 d)[5]'(by simp [sub012021])) := by
  refine termForm_of_check (C := check6) (Q := tabs6) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun p hp y hy => ⟨by
      fits_energy (p.1.1 + p.1.2) p y d check6, ?_⟩
  refine .cons ?_ .nil
  · exact ⟨rfl, rfl, by fits_var loop6_1, by fits_line loop6_1,
      by fits_product (p.1.2 + (p.2 2 + p.2 3)) (p.1.1 + (p.2 5 + p.2 0)) p y d hp
        loop6_1 check6⟩

/-- Loop 1 of term 7. -/
def loop7_1 : LoopData where
  word := [.leg]
  table := []
  lines := [[4], [5]]
  light := []
  cov := [[[(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [9])]]
  weight := [(1, [2, 2, 2, 2, 3, 5]), (-8, [2, 2, 2, 3, 5]), (24, [2, 2, 3, 5]), (-32, [2, 3,
    5]), (16, [3, 5])]
  deg := 2
  full := [(1, [0, 1, 9, 9, 9, 9]), (-8, [0, 1, 9, 9, 9]), (24, [0, 1, 9, 9]), (-32, [0, 1,
    9]), (16, [0, 1]), (1, [0, 3, 9, 9, 9, 9]), (-8, [0, 3, 9, 9, 9]), (24, [0, 3, 9, 9]), (-32,
    [0, 3, 9]), (16, [0, 3]), (1, [0, 6, 9, 9, 9, 9]), (-8, [0, 6, 9, 9, 9]), (24, [0, 6, 9, 9]),
    (-32, [0, 6, 9]), (16, [0, 6]), (1, [1, 2, 9, 9, 9, 9]), (-8, [1, 2, 9, 9, 9]), (24, [1, 2, 9,
    9]), (-32, [1, 2, 9]), (16, [1, 2]), (1, [1, 7, 9, 9, 9, 9]), (-8, [1, 7, 9, 9, 9]), (24, [1,
    7, 9, 9]), (-32, [1, 7, 9]), (16, [1, 7]), (1, [2, 3, 9, 9, 9, 9]), (-8, [2, 3, 9, 9, 9]),
    (24, [2, 3, 9, 9]), (-32, [2, 3, 9]), (16, [2, 3]), (1, [2, 6, 9, 9, 9, 9]), (-8, [2, 6, 9, 9,
    9]), (24, [2, 6, 9, 9]), (-32, [2, 6, 9]), (16, [2, 6]), (1, [3, 7, 9, 9, 9, 9]), (-8, [3, 7,
    9, 9, 9]), (24, [3, 7, 9, 9]), (-32, [3, 7, 9]), (16, [3, 7]), (1, [6, 7, 9, 9, 9, 9]), (-8,
    [6, 7, 9, 9, 9]), (24, [6, 7, 9, 9]), (-32, [6, 7, 9]), (16, [6, 7])]

/-- The data of term 7. -/
def check7 : TermData where
  inn := [(1, [0, 1]), (1, [0, 3]), (1, [0, 6]), (1, [1, 2]), (1, [1, 7]), (1, [2, 3]), (1,
    [2, 6]), (1, [3, 7]), (1, [6, 7])]
  out := [(1, [4]), (1, [5])]
  letters := [⟨[(1, [4, 5])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [1]),
    (1, [3]), (1, [6])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [0, 3]), (1, [0, 6])], 1, 0⟩, ⟨[(1, [0]), (1,
    [2]), (1, [7])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [1, 2]), (1, [1, 7])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩,
    ⟨[(1, [5])], 0, 1⟩, ⟨[(-1, [4])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, some [(1, [0])], none, none, none, some [(1, [7])], some [(1, [9])], some [(1,
    [8])], none, some [(1, [3])], none, none, none, none, none, none, none, none, none, none,
    none, none, some [(1, [5])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop7_1]

/-- The tables of the loops of term 7. -/
def tabs7 : List Pairs := [traceTable (n := 0) [.leg]]

/-- **Term 7 is a sum of weights times loops.** -/
theorem term7 (hd : 0 < d) :
    TermForm d Electron.W012021.data 7 ((sub012021 d)[6]'(by simp [sub012021])) := by
  refine termForm_of_check (C := check7) (Q := tabs7) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun p hp y hy => ⟨by
      fits_energy (p.1.1 + p.1.2) p y d check7, ?_⟩
  refine .cons ?_ .nil
  · exact ⟨rfl, rfl, by fits_var loop7_1, by fits_line loop7_1,
      by fits_product (p.1.1 + (p.2 5 + p.2 0)) (p.1.2 + (p.2 4 + p.2 1)) p y d hp
        loop7_1 check7⟩

end QED.FourLoop.QuenchedLoop.Num.Inner.W012021
end
