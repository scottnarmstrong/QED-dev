/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerTactics

/-!
# The subtraction terms of the table `001221` in the dimension `d`

The data of the check of `QED.FourLoop.SetOneD.Num.InnerCheck` for each term, and the proof that the
terms are those of `sub001221`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.FourLoop.QuenchedLoop.Electron (LoopData TermData crossedDet nestedDet)

namespace QED.FourLoop.QuenchedLoop.Num.Inner.W001221

variable {d : ℝ}

/-- Loop 1 of term 1. -/
def loop1_1 : LoopData where
  word := [.leg, .mass]
  table := []
  lines := [[2], [3], [7]]
  light := []
  cov := [[[(1, [9])], [(1, [9])], [(1, [9])]], [[(1, [9])], [(1, [9])], [(1, [9])]], [[(1,
    [9])], [(1, [9])], [(1, [9])]]]
  mean := [[(1, [10])], [(1, [11])], [(1, [11])]]
  weight := [(2, [2, 2, 2, 3, 3, 4, 5, 5]), (2, [2, 2, 2, 3, 3, 4, 5, 7]), (-2, [2, 2, 2, 3,
    5]), (2, [2, 2, 2, 3, 7]), (-4, [2, 2, 3, 3, 4, 5, 5]), (-4, [2, 2, 3, 3, 4, 5, 7]), (8, [2,
    2, 3, 5]), (-8, [2, 3, 3, 4, 5, 5]), (-8, [2, 3, 3, 4, 5, 7]), (16, [3, 3, 4, 5, 5]), (16, [3,
    3, 4, 5, 7])]
  deg := 2
  full := [(4, [0, 1, 1, 9, 9]), (-8, [0, 1, 1, 9]), (16, [0, 1, 1]), (2, [0, 1, 5, 9, 9, 9]),
    (4, [0, 1, 5, 9, 9]), (-8, [0, 1, 5, 9]), (16, [0, 1, 5]), (2, [0, 5, 5, 9, 9, 9]), (-2, [1,
    1, 4, 9, 9, 9]), (8, [1, 1, 4, 9, 9]), (-2, [1, 1, 5, 9, 9, 9]), (8, [1, 1, 5, 9, 9]), (-2,
    [1, 1, 6, 9, 9, 9]), (8, [1, 1, 6, 9, 9]), (8, [1, 4, 5, 9, 9]), (2, [1, 5, 5, 9, 9, 9]), (8,
    [1, 5, 6, 9, 9]), (2, [4, 5, 5, 9, 9, 9]), (2, [5, 5, 6, 9, 9, 9])]

/-- Loop 2 of term 1. -/
def loop1_2 : LoopData where
  word := [.leg]
  table := []
  lines := [[2], [3, 7]]
  light := []
  cov := [[[(1, [9])], [(1, [9])]], [[(1, [9])], [(1, [9])]]]
  mean := [[(1, [10])], [(1, [11])]]
  weight := [(2, [2, 2, 2, 3, 3, 4, 5, 5]), (2, [2, 2, 2, 3, 3, 4, 5, 7]), (-4, [2, 2, 3, 3,
    4, 5, 5]), (-4, [2, 2, 3, 3, 4, 5, 7]), (-8, [2, 3, 3, 4, 5, 5]), (-8, [2, 3, 3, 4, 5, 7]),
    (16, [3, 3, 4, 5, 5]), (16, [3, 3, 4, 5, 7])]
  deg := 2
  full := [(2, [0, 1, 1, 9, 9, 9]), (-4, [0, 1, 1, 9, 9]), (-8, [0, 1, 1, 9]), (16, [0, 1,
    1]), (2, [0, 1, 5, 9, 9, 9]), (-4, [0, 1, 5, 9, 9]), (-8, [0, 1, 5, 9]), (16, [0, 1, 5])]

/-- The data of term 1. -/
def check1 : TermData where
  inn := [(1, [0, 1]), (1, [0, 5]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [4, 5]), (1,
    [5, 6])]
  out := [(1, [2]), (1, [3]), (1, [7])]
  letters := [⟨[(1, [2, 3]), (1, [2, 7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩,
    ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 0, 0⟩, ⟨[(1, [1])], 0, 0⟩, ⟨[(1, [4])], 0, 0⟩, ⟨[(1, [5])], 0,
    0⟩, ⟨[(1, [6])], 0, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [3]), (1, [7])], 0, 1⟩, ⟨[(-1, [2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, some [(1, [0])],
    some [(1, [3, 5])], some [(1, [3, 5]), (1, [3, 7])], none, some [(1, [11])], some [(1, [3, 4,
    5, 11]), (1, [3, 4, 7, 11])], some [(1, [9])], some [(1, [3, 4, 5, 9]), (1, [3, 4, 7, 9])],
    none, some [(1, [3, 4, 5, 9])], some [(1, [3, 4, 5, 11])], some [(1, [10])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop1_1, loop1_2]

/-- The tables of the loops of term 1. -/
def tabs1 : List Pairs := [traceTable (n := 0) [.leg, .mass], cutTable 1 (traceTable (n
  := 0) [.leg])]

theorem loops1 : check1.loopsOK = true := by
  decide +kernel

theorem num1 : numOK Electron.W001221.data 1 check1 tabs1 = true := by
  decide +kernel

/-- **Term 1 is a sum of weights times loops.** -/
theorem term1 (hd : 0 < d) :
    TermForm d Electron.W001221.data 1 ((sub001221 d)[0]'(by simp [sub001221])) := by
  refine termForm_of_check (C := check1) (Q := tabs1) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops1 (by decide +kernel) num1
    fun p hp y hy => ⟨by
      fits_energy (p.1.1 + p.1.2) p y d check1, ?_⟩
  refine .cons ?_ (.cons ?_ .nil)
  · exact ⟨rfl, rfl, by fits_var loop1_1, by fits_line loop1_1,
      by fits_pair (nestedDet p.1.1 p.1.2
        ![p.2 2, p.2 3, p.2 4]) p y d hp hy hd
        loop1_1 check1⟩
  · exact ⟨rfl, rfl, by fits_var loop1_2, by fits_line loop1_2,
      by fits_pair (nestedDet p.1.1 p.1.2
        ![p.2 2, p.2 3, p.2 4]) p y d hp hy hd
        loop1_2 check1⟩

/-- Loop 1 of term 2. -/
def loop2_1 : LoopData where
  word := [.leg, .light 0, .mass, .light 0]
  table := []
  lines := [[2], [3], [4], [6], [7]]
  light := [0]
  cov := [[[(1, [5])], [(1, [5])], [(1, [6])], [(1, [6])], [(1, [5])]], [[(1, [5])], [(1,
    [5])], [(1, [6])], [(1, [6])], [(1, [5])]], [[(1, [6])], [(1, [6])], [(1, [7])], [(1, [7])],
    [(1, [6])]], [[(1, [6])], [(1, [6])], [(1, [7])], [(1, [7])], [(1, [6])]], [[(1, [5])], [(1,
    [5])], [(1, [6])], [(1, [6])], [(1, [5])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [10])], [(1, [10])], [(1, [9])]]
  weight := [(-4, [2]), (4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(-8, [1]), (-4, [5, 9])]

/-- Loop 2 of term 2. -/
def loop2_2 : LoopData where
  word := [.leg, .light 0, .light 0]
  table := []
  lines := [[2], [3], [4, 6], [7]]
  light := [0]
  cov := [[[(1, [5])], [(1, [5])], [(1, [6])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1,
    [6])], [(1, [5])]], [[(1, [6])], [(1, [6])], [(1, [7])], [(1, [6])]], [[(1, [5])], [(1, [5])],
    [(1, [6])], [(1, [5])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [10])], [(1, [9])]]
  weight := [(4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(4, [1, 9]), (-8, [1])]

/-- The data of term 2. -/
def check2 : TermData where
  inn := [(1, [1]), (1, [5])]
  out := [(1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 6]), (1, [0, 7]), (1, [2, 4]), (1,
    [2, 6]), (1, [3, 4]), (1, [3, 6]), (1, [4, 7]), (1, [6, 7])]
  letters := [⟨[(1, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [2, 3,
    4]), (1, [2, 3, 6]), (1, [2, 4, 7]), (1, [2, 6, 7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1,
    [9])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [1])], 1, 0⟩, ⟨[(1, [0]), (1, [4]), (1, [6])], 0, 1⟩,
    ⟨[(1, [0])], 0, 1⟩, ⟨[(1, [0]), (1, [2]), (1, [3]), (1, [7])], 0, 1⟩, ⟨[(1, [0, 3]), (1, [0,
    4]), (1, [0, 6]), (1, [0, 7]), (1, [3, 4]), (1, [3, 6]), (1, [4, 7]), (1, [6, 7])], 0, 1⟩,
    ⟨[(-1, [0, 2]), (-1, [2, 4]), (-1, [2, 6])], 0, 1⟩, ⟨[(-1, [0, 2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, some [(1, [0])], some [(1, [10])],
    some [(1, [9])], some [(1, [6])], none, some [(1, [4, 10])], some [(1, [4, 6])], some [(1,
    [7])], some [(1, [4, 7])], some [(1, [5])], some [(1, [8])]]
  y := 0
  energy := [(1, [1])]
  loops := [loop2_1, loop2_2]

/-- The tables of the loops of term 2. -/
def tabs2 : List Pairs := [traceTable (n := 1) [.leg, .light 0, .mass, .light 0],
  cutTable 2 (traceTable (n := 1) [.leg, .light 0, .light 0])]

theorem loops2 : check2.loopsOK = true := by
  decide +kernel

theorem num2 : numOK Electron.W001221.data 2 check2 tabs2 = true := by
  decide +kernel

/-- **Term 2 is a sum of weights times loops.** -/
theorem term2 (hd : 0 < d) :
    TermForm d Electron.W001221.data 2 ((sub001221 d)[1]'(by simp [sub001221])) := by
  refine termForm_of_check (C := check2) (Q := tabs2) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops2 (by decide +kernel) num2
    fun p hp y hy => ⟨by
      fits_energy p.1.2 p y d check2, ?_⟩
  refine .cons ?_ (.cons ?_ .nil)
  · exact ⟨rfl, rfl, by fits_var loop2_1, by fits_line loop2_1,
      by fits_weight (p.1.2 + p.2 3) p y d hp
        loop2_1 check2⟩
  · exact ⟨rfl, rfl, by fits_var loop2_2, by fits_line loop2_2,
      by fits_weight (p.1.2 + p.2 3) p y d hp
        loop2_2 check2⟩

/-- Loop 1 of term 3. -/
def loop3_1 : LoopData where
  word := [.leg, .mass]
  table := []
  lines := [[2], [3], [7]]
  light := []
  cov := [[[(1, [7])], [(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])], [(1, [7])]], [[(1,
    [7])], [(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [9])]]
  weight := [(4, [2, 2, 2, 4, 5]), (-2, [2, 2, 2, 4, 5, 6]), (-2, [2, 2, 2, 5]), (-8, [2, 2,
    4, 5]), (4, [2, 2, 4, 5, 6]), (8, [2, 4, 5, 6]), (-16, [4, 5, 6])]
  deg := 3
  full := [(-4, [0, 0, 1, 1, 1, 9, 9]), (8, [0, 0, 1, 1, 1, 9]), (-16, [0, 0, 1, 1, 1]), (-2,
    [0, 0, 1, 1, 5, 9, 9, 9]), (-8, [0, 0, 1, 1, 5, 9, 9]), (16, [0, 0, 1, 1, 5, 9]), (-32, [0, 0,
    1, 1, 5]), (-4, [0, 0, 1, 5, 5, 9, 9, 9]), (-4, [0, 0, 1, 5, 5, 9, 9]), (8, [0, 0, 1, 5, 5,
    9]), (-16, [0, 0, 1, 5, 5]), (-2, [0, 0, 5, 5, 5, 9, 9, 9]), (2, [0, 1, 1, 1, 4, 9, 9, 9]),
    (-12, [0, 1, 1, 1, 4, 9, 9]), (8, [0, 1, 1, 1, 4, 9]), (-16, [0, 1, 1, 1, 4]), (2, [0, 1, 1,
    1, 6, 9, 9, 9]), (-12, [0, 1, 1, 1, 6, 9, 9]), (8, [0, 1, 1, 1, 6, 9]), (-16, [0, 1, 1, 1,
    6]), (-24, [0, 1, 1, 4, 5, 9, 9]), (16, [0, 1, 1, 4, 5, 9]), (-32, [0, 1, 1, 4, 5]), (-24, [0,
    1, 1, 5, 6, 9, 9]), (16, [0, 1, 1, 5, 6, 9]), (-32, [0, 1, 1, 5, 6]), (-6, [0, 1, 4, 5, 5, 9,
    9, 9]), (-12, [0, 1, 4, 5, 5, 9, 9]), (8, [0, 1, 4, 5, 5, 9]), (-16, [0, 1, 4, 5, 5]), (-6,
    [0, 1, 5, 5, 6, 9, 9, 9]), (-12, [0, 1, 5, 5, 6, 9, 9]), (8, [0, 1, 5, 5, 6, 9]), (-16, [0, 1,
    5, 5, 6]), (-4, [0, 4, 5, 5, 5, 9, 9, 9]), (-4, [0, 5, 5, 5, 6, 9, 9, 9]), (2, [1, 1, 1, 4, 4,
    9, 9, 9]), (-8, [1, 1, 1, 4, 4, 9, 9]), (4, [1, 1, 1, 4, 6, 9, 9, 9]), (-16, [1, 1, 1, 4, 6,
    9, 9]), (2, [1, 1, 1, 6, 6, 9, 9, 9]), (-8, [1, 1, 1, 6, 6, 9, 9]), (2, [1, 1, 4, 4, 5, 9, 9,
    9]), (-16, [1, 1, 4, 4, 5, 9, 9]), (4, [1, 1, 4, 5, 6, 9, 9, 9]), (-32, [1, 1, 4, 5, 6, 9,
    9]), (2, [1, 1, 5, 6, 6, 9, 9, 9]), (-16, [1, 1, 5, 6, 6, 9, 9]), (-2, [1, 4, 4, 5, 5, 9, 9,
    9]), (-8, [1, 4, 4, 5, 5, 9, 9]), (-4, [1, 4, 5, 5, 6, 9, 9, 9]), (-16, [1, 4, 5, 5, 6, 9,
    9]), (-2, [1, 5, 5, 6, 6, 9, 9, 9]), (-8, [1, 5, 5, 6, 6, 9, 9]), (-2, [4, 4, 5, 5, 5, 9, 9,
    9]), (-4, [4, 5, 5, 5, 6, 9, 9, 9]), (-2, [5, 5, 5, 6, 6, 9, 9, 9])]

/-- Loop 2 of term 3. -/
def loop3_2 : LoopData where
  word := [.leg]
  table := []
  lines := [[2], [3, 7]]
  light := []
  cov := [[[(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [9])]]
  weight := [(-2, [2, 2, 2, 4, 5, 6]), (4, [2, 2, 4, 5, 6]), (8, [2, 4, 5, 6]), (-16, [4, 5,
    6])]
  deg := 3
  full := [(-2, [0, 0, 1, 1, 1, 9, 9, 9]), (4, [0, 0, 1, 1, 1, 9, 9]), (8, [0, 0, 1, 1, 1,
    9]), (-16, [0, 0, 1, 1, 1]), (-4, [0, 0, 1, 1, 5, 9, 9, 9]), (8, [0, 0, 1, 1, 5, 9, 9]), (16,
    [0, 0, 1, 1, 5, 9]), (-32, [0, 0, 1, 1, 5]), (-2, [0, 0, 1, 5, 5, 9, 9, 9]), (4, [0, 0, 1, 5,
    5, 9, 9]), (8, [0, 0, 1, 5, 5, 9]), (-16, [0, 0, 1, 5, 5]), (-2, [0, 1, 1, 1, 4, 9, 9, 9]),
    (4, [0, 1, 1, 1, 4, 9, 9]), (8, [0, 1, 1, 1, 4, 9]), (-16, [0, 1, 1, 1, 4]), (-2, [0, 1, 1, 1,
    6, 9, 9, 9]), (4, [0, 1, 1, 1, 6, 9, 9]), (8, [0, 1, 1, 1, 6, 9]), (-16, [0, 1, 1, 1, 6]),
    (-4, [0, 1, 1, 4, 5, 9, 9, 9]), (8, [0, 1, 1, 4, 5, 9, 9]), (16, [0, 1, 1, 4, 5, 9]), (-32,
    [0, 1, 1, 4, 5]), (-4, [0, 1, 1, 5, 6, 9, 9, 9]), (8, [0, 1, 1, 5, 6, 9, 9]), (16, [0, 1, 1,
    5, 6, 9]), (-32, [0, 1, 1, 5, 6]), (-2, [0, 1, 4, 5, 5, 9, 9, 9]), (4, [0, 1, 4, 5, 5, 9, 9]),
    (8, [0, 1, 4, 5, 5, 9]), (-16, [0, 1, 4, 5, 5]), (-2, [0, 1, 5, 5, 6, 9, 9, 9]), (4, [0, 1, 5,
    5, 6, 9, 9]), (8, [0, 1, 5, 5, 6, 9]), (-16, [0, 1, 5, 5, 6])]

/-- The data of term 3. -/
def check3 : TermData where
  inn := [(1, [0, 1]), (1, [0, 5]), (1, [1, 4]), (1, [1, 6]), (1, [4, 5]), (1, [5, 6])]
  out := [(1, [2]), (1, [3]), (1, [7])]
  letters := [⟨[(1, [2, 3]), (1, [2, 7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩,
    ⟨[(1, [0]), (1, [4]), (1, [6])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [1, 4]), (1, [1, 6])], 1, 0⟩, ⟨[(1,
    [1]), (1, [5])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [0, 5])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [3]), (1,
    [7])], 0, 1⟩, ⟨[(-1, [2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, some [(1, [0])],
    none, none, none, some [(1, [9])], none, some [(1, [7])], none, none, none, none, some [(1,
    [8])], none, none, none, none, none, none, none, none, none, none, none, some [(1, [5])], some
    [(1, [4, 5])], none, some [(1, [6, 9])], some [(1, [6, 7])], some [(1, [4, 6, 7])], some [(1,
    [4, 6, 9])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop3_1, loop3_2]

/-- The tables of the loops of term 3. -/
def tabs3 : List Pairs := [traceTable (n := 0) [.leg, .mass], cutTable 1 (traceTable (n
  := 0) [.leg])]

theorem loops3 : check3.loopsOK = true := by
  decide +kernel

theorem num3 : numOK Electron.W001221.data 3 check3 tabs3 = true := by
  decide +kernel

/-- **Term 3 is a sum of weights times loops.** -/
theorem term3 (hd : 0 < d) :
    TermForm d Electron.W001221.data 3 ((sub001221 d)[2]'(by simp [sub001221])) := by
  refine termForm_of_check (C := check3) (Q := tabs3) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops3 (by decide +kernel) num3
    fun p hp y hy => ⟨by
      fits_energy (p.1.1 + p.1.2) p y d check3, ?_⟩
  refine .cons ?_ (.cons ?_ .nil)
  · exact ⟨rfl, rfl, by fits_var loop3_1, by fits_line loop3_1,
      by fits_weight ((p.1.1 + (p.2 2 + p.2 4))
        * (p.1.2 + p.2 3)) p y d hp
        loop3_1 check3⟩
  · exact ⟨rfl, rfl, by fits_var loop3_2, by fits_line loop3_2,
      by fits_weight ((p.1.1 + (p.2 2 + p.2 4))
        * (p.1.2 + p.2 3)) p y d hp
        loop3_2 check3⟩

end QED.FourLoop.QuenchedLoop.Num.Inner.W001221
end
