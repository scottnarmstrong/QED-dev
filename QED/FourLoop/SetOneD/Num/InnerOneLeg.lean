/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerOne

/-!
# The tables with one photon whose word begins with an external vertex

The data of the check of `QED.FourLoop.SetOneD.Num.InnerCheck` for the two terms of each table, and
the proof that the terms are those of `QED.FourLoop.SetOneD.Num.InnerOne`. In each namespace
`term1` is term 0 of the table, the loop of the word, and `term2` is term 1, the subtraction term.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.FourLoop.QuenchedLoop.Electron (LoopData TermData crossedDet nestedDet
  allParams)

namespace QED.FourLoop.QuenchedLoop.Num.Inner.W00113

variable {d : ℝ}

/-- Loop 1 of term 1. -/
def loop1_1 : LoopData where
  word := [.leg, .light 0, .light 0, .mass]
  table := []
  lines := [[2], [3], [4], [5], [6]]
  light := [0]
  cov := [[[(1, [3])], [(1, [3])], [(1, [4])], [(1, [3])], [(1, [3])]], [[(1, [3])], [(1,
    [3])], [(1, [4])], [(1, [3])], [(1, [3])]], [[(1, [4])], [(1, [4])], [(1, [5])], [(1, [4])],
    [(1, [4])]], [[(1, [3])], [(1, [3])], [(1, [4])], [(1, [3])], [(1, [3])]], [[(1, [3])], [(1,
    [3])], [(1, [4])], [(1, [3])], [(1, [3])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [8])], [(1, [7])], [(1, [7])]]
  weight := [(4, [])]
  deg := 0
  full := [(4, [])]

/-- The data of term 1. -/
def check1 : TermData where
  inn := [(1, [])]
  out := [(1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [2, 4]), (1,
    [3, 4]), (1, [4, 5]), (1, [4, 6])]
  letters := [⟨[(1, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [2, 3,
    4]), (1, [2, 4, 5]), (1, [2, 4, 6])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1,
    [0]), (1, [4])], 0, 1⟩, ⟨[(1, [0])], 0, 1⟩, ⟨[(1, [0]), (1, [2]), (1, [3]), (1, [5]), (1,
    [6])], 0, 1⟩, ⟨[(1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [3, 4]), (1, [4, 5]),
    (1, [4, 6])], 0, 1⟩, ⟨[(-1, [0, 2]), (-1, [2, 4])], 0, 1⟩, ⟨[(-1, [0, 2])], 0, 1⟩]
  atoms := [none, some [(1, [0])], some [(1, [6])], some [(1, [7])], some [(1, [3])], some
    [(1, [8])], some [(1, [4])]]
  y := 0
  energy := []
  loops := [loop1_1]

/-- The tables of the loops of term 1. -/
def tabs1 : List Pairs := [traceTable (n := 1) [.leg, .light 0, .light 0, .mass]]

theorem loops1 : check1.loopsOK = true := by
  decide +kernel

theorem num1 : numOK (lift Electron.InD.D00113.data) 0 check1 tabs1 = true := by
  decide +kernel

theorem fits1_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} {y : ℝ} :
    Fits d check1 (pointD p y d) (loop1_1, traceTable (n := 1) [.leg, .light 0, .light 0, .mass])
    (1, wordLoop [.leg, .light 0, .light 0, .mass] ![p.1.1] ![p.2 0, p.2 1, p.2 2, p.2 3, p.2 4]) :=
  ⟨rfl, rfl, by fits_var loop1_1, by fits_line loop1_1,
    by fits_one loop1_1 check1⟩

/-- **Term 0 is a sum of weights times loops.** -/
theorem term1 (hd : 0 < d) :
    TermForm d (lift Electron.InD.D00113.data) 0 ((one00113 d)[0]'(by simp [one00113])) :=
  termForm_of_check (C := check1) (Q := tabs1) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops1 (by decide +kernel) num1
    fun p _ y _ => ⟨by
      fits_energy 0 p y d check1,
      .cons fits1_1 .nil⟩

/-- Loop 1 of term 2. -/
def loop2_1 : LoopData where
  word := [.leg, .mass, .mass]
  table := []
  lines := [[2], [3], [5], [6]]
  light := []
  cov := [[[(1, [5])], [(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1,
    [5])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [5])],
    [(1, [5])], [(1, [5])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [7])], [(1, [7])]]
  weight := [(-4, [2]), (4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(-8, [0]), (-4, [4, 9])]

/-- Loop 2 of term 2. -/
def loop2_2 : LoopData where
  word := [.leg, .mass]
  table := []
  lines := [[2], [3, 5], [6]]
  light := []
  cov := [[[(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1, [5])]], [[(1,
    [5])], [(1, [5])], [(1, [5])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [7])]]
  weight := [(4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(4, [0, 9]), (-8, [0])]

/-- The data of term 2. -/
def check2 : TermData where
  inn := [(1, [0]), (1, [4])]
  out := [(1, [2]), (1, [3]), (1, [5]), (1, [6])]
  letters := [⟨[(1, [2, 3]), (1, [2, 5]), (1, [2, 6])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1,
    [9])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [3]), (1, [5]),
    (1, [6])], 0, 1⟩, ⟨[(-1, [2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, some [(1, [0])], some [(1, [6])], some
    [(1, [7])], some [(1, [5])], none, some [(1, [4, 7])], some [(1, [4, 5])]]
  y := 0
  energy := [(1, [0])]
  loops := [loop2_1, loop2_2]

/-- The tables of the loops of term 2. -/
def tabs2 : List Pairs := [traceTable (n := 0) [.leg, .mass, .mass], cutTable 1
  (traceTable (n := 0) [.leg, .mass])]

theorem loops2 : check2.loopsOK = true := by
  decide +kernel

theorem num2 : numOK (lift Electron.InD.D00113.data) 1 check2 tabs2 = true := by
  decide +kernel

theorem fits2_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check2 (pointD p y d) (loop2_1, traceTable (n := 0) [.leg, .mass, .mass])
    (markWeight d p.1.1 (p.2 2), wordLoop [.leg, .mass, .mass] ![] ![p.2 0, p.2 1, p.2 3, p.2 4]) :=
  ⟨rfl, rfl, by fits_var loop2_1, by fits_line loop2_1,
    by fits_weight (p.1.1 + p.2 2) p y d hp
        loop2_1 check2⟩

theorem fits2_2 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check2 (pointD p y d) (loop2_2, cutTable 1 (traceTable (n := 0) [.leg, .mass]))
    (waveWeight d p.1.1 (p.2 2), cutLoop 1 (wordLoop [.leg, .mass] ![]
        ![p.2 0, p.2 1 + p.2 3, p.2 4])) :=
  ⟨rfl, rfl, by fits_var loop2_2, by fits_line loop2_2,
    by fits_weight (p.1.1 + p.2 2) p y d hp
        loop2_2 check2⟩

/-- **Term 1 is a sum of weights times loops.** -/
theorem term2 (hd : 0 < d) :
    TermForm d (lift Electron.InD.D00113.data) 1 ((one00113 d)[1]'(by simp [one00113])) :=
  termForm_of_check (C := check2) (Q := tabs2) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops2 (by decide +kernel) num2
    fun p hp y _ => ⟨by
      fits_energy p.1.1 p y d check2,
      .cons (fits2_1 hp) (.cons (fits2_2 hp) .nil)⟩

end QED.FourLoop.QuenchedLoop.Num.Inner.W00113

namespace QED.FourLoop.QuenchedLoop.Num.Inner.W00131

variable {d : ℝ}

/-- Loop 1 of term 1. -/
def loop1_1 : LoopData where
  word := [.leg, .light 0, .mass, .light 0]
  table := []
  lines := [[2], [3], [4], [5], [6]]
  light := [0]
  cov := [[[(1, [3])], [(1, [3])], [(1, [4])], [(1, [4])], [(1, [3])]], [[(1, [3])], [(1,
    [3])], [(1, [4])], [(1, [4])], [(1, [3])]], [[(1, [4])], [(1, [4])], [(1, [5])], [(1, [5])],
    [(1, [4])]], [[(1, [4])], [(1, [4])], [(1, [5])], [(1, [5])], [(1, [4])]], [[(1, [3])], [(1,
    [3])], [(1, [4])], [(1, [4])], [(1, [3])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [8])], [(1, [8])], [(1, [7])]]
  weight := [(4, [])]
  deg := 0
  full := [(4, [])]

/-- The data of term 1. -/
def check1 : TermData where
  inn := [(1, [])]
  out := [(1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [2, 4]), (1,
    [2, 5]), (1, [3, 4]), (1, [3, 5]), (1, [4, 6]), (1, [5, 6])]
  letters := [⟨[(1, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [2, 3,
    4]), (1, [2, 3, 5]), (1, [2, 4, 6]), (1, [2, 5, 6])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1,
    [9])], 0, 0⟩, ⟨[(1, [0]), (1, [4]), (1, [5])], 0, 1⟩, ⟨[(1, [0])], 0, 1⟩, ⟨[(1, [0]), (1,
    [2]), (1, [3]), (1, [6])], 0, 1⟩, ⟨[(1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1,
    [3, 4]), (1, [3, 5]), (1, [4, 6]), (1, [5, 6])], 0, 1⟩, ⟨[(-1, [0, 2]), (-1, [2, 4]), (-1, [2,
    5])], 0, 1⟩, ⟨[(-1, [0, 2])], 0, 1⟩]
  atoms := [none, some [(1, [0])], some [(1, [6])], some [(1, [7])], some [(1, [3])], some
    [(1, [8])], some [(1, [4])], some [(1, [5])]]
  y := 0
  energy := []
  loops := [loop1_1]

/-- The tables of the loops of term 1. -/
def tabs1 : List Pairs := [traceTable (n := 1) [.leg, .light 0, .mass, .light 0]]

theorem loops1 : check1.loopsOK = true := by
  decide +kernel

theorem num1 : numOK (lift Electron.InD.D00131.data) 0 check1 tabs1 = true := by
  decide +kernel

theorem fits1_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} {y : ℝ} :
    Fits d check1 (pointD p y d) (loop1_1, traceTable (n := 1) [.leg, .light 0, .mass, .light 0])
    (1, wordLoop [.leg, .light 0, .mass, .light 0] ![p.1.1] ![p.2 0, p.2 1, p.2 2, p.2 3, p.2 4]) :=
  ⟨rfl, rfl, by fits_var loop1_1, by fits_line loop1_1,
    by fits_one loop1_1 check1⟩

/-- **Term 0 is a sum of weights times loops.** -/
theorem term1 (hd : 0 < d) :
    TermForm d (lift Electron.InD.D00131.data) 0 ((one00131 d)[0]'(by simp [one00131])) :=
  termForm_of_check (C := check1) (Q := tabs1) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops1 (by decide +kernel) num1
    fun p _ y _ => ⟨by
      fits_energy 0 p y d check1,
      .cons fits1_1 .nil⟩

/-- Loop 1 of term 2. -/
def loop2_1 : LoopData where
  word := [.leg, .mass]
  table := []
  lines := [[2], [3], [6]]
  light := []
  cov := [[[(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1, [5])]], [[(1,
    [5])], [(1, [5])], [(1, [5])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [7])]]
  weight := [(2, [2, 2, 3])]
  deg := 1
  full := [(2, [9, 9])]

/-- The data of term 2. -/
def check2 : TermData where
  inn := [(1, [0]), (1, [4]), (1, [5])]
  out := [(1, [2]), (1, [3]), (1, [6])]
  letters := [⟨[(1, [2, 3]), (1, [2, 6])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩,
    ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [3]), (1, [6])], 0, 1⟩, ⟨[(-1,
    [2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, some [(1, [0])], some [(1, [3])],
    some [(1, [6])], some [(1, [7])], some [(1, [5])]]
  y := 0
  energy := [(1, [0])]
  loops := [loop2_1]

/-- The tables of the loops of term 2. -/
def tabs2 : List Pairs := [traceTable (n := 0) [.leg, .mass]]

theorem loops2 : check2.loopsOK = true := by
  decide +kernel

theorem num2 : numOK (lift Electron.InD.D00131.data) 1 check2 tabs2 = true := by
  decide +kernel

theorem fits2_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check2 (pointD p y d) (loop2_1, traceTable (n := 0) [.leg, .mass])
    (insideWeight d p.1.1 (p.2 2 + p.2 3), wordLoop [.leg, .mass] ![] ![p.2 0, p.2 1, p.2 4]) :=
  ⟨rfl, rfl, by fits_var loop2_1, by fits_line loop2_1,
    by fits_inside (p.1.1 + (p.2 2 + p.2 3)) p y d hp
        loop2_1 check2⟩

/-- **Term 1 is a sum of weights times loops.** -/
theorem term2 (hd : 0 < d) :
    TermForm d (lift Electron.InD.D00131.data) 1 ((one00131 d)[1]'(by simp [one00131])) :=
  termForm_of_check (C := check2) (Q := tabs2) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops2 (by decide +kernel) num2
    fun p hp y _ => ⟨by
      fits_energy p.1.1 p y d check2,
      .cons (fits2_1 hp) .nil⟩

end QED.FourLoop.QuenchedLoop.Num.Inner.W00131

namespace QED.FourLoop.QuenchedLoop.Num.Inner.W00311

variable {d : ℝ}

/-- Loop 1 of term 1. -/
def loop1_1 : LoopData where
  word := [.leg, .mass, .light 0, .light 0]
  table := []
  lines := [[2], [3], [4], [5], [6]]
  light := [0]
  cov := [[[(1, [3])], [(1, [3])], [(1, [3])], [(1, [4])], [(1, [3])]], [[(1, [3])], [(1,
    [3])], [(1, [3])], [(1, [4])], [(1, [3])]], [[(1, [3])], [(1, [3])], [(1, [3])], [(1, [4])],
    [(1, [3])]], [[(1, [4])], [(1, [4])], [(1, [4])], [(1, [5])], [(1, [4])]], [[(1, [3])], [(1,
    [3])], [(1, [3])], [(1, [4])], [(1, [3])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [7])], [(1, [8])], [(1, [7])]]
  weight := [(4, [])]
  deg := 0
  full := [(4, [])]

/-- The data of term 1. -/
def check1 : TermData where
  inn := [(1, [])]
  out := [(1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [2, 5]), (1,
    [3, 5]), (1, [4, 5]), (1, [5, 6])]
  letters := [⟨[(1, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [2, 3,
    5]), (1, [2, 4, 5]), (1, [2, 5, 6])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1,
    [0]), (1, [5])], 0, 1⟩, ⟨[(1, [0])], 0, 1⟩, ⟨[(1, [0]), (1, [2]), (1, [3]), (1, [4]), (1,
    [6])], 0, 1⟩, ⟨[(1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [3, 5]), (1, [4, 5]),
    (1, [5, 6])], 0, 1⟩, ⟨[(-1, [0, 2]), (-1, [2, 5])], 0, 1⟩, ⟨[(-1, [0, 2])], 0, 1⟩]
  atoms := [none, some [(1, [0])], some [(1, [6])], some [(1, [7])], some [(1, [3])], some
    [(1, [8])], some [(1, [4])]]
  y := 0
  energy := []
  loops := [loop1_1]

/-- The tables of the loops of term 1. -/
def tabs1 : List Pairs := [traceTable (n := 1) [.leg, .mass, .light 0, .light 0]]

theorem loops1 : check1.loopsOK = true := by
  decide +kernel

theorem num1 : numOK (lift Electron.InD.D00311.data) 0 check1 tabs1 = true := by
  decide +kernel

theorem fits1_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} {y : ℝ} :
    Fits d check1 (pointD p y d) (loop1_1, traceTable (n := 1) [.leg, .mass, .light 0, .light 0])
    (1, wordLoop [.leg, .mass, .light 0, .light 0] ![p.1.1] ![p.2 0, p.2 1, p.2 2, p.2 3, p.2 4]) :=
  ⟨rfl, rfl, by fits_var loop1_1, by fits_line loop1_1,
    by fits_one loop1_1 check1⟩

/-- **Term 0 is a sum of weights times loops.** -/
theorem term1 (hd : 0 < d) :
    TermForm d (lift Electron.InD.D00311.data) 0 ((one00311 d)[0]'(by simp [one00311])) :=
  termForm_of_check (C := check1) (Q := tabs1) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops1 (by decide +kernel) num1
    fun p _ y _ => ⟨by
      fits_energy 0 p y d check1,
      .cons fits1_1 .nil⟩

/-- Loop 1 of term 2. -/
def loop2_1 : LoopData where
  word := [.leg, .mass, .mass]
  table := []
  lines := [[2], [3], [4], [6]]
  light := []
  cov := [[[(1, [5])], [(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1,
    [5])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [5])],
    [(1, [5])], [(1, [5])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [7])], [(1, [7])]]
  weight := [(-4, [2]), (4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(-8, [0]), (-4, [5, 9])]

/-- Loop 2 of term 2. -/
def loop2_2 : LoopData where
  word := [.leg, .mass]
  table := []
  lines := [[2], [3], [4, 6]]
  light := []
  cov := [[[(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1, [5])]], [[(1,
    [5])], [(1, [5])], [(1, [5])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [7])]]
  weight := [(4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(4, [0, 9]), (-8, [0])]

/-- The data of term 2. -/
def check2 : TermData where
  inn := [(1, [0]), (1, [5])]
  out := [(1, [2]), (1, [3]), (1, [4]), (1, [6])]
  letters := [⟨[(1, [2, 3]), (1, [2, 4]), (1, [2, 6])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1,
    [9])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [3]), (1, [4]),
    (1, [6])], 0, 1⟩, ⟨[(-1, [2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, some [(1, [0])], some [(1, [6])], some
    [(1, [7])], some [(1, [5])], none, some [(1, [4, 7])], some [(1, [4, 5])]]
  y := 0
  energy := [(1, [0])]
  loops := [loop2_1, loop2_2]

/-- The tables of the loops of term 2. -/
def tabs2 : List Pairs := [traceTable (n := 0) [.leg, .mass, .mass], cutTable 2
  (traceTable (n := 0) [.leg, .mass])]

theorem loops2 : check2.loopsOK = true := by
  decide +kernel

theorem num2 : numOK (lift Electron.InD.D00311.data) 1 check2 tabs2 = true := by
  decide +kernel

theorem fits2_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check2 (pointD p y d) (loop2_1, traceTable (n := 0) [.leg, .mass, .mass])
    (markWeight d p.1.1 (p.2 3), wordLoop [.leg, .mass, .mass] ![] ![p.2 0, p.2 1, p.2 2, p.2 4]) :=
  ⟨rfl, rfl, by fits_var loop2_1, by fits_line loop2_1,
    by fits_weight (p.1.1 + p.2 3) p y d hp
        loop2_1 check2⟩

theorem fits2_2 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check2 (pointD p y d) (loop2_2, cutTable 2 (traceTable (n := 0) [.leg, .mass]))
    (waveWeight d p.1.1 (p.2 3), cutLoop 2 (wordLoop [.leg, .mass] ![]
        ![p.2 0, p.2 1, p.2 2 + p.2 4])) :=
  ⟨rfl, rfl, by fits_var loop2_2, by fits_line loop2_2,
    by fits_weight (p.1.1 + p.2 3) p y d hp
        loop2_2 check2⟩

/-- **Term 1 is a sum of weights times loops.** -/
theorem term2 (hd : 0 < d) :
    TermForm d (lift Electron.InD.D00311.data) 1 ((one00311 d)[1]'(by simp [one00311])) :=
  termForm_of_check (C := check2) (Q := tabs2) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops2 (by decide +kernel) num2
    fun p hp y _ => ⟨by
      fits_energy p.1.1 p y d check2,
      .cons (fits2_1 hp) (.cons (fits2_2 hp) .nil)⟩

end QED.FourLoop.QuenchedLoop.Num.Inner.W00311

namespace QED.FourLoop.QuenchedLoop.Num.Inner.W01013

variable {d : ℝ}

/-- Loop 1 of term 1. -/
def loop1_1 : LoopData where
  word := [.light 0, .leg, .light 0, .mass]
  table := []
  lines := [[2], [3], [4], [5], [6]]
  light := [0]
  cov := [[[(1, [3])], [(1, [4])], [(1, [4])], [(1, [3])], [(1, [3])]], [[(1, [4])], [(1,
    [5])], [(1, [5])], [(1, [4])], [(1, [4])]], [[(1, [4])], [(1, [5])], [(1, [5])], [(1, [4])],
    [(1, [4])]], [[(1, [3])], [(1, [4])], [(1, [4])], [(1, [3])], [(1, [3])]], [[(1, [3])], [(1,
    [4])], [(1, [4])], [(1, [3])], [(1, [3])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [8])], [(1, [9])], [(1, [9])]]
  weight := [(4, [])]
  deg := 0
  full := [(4, [])]

/-- The data of term 1. -/
def check1 : TermData where
  inn := [(1, [])]
  out := [(1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [2, 3]), (1,
    [2, 4]), (1, [3, 5]), (1, [3, 6]), (1, [4, 5]), (1, [4, 6])]
  letters := [⟨[(1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 3, 4]), (1, [0, 3,
    5]), (1, [0, 3, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 4, 5]), (1, [2,
    4, 6]), (1, [3, 4, 5]), (1, [3, 4, 6])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩,
    ⟨[(1, [0]), (1, [3]), (1, [4])], 0, 1⟩, ⟨[(1, [0])], 0, 1⟩, ⟨[(1, [0]), (1, [2]), (1, [5]),
    (1, [6])], 0, 1⟩, ⟨[(1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [3, 5]), (1, [3, 6]), (1, [4,
    5]), (1, [4, 6])], 0, 1⟩, ⟨[(1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [2, 4]), (1, [4, 5]),
    (1, [4, 6])], 0, 1⟩, ⟨[(-1, [0, 2]), (-1, [0, 3]), (-1, [2, 3]), (-1, [3, 5]), (-1, [3, 6])],
    0, 1⟩, ⟨[(-1, [0, 2]), (-1, [0, 3]), (-1, [2, 3]), (-1, [2, 4])], 0, 1⟩]
  atoms := [none, some [(1, [0])], some [(1, [6])], some [(1, [7])], some [(1, [4])], some
    [(1, [8])], some [(1, [9])], some [(1, [3])], some [(1, [5])]]
  y := 0
  energy := []
  loops := [loop1_1]

/-- The tables of the loops of term 1. -/
def tabs1 : List Pairs := [traceTable (n := 1) [.light 0, .leg, .light 0, .mass]]

theorem loops1 : check1.loopsOK = true := by
  decide +kernel

theorem num1 : numOK (lift Electron.InD.D01013.data) 0 check1 tabs1 = true := by
  decide +kernel

theorem fits1_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} {y : ℝ} :
    Fits d check1 (pointD p y d) (loop1_1, traceTable (n := 1) [.light 0, .leg, .light 0, .mass])
    (1, wordLoop [.light 0, .leg, .light 0, .mass] ![p.1.1] ![p.2 0, p.2 1, p.2 2, p.2 3, p.2 4]) :=
  ⟨rfl, rfl, by fits_var loop1_1, by fits_line loop1_1,
    by fits_one loop1_1 check1⟩

/-- **Term 0 is a sum of weights times loops.** -/
theorem term1 (hd : 0 < d) :
    TermForm d (lift Electron.InD.D01013.data) 0 ((one01013 d)[0]'(by simp [one01013])) :=
  termForm_of_check (C := check1) (Q := tabs1) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops1 (by decide +kernel) num1
    fun p _ y _ => ⟨by
      fits_energy 0 p y d check1,
      .cons fits1_1 .nil⟩

/-- Loop 1 of term 2. -/
def loop2_1 : LoopData where
  word := [.leg, .mass]
  table := []
  lines := [[2], [5], [6]]
  light := []
  cov := [[[(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1, [5])]], [[(1,
    [5])], [(1, [5])], [(1, [5])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [7])]]
  weight := [(2, [2, 2, 3]), (-8, [2, 3]), (8, [3])]
  deg := 1
  full := [(2, [9, 9]), (-8, [9]), (8, [])]

/-- The data of term 2. -/
def check2 : TermData where
  inn := [(1, [0]), (1, [3]), (1, [4])]
  out := [(1, [2]), (1, [5]), (1, [6])]
  letters := [⟨[(1, [2, 5]), (1, [2, 6])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩,
    ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [5]), (1, [6])], 0, 1⟩, ⟨[(-1,
    [2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, some [(1, [0])], some [(1,
    [3])], some [(1, [6])], some [(1, [7])], some [(1, [5])]]
  y := 0
  energy := [(1, [0])]
  loops := [loop2_1]

/-- The tables of the loops of term 2. -/
def tabs2 : List Pairs := [traceTable (n := 0) [.leg, .mass]]

theorem loops2 : check2.loopsOK = true := by
  decide +kernel

theorem num2 : numOK (lift Electron.InD.D01013.data) 1 check2 tabs2 = true := by
  decide +kernel

theorem fits2_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check2 (pointD p y d) (loop2_1, traceTable (n := 0) [.leg, .mass])
    (vertexWeight d p.1.1 (p.2 1 + p.2 2), wordLoop [.leg, .mass] ![] ![p.2 0, p.2 3, p.2 4]) :=
  ⟨rfl, rfl, by fits_var loop2_1, by fits_line loop2_1,
    by fits_weight (p.1.1 + (p.2 1 + p.2 2)) p y d hp
        loop2_1 check2⟩

/-- **Term 1 is a sum of weights times loops.** -/
theorem term2 (hd : 0 < d) :
    TermForm d (lift Electron.InD.D01013.data) 1 ((one01013 d)[1]'(by simp [one01013])) :=
  termForm_of_check (C := check2) (Q := tabs2) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops2 (by decide +kernel) num2
    fun p hp y _ => ⟨by
      fits_energy p.1.1 p y d check2,
      .cons (fits2_1 hp) .nil⟩

end QED.FourLoop.QuenchedLoop.Num.Inner.W01013

namespace QED.FourLoop.QuenchedLoop.Num.Inner.W01031

variable {d : ℝ}

/-- Loop 1 of term 1. -/
def loop1_1 : LoopData where
  word := [.light 0, .leg, .mass, .light 0]
  table := []
  lines := [[2], [3], [4], [5], [6]]
  light := [0]
  cov := [[[(1, [3])], [(1, [4])], [(1, [4])], [(1, [4])], [(1, [3])]], [[(1, [4])], [(1,
    [5])], [(1, [5])], [(1, [5])], [(1, [4])]], [[(1, [4])], [(1, [5])], [(1, [5])], [(1, [5])],
    [(1, [4])]], [[(1, [4])], [(1, [5])], [(1, [5])], [(1, [5])], [(1, [4])]], [[(1, [3])], [(1,
    [4])], [(1, [4])], [(1, [4])], [(1, [3])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [8])], [(1, [8])], [(1, [9])]]
  weight := [(4, [])]
  deg := 0
  full := [(4, [])]

/-- The data of term 1. -/
def check1 : TermData where
  inn := [(1, [])]
  out := [(1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [2, 3]), (1,
    [2, 4]), (1, [2, 5]), (1, [3, 6]), (1, [4, 6]), (1, [5, 6])]
  letters := [⟨[(1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 3, 4]), (1, [0, 3,
    5]), (1, [0, 3, 6]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 4, 6]), (1, [2,
    5, 6]), (1, [3, 4, 6]), (1, [3, 5, 6])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩,
    ⟨[(1, [0]), (1, [3]), (1, [4]), (1, [5])], 0, 1⟩, ⟨[(1, [0])], 0, 1⟩, ⟨[(1, [0]), (1, [2]),
    (1, [6])], 0, 1⟩, ⟨[(1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [3, 6]), (1, [4, 6]), (1, [5,
    6])], 0, 1⟩, ⟨[(1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [2, 4]), (1, [2, 5]), (1, [4, 6]),
    (1, [5, 6])], 0, 1⟩, ⟨[(-1, [0, 2]), (-1, [0, 3]), (-1, [2, 3]), (-1, [3, 6])], 0, 1⟩, ⟨[(-1,
    [0, 2]), (-1, [0, 3]), (-1, [2, 3]), (-1, [2, 4]), (-1, [2, 5])], 0, 1⟩]
  atoms := [none, some [(1, [0])], some [(1, [6])], some [(1, [7])], some [(1, [4])], some
    [(1, [8])], some [(1, [9])], some [(1, [3])], some [(1, [5])]]
  y := 0
  energy := []
  loops := [loop1_1]

/-- The tables of the loops of term 1. -/
def tabs1 : List Pairs := [traceTable (n := 1) [.light 0, .leg, .mass, .light 0]]

theorem loops1 : check1.loopsOK = true := by
  decide +kernel

theorem num1 : numOK (lift Electron.InD.D01031.data) 0 check1 tabs1 = true := by
  decide +kernel

theorem fits1_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} {y : ℝ} :
    Fits d check1 (pointD p y d) (loop1_1, traceTable (n := 1) [.light 0, .leg, .mass, .light 0])
    (1, wordLoop [.light 0, .leg, .mass, .light 0] ![p.1.1] ![p.2 0, p.2 1, p.2 2, p.2 3, p.2 4]) :=
  ⟨rfl, rfl, by fits_var loop1_1, by fits_line loop1_1,
    by fits_one loop1_1 check1⟩

/-- **Term 0 is a sum of weights times loops.** -/
theorem term1 (hd : 0 < d) :
    TermForm d (lift Electron.InD.D01031.data) 0 ((one01031 d)[0]'(by simp [one01031])) :=
  termForm_of_check (C := check1) (Q := tabs1) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops1 (by decide +kernel) num1
    fun p _ y _ => ⟨by
      fits_energy 0 p y d check1,
      .cons fits1_1 .nil⟩

/-- Loop 1 of term 2. -/
def loop2_1 : LoopData where
  word := [.leg, .mass]
  table := []
  lines := [[3], [4], [5]]
  light := []
  cov := [[[(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1, [5])]], [[(1,
    [5])], [(1, [5])], [(1, [5])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [7])]]
  weight := [(2, [2, 2, 3]), (-8, [2, 3]), (8, [3])]
  deg := 1
  full := [(2, [9, 9]), (-8, [9]), (8, [])]

/-- The data of term 2. -/
def check2 : TermData where
  inn := [(1, [0]), (1, [2]), (1, [6])]
  out := [(1, [3]), (1, [4]), (1, [5])]
  letters := [⟨[(1, [3, 4]), (1, [3, 5])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩,
    ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [4]), (1, [5])], 0, 1⟩, ⟨[(-1,
    [3])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, some [(1, [0])], some [(1,
    [3])], some [(1, [5])], some [(1, [7])], some [(1, [6])]]
  y := 0
  energy := [(1, [0])]
  loops := [loop2_1]

/-- The tables of the loops of term 2. -/
def tabs2 : List Pairs := [traceTable (n := 0) [.leg, .mass]]

theorem loops2 : check2.loopsOK = true := by
  decide +kernel

theorem num2 : numOK (lift Electron.InD.D01031.data) 1 check2 tabs2 = true := by
  decide +kernel

theorem fits2_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check2 (pointD p y d) (loop2_1, traceTable (n := 0) [.leg, .mass])
    (vertexWeight d p.1.1 (p.2 4 + p.2 0), wordLoop [.leg, .mass] ![] ![p.2 1, p.2 2, p.2 3]) :=
  ⟨rfl, rfl, by fits_var loop2_1, by fits_line loop2_1,
    by fits_weight (p.1.1 + (p.2 4 + p.2 0)) p y d hp
        loop2_1 check2⟩

/-- **Term 1 is a sum of weights times loops.** -/
theorem term2 (hd : 0 < d) :
    TermForm d (lift Electron.InD.D01031.data) 1 ((one01031 d)[1]'(by simp [one01031])) :=
  termForm_of_check (C := check2) (Q := tabs2) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops2 (by decide +kernel) num2
    fun p hp y _ => ⟨by
      fits_energy p.1.1 p y d check2,
      .cons (fits2_1 hp) .nil⟩

end QED.FourLoop.QuenchedLoop.Num.Inner.W01031

namespace QED.FourLoop.QuenchedLoop.Num.Inner.W01103

variable {d : ℝ}

/-- Loop 1 of term 1. -/
def loop1_1 : LoopData where
  word := [.light 0, .light 0, .leg, .mass]
  table := []
  lines := [[2], [3], [4], [5], [6]]
  light := [0]
  cov := [[[(1, [3])], [(1, [4])], [(1, [3])], [(1, [3])], [(1, [3])]], [[(1, [4])], [(1,
    [5])], [(1, [4])], [(1, [4])], [(1, [4])]], [[(1, [3])], [(1, [4])], [(1, [3])], [(1, [3])],
    [(1, [3])]], [[(1, [3])], [(1, [4])], [(1, [3])], [(1, [3])], [(1, [3])]], [[(1, [3])], [(1,
    [4])], [(1, [3])], [(1, [3])], [(1, [3])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [6])], [(1, [8])], [(1, [8])]]
  weight := [(4, [])]
  deg := 0
  full := [(4, [])]

/-- The data of term 1. -/
def check1 : TermData where
  inn := [(1, [])]
  out := [(1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [2, 3]), (1,
    [3, 4]), (1, [3, 5]), (1, [3, 6])]
  letters := [⟨[(1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 4,
    5]), (1, [0, 4, 6]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [3, 4, 5]), (1, [3, 4, 6])], 0, 1⟩,
    ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [0]), (1, [3])], 0, 1⟩, ⟨[(1, [0])], 0, 1⟩,
    ⟨[(1, [0]), (1, [2]), (1, [4]), (1, [5]), (1, [6])], 0, 1⟩, ⟨[(1, [0, 5]), (1, [0, 6]), (1,
    [3, 5]), (1, [3, 6])], 0, 1⟩, ⟨[(1, [0, 5]), (1, [0, 6])], 0, 1⟩, ⟨[(-1, [0, 2]), (-1, [0,
    3]), (-1, [0, 4]), (-1, [2, 3]), (-1, [3, 4])], 0, 1⟩]
  atoms := [none, some [(1, [0])], some [(1, [6])], some [(1, [7])], some [(1, [4])], some
    [(1, [3])], some [(1, [8])]]
  y := 0
  energy := []
  loops := [loop1_1]

/-- The tables of the loops of term 1. -/
def tabs1 : List Pairs := [traceTable (n := 1) [.light 0, .light 0, .leg, .mass]]

theorem loops1 : check1.loopsOK = true := by
  decide +kernel

theorem num1 : numOK (lift Electron.InD.D01103.data) 0 check1 tabs1 = true := by
  decide +kernel

theorem fits1_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} {y : ℝ} :
    Fits d check1 (pointD p y d) (loop1_1, traceTable (n := 1) [.light 0, .light 0, .leg, .mass])
    (1, wordLoop [.light 0, .light 0, .leg, .mass] ![p.1.1] ![p.2 0, p.2 1, p.2 2, p.2 3, p.2 4]) :=
  ⟨rfl, rfl, by fits_var loop1_1, by fits_line loop1_1,
    by fits_one loop1_1 check1⟩

/-- **Term 0 is a sum of weights times loops.** -/
theorem term1 (hd : 0 < d) :
    TermForm d (lift Electron.InD.D01103.data) 0 ((one01103 d)[0]'(by simp [one01103])) :=
  termForm_of_check (C := check1) (Q := tabs1) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops1 (by decide +kernel) num1
    fun p _ y _ => ⟨by
      fits_energy 0 p y d check1,
      .cons fits1_1 .nil⟩

/-- Loop 1 of term 2. -/
def loop2_1 : LoopData where
  word := [.mass, .leg, .mass]
  table := []
  lines := [[2], [4], [5], [6]]
  light := []
  cov := [[[(1, [5])], [(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1,
    [5])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [5])],
    [(1, [5])], [(1, [5])]]]
  mean := [[(1, [6])], [(1, [6])], [(1, [7])], [(1, [7])]]
  weight := [(-4, [2]), (4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(-8, [0]), (-4, [3, 9])]

/-- Loop 2 of term 2. -/
def loop2_2 : LoopData where
  word := [.leg, .mass]
  table := []
  lines := [[2, 4], [5], [6]]
  light := []
  cov := [[[(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1, [5])]], [[(1,
    [5])], [(1, [5])], [(1, [5])]]]
  mean := [[(1, [6])], [(1, [7])], [(1, [7])]]
  weight := [(4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(4, [0, 9]), (-8, [0])]

/-- The data of term 2. -/
def check2 : TermData where
  inn := [(1, [0]), (1, [3])]
  out := [(1, [2]), (1, [4]), (1, [5]), (1, [6])]
  letters := [⟨[(1, [2, 5]), (1, [2, 6]), (1, [4, 5]), (1, [4, 6])], 0, 1⟩, ⟨[(1, [8, 8])], 0,
    0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [5]),
    (1, [6])], 0, 1⟩, ⟨[(-1, [2]), (-1, [4])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, some [(1, [0])], none, some [(1, [6])],
    some [(1, [4, 6])], some [(1, [5])], some [(1, [4, 5])], some [(1, [7])]]
  y := 0
  energy := [(1, [0])]
  loops := [loop2_1, loop2_2]

/-- The tables of the loops of term 2. -/
def tabs2 : List Pairs := [traceTable (n := 0) [.mass, .leg, .mass], cutTable 0
  (traceTable (n := 0) [.leg, .mass])]

theorem loops2 : check2.loopsOK = true := by
  decide +kernel

theorem num2 : numOK (lift Electron.InD.D01103.data) 1 check2 tabs2 = true := by
  decide +kernel

theorem fits2_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check2 (pointD p y d) (loop2_1, traceTable (n := 0) [.mass, .leg, .mass])
    (markWeight d p.1.1 (p.2 1), wordLoop [.mass, .leg, .mass] ![] ![p.2 0, p.2 2, p.2 3, p.2 4]) :=
  ⟨rfl, rfl, by fits_var loop2_1, by fits_line loop2_1,
    by fits_weight (p.1.1 + p.2 1) p y d hp
        loop2_1 check2⟩

theorem fits2_2 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check2 (pointD p y d) (loop2_2, cutTable 0 (traceTable (n := 0) [.leg, .mass]))
    (waveWeight d p.1.1 (p.2 1), cutLoop 0 (wordLoop [.leg, .mass] ![]
        ![p.2 0 + p.2 2, p.2 3, p.2 4])) :=
  ⟨rfl, rfl, by fits_var loop2_2, by fits_line loop2_2,
    by fits_weight (p.1.1 + p.2 1) p y d hp
        loop2_2 check2⟩

/-- **Term 1 is a sum of weights times loops.** -/
theorem term2 (hd : 0 < d) :
    TermForm d (lift Electron.InD.D01103.data) 1 ((one01103 d)[1]'(by simp [one01103])) :=
  termForm_of_check (C := check2) (Q := tabs2) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops2 (by decide +kernel) num2
    fun p hp y _ => ⟨by
      fits_energy p.1.1 p y d check2,
      .cons (fits2_1 hp) (.cons (fits2_2 hp) .nil)⟩

end QED.FourLoop.QuenchedLoop.Num.Inner.W01103

end
