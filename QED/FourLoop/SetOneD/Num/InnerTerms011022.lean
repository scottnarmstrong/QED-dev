/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerTactics

/-!
# The subtraction terms of the table `011022` in the dimension `d`

The data of the check of `QED.FourLoop.SetOneD.Num.InnerCheck` for each term, and the proof that the
terms are those of `sub011022`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.FourLoop.QuenchedLoop.Electron (LoopData TermData crossedDet nestedDet
  allParams)

namespace QED.FourLoop.QuenchedLoop.Num.Inner.W011022

variable {d : ℝ}

/-- Loop 1 of term 1. -/
def loop1_1 : LoopData where
  word := [.mass, .leg, .light 0, .light 0]
  table := []
  lines := [[2], [4], [5], [6], [7]]
  light := [1]
  cov := [[[(1, [5])], [(1, [5])], [(1, [5])], [(1, [6])], [(1, [5])]], [[(1, [5])], [(1,
    [5])], [(1, [5])], [(1, [6])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1, [5])], [(1, [6])],
    [(1, [5])]], [[(1, [6])], [(1, [6])], [(1, [6])], [(1, [7])], [(1, [6])]], [[(1, [5])], [(1,
    [5])], [(1, [5])], [(1, [6])], [(1, [5])]]]
  mean := [[(1, [8])], [(1, [8])], [(1, [9])], [(1, [10])], [(1, [9])]]
  weight := [(-4, [2]), (4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(-8, [0]), (-4, [3, 9])]

/-- Loop 2 of term 1. -/
def loop1_2 : LoopData where
  word := [.leg, .light 0, .light 0]
  table := []
  lines := [[2, 4], [5], [6], [7]]
  light := [1]
  cov := [[[(1, [5])], [(1, [5])], [(1, [6])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1,
    [6])], [(1, [5])]], [[(1, [6])], [(1, [6])], [(1, [7])], [(1, [6])]], [[(1, [5])], [(1, [5])],
    [(1, [6])], [(1, [5])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [10])], [(1, [9])]]
  weight := [(4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(4, [0, 9]), (-8, [0])]

/-- The data of term 1. -/
def check1 : TermData where
  inn := [(1, [0]), (1, [3])]
  out := [(1, [1, 2]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [2, 6]), (1,
    [4, 6]), (1, [5, 6]), (1, [6, 7])]
  letters := [⟨[(1, [1, 2, 5]), (1, [1, 2, 6]), (1, [1, 2, 7]), (1, [1, 4, 5]), (1, [1, 4,
    6]), (1, [1, 4, 7]), (1, [2, 5, 6]), (1, [2, 6, 7]), (1, [4, 5, 6]), (1, [4, 6, 7])], 0, 1⟩,
    ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 1, 0⟩, ⟨[(1, [1]),
    (1, [6])], 0, 1⟩, ⟨[(1, [1])], 0, 1⟩, ⟨[(1, [1]), (1, [2]), (1, [4]), (1, [5]), (1, [7])], 0,
    1⟩, ⟨[(1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [5, 6]), (1, [6, 7])], 0, 1⟩, ⟨[(-1, [1, 2]),
    (-1, [1, 4]), (-1, [2, 6]), (-1, [4, 6])], 0, 1⟩, ⟨[(-1, [1, 2]), (-1, [1, 4])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, some [(1, [0])], some
    [(1, [10])], some [(1, [9])], some [(1, [6])], some [(1, [5])], some [(1, [8])], none, some
    [(1, [4, 8])], some [(1, [4, 5])], some [(1, [4, 6])]]
  y := 0
  energy := [(1, [0])]
  loops := [loop1_1, loop1_2]

/-- The tables of the loops of term 1. -/
def tabs1 : List Pairs := [traceTable (n := 1) [.mass, .leg, .light 0, .light 0],
  cutTable 0 (traceTable (n := 1) [.leg, .light 0, .light 0])]

theorem loops1 : check1.loopsOK = true := by
  decide +kernel

theorem num1 : numOK Electron.W011022.data 1 check1 tabs1 = true := by
  decide +kernel

theorem fits1_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check1 (pointD p y d) (loop1_1, traceTable (n := 1) [.mass, .leg, .light 0, .light 0])
    (markWeight d p.1.1 ((p.2 1)), wordLoop [.mass, .leg, .light 0, .light 0] ![p.1.2]
        ![p.2 0, p.2 2, p.2 3, p.2 4, p.2 5]) :=
  ⟨rfl, rfl, by fits_var loop1_1, by fits_line loop1_1,
    by fits_weight (p.1.1 + p.2 1) p y d hp
        loop1_1 check1⟩

theorem fits1_2 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check1 (pointD p y d) (loop1_2, cutTable 0 (traceTable (n := 1)
        [.leg, .light 0, .light 0]))
    (waveWeight d p.1.1 ((p.2 1)), cutLoop 0 (wordLoop [.leg, .light 0, .light 0] ![p.1.2]
        ![p.2 0 + p.2 2, p.2 3, p.2 4, p.2 5])) :=
  ⟨rfl, rfl, by fits_var loop1_2, by fits_line loop1_2,
    by fits_weight (p.1.1 + p.2 1) p y d hp
        loop1_2 check1⟩

/-- **Term 1 is a sum of weights times loops.** -/
theorem term1 (hd : 0 < d) :
    TermForm d Electron.W011022.data 1 ((sub011022 d)[0]'(by simp [sub011022])) :=
  termForm_of_check (C := check1) (Q := tabs1) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops1 (by decide +kernel) num1
    fun p hp y _ => ⟨by
      fits_energy p.1.1 p y d check1,
      .cons (fits1_1 hp) (.cons (fits1_2 hp) .nil)⟩

/-- Loop 1 of term 2. -/
def loop2_1 : LoopData where
  word := [.light 0, .light 0, .leg, .mass]
  table := []
  lines := [[2], [3], [4], [5], [7]]
  light := [0]
  cov := [[[(1, [5])], [(1, [6])], [(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [6])], [(1,
    [7])], [(1, [6])], [(1, [6])], [(1, [6])]], [[(1, [5])], [(1, [6])], [(1, [5])], [(1, [5])],
    [(1, [5])]], [[(1, [5])], [(1, [6])], [(1, [5])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1,
    [6])], [(1, [5])], [(1, [5])], [(1, [5])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [8])], [(1, [10])], [(1, [10])]]
  weight := [(-4, [2]), (4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(-8, [1]), (-4, [6, 9])]

/-- Loop 2 of term 2. -/
def loop2_2 : LoopData where
  word := [.light 0, .light 0, .leg]
  table := []
  lines := [[2], [3], [4], [5, 7]]
  light := [0]
  cov := [[[(1, [5])], [(1, [6])], [(1, [5])], [(1, [5])]], [[(1, [6])], [(1, [7])], [(1,
    [6])], [(1, [6])]], [[(1, [5])], [(1, [6])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1, [6])],
    [(1, [5])], [(1, [5])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [8])], [(1, [10])]]
  weight := [(4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(4, [1, 9]), (-8, [1])]

/-- The data of term 2. -/
def check2 : TermData where
  inn := [(1, [1]), (1, [6])]
  out := [(1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 7]), (1, [2, 3]), (1,
    [3, 4]), (1, [3, 5]), (1, [3, 7])]
  letters := [⟨[(1, [0, 2, 5]), (1, [0, 2, 7]), (1, [0, 3, 5]), (1, [0, 3, 7]), (1, [0, 4,
    5]), (1, [0, 4, 7]), (1, [2, 3, 5]), (1, [2, 3, 7]), (1, [3, 4, 5]), (1, [3, 4, 7])], 0, 1⟩,
    ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [1])], 1, 0⟩, ⟨[(1, [0]),
    (1, [3])], 0, 1⟩, ⟨[(1, [0])], 0, 1⟩, ⟨[(1, [0]), (1, [2]), (1, [4]), (1, [5]), (1, [7])], 0,
    1⟩, ⟨[(1, [0, 5]), (1, [0, 7]), (1, [3, 5]), (1, [3, 7])], 0, 1⟩, ⟨[(1, [0, 5]), (1, [0, 7])],
    0, 1⟩, ⟨[(-1, [0, 2]), (-1, [0, 3]), (-1, [0, 4]), (-1, [2, 3]), (-1, [3, 4])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, some [(1, [0])], none, some [(1, [10])], some [(1,
    [4, 10])], some [(1, [5])], some [(1, [4, 5])], some [(1, [8])], some [(1, [9])], some [(1,
    [6])], some [(1, [4, 6])]]
  y := 0
  energy := [(1, [1])]
  loops := [loop2_1, loop2_2]

/-- The tables of the loops of term 2. -/
def tabs2 : List Pairs := [traceTable (n := 1) [.light 0, .light 0, .leg, .mass],
  cutTable 3 (traceTable (n := 1) [.light 0, .light 0, .leg])]

theorem loops2 : check2.loopsOK = true := by
  decide +kernel

theorem num2 : numOK Electron.W011022.data 2 check2 tabs2 = true := by
  decide +kernel

theorem fits2_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check2 (pointD p y d) (loop2_1, traceTable (n := 1) [.light 0, .light 0, .leg, .mass])
    (markWeight d p.1.2 ((p.2 4)), wordLoop [.light 0, .light 0, .leg, .mass] ![p.1.1]
        ![p.2 0, p.2 1, p.2 2, p.2 3, p.2 5]) :=
  ⟨rfl, rfl, by fits_var loop2_1, by fits_line loop2_1,
    by fits_weight (p.1.2 + p.2 4) p y d hp
        loop2_1 check2⟩

theorem fits2_2 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check2 (pointD p y d) (loop2_2, cutTable 3 (traceTable (n := 1)
        [.light 0, .light 0, .leg]))
    (waveWeight d p.1.2 ((p.2 4)), cutLoop 3 (wordLoop [.light 0, .light 0, .leg] ![p.1.1]
        ![p.2 0, p.2 1, p.2 2, p.2 3 + p.2 5])) :=
  ⟨rfl, rfl, by fits_var loop2_2, by fits_line loop2_2,
    by fits_weight (p.1.2 + p.2 4) p y d hp
        loop2_2 check2⟩

/-- **Term 2 is a sum of weights times loops.** -/
theorem term2 (hd : 0 < d) :
    TermForm d Electron.W011022.data 2 ((sub011022 d)[1]'(by simp [sub011022])) :=
  termForm_of_check (C := check2) (Q := tabs2) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops2 (by decide +kernel) num2
    fun p hp y _ => ⟨by
      fits_energy p.1.2 p y d check2,
      .cons (fits2_1 hp) (.cons (fits2_2 hp) .nil)⟩

/-- Loop 1 of term 3. -/
def loop3_1 : LoopData where
  word := [.mass, .leg, .mass]
  table := []
  lines := [[2], [4], [5], [7]]
  light := []
  cov := [[[(1, [7])], [(1, [7])], [(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])], [(1,
    [7])], [(1, [7])]], [[(1, [7])], [(1, [7])], [(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])],
    [(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [8])], [(1, [9])], [(1, [9])]]
  weight := [(4, [2, 2]), (-4, [2, 2, 4]), (4, [2, 2, 4, 6]), (-4, [2, 2, 6]), (8, [2, 4]),
    (-16, [2, 4, 6]), (8, [2, 6]), (16, [4, 6])]
  deg := 2
  full := [(16, [0, 0, 1, 1]), (8, [0, 0, 1, 6, 9]), (16, [0, 0, 1, 6]), (8, [0, 0, 6, 6, 9]),
    (8, [0, 1, 1, 3, 9]), (16, [0, 1, 1, 3]), (4, [0, 1, 3, 6, 9, 9]), (16, [0, 1, 3, 6, 9]), (16,
    [0, 1, 3, 6]), (4, [0, 3, 6, 6, 9, 9]), (8, [0, 3, 6, 6, 9]), (8, [1, 1, 3, 3, 9]), (4, [1, 3,
    3, 6, 9, 9]), (8, [1, 3, 3, 6, 9]), (4, [3, 3, 6, 6, 9, 9])]

/-- Loop 2 of term 3. -/
def loop3_2 : LoopData where
  word := [.mass, .leg]
  table := []
  lines := [[2], [4], [5, 7]]
  light := []
  cov := [[[(1, [7])], [(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])], [(1, [7])]], [[(1,
    [7])], [(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [8])], [(1, [9])]]
  weight := [(4, [2, 2, 4, 6]), (-4, [2, 2, 6]), (-16, [2, 4, 6]), (8, [2, 6]), (16, [4, 6])]
  deg := 2
  full := [(-8, [0, 0, 1, 1, 9]), (16, [0, 0, 1, 1]), (-8, [0, 0, 1, 6, 9]), (16, [0, 0, 1,
    6]), (-4, [0, 1, 1, 3, 9, 9]), (16, [0, 1, 1, 3]), (-4, [0, 1, 3, 6, 9, 9]), (16, [0, 1, 3,
    6]), (-4, [1, 1, 3, 3, 9, 9]), (8, [1, 1, 3, 3, 9]), (-4, [1, 3, 3, 6, 9, 9]), (8, [1, 3, 3,
    6, 9])]

/-- Loop 3 of term 3. -/
def loop3_3 : LoopData where
  word := [.leg, .mass]
  table := []
  lines := [[2, 4], [5], [7]]
  light := []
  cov := [[[(1, [7])], [(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])], [(1, [7])]], [[(1,
    [7])], [(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [9])]]
  weight := [(-4, [2, 2, 4]), (4, [2, 2, 4, 6]), (8, [2, 4]), (-16, [2, 4, 6]), (16, [4, 6])]
  deg := 2
  full := [(-8, [0, 0, 1, 1, 9]), (16, [0, 0, 1, 1]), (-4, [0, 0, 1, 6, 9, 9]), (16, [0, 0, 1,
    6]), (-4, [0, 0, 6, 6, 9, 9]), (8, [0, 0, 6, 6, 9]), (-8, [0, 1, 1, 3, 9]), (16, [0, 1, 1,
    3]), (-4, [0, 1, 3, 6, 9, 9]), (16, [0, 1, 3, 6]), (-4, [0, 3, 6, 6, 9, 9]), (8, [0, 3, 6, 6,
    9])]

/-- Loop 4 of term 3. -/
def loop3_4 : LoopData where
  word := [.leg]
  table := []
  lines := [[2, 4], [5, 7]]
  light := []
  cov := [[[(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [9])]]
  weight := [(4, [2, 2, 4, 6]), (-16, [2, 4, 6]), (16, [4, 6])]
  deg := 2
  full := [(4, [0, 0, 1, 1, 9, 9]), (-16, [0, 0, 1, 1, 9]), (16, [0, 0, 1, 1]), (4, [0, 0, 1,
    6, 9, 9]), (-16, [0, 0, 1, 6, 9]), (16, [0, 0, 1, 6]), (4, [0, 1, 1, 3, 9, 9]), (-16, [0, 1,
    1, 3, 9]), (16, [0, 1, 1, 3]), (4, [0, 1, 3, 6, 9, 9]), (-16, [0, 1, 3, 6, 9]), (16, [0, 1, 3,
    6])]

/-- The data of term 3. -/
def check3 : TermData where
  inn := [(1, [0, 1]), (1, [0, 6]), (1, [1, 3]), (1, [3, 6])]
  out := [(1, [2]), (1, [4]), (1, [5]), (1, [7])]
  letters := [⟨[(1, [2, 5]), (1, [2, 7]), (1, [4, 5]), (1, [4, 7])], 0, 1⟩, ⟨[(1, [8, 8])], 0,
    0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [1]), (1, [6])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [0, 6])], 1, 0⟩,
    ⟨[(1, [0]), (1, [3])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [1, 3])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1,
    [5]), (1, [7])], 0, 1⟩, ⟨[(-1, [2]), (-1, [4])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, some [(1, [0])], some [(1, [9])], some [(1, [6, 9])], some [(1, [7])], some [(1,
    [6, 7])], some [(1, [8])], some [(1, [4, 8])], some [(1, [4, 7])], some [(1, [4, 6, 7])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop3_1, loop3_2, loop3_3, loop3_4]

/-- The tables of the loops of term 3. -/
def tabs3 : List Pairs := [traceTable (n := 0) [.mass, .leg, .mass], cutTable 2
  (traceTable (n := 0) [.mass, .leg]), cutTable 0 (traceTable (n := 0) [.leg, .mass]), cutTable 0
  (cutTable 1 (traceTable (n := 0) [.leg]))]

theorem loops3 : check3.loopsOK = true := by
  decide +kernel

theorem num3 : numOK Electron.W011022.data 3 check3 tabs3 = true := by
  decide +kernel

theorem fits3_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check3 (pointD p y d) (loop3_1, traceTable (n := 0) [.mass, .leg, .mass])
    (markWeight d p.1.1 (p.2 1) * markWeight d p.1.2 (p.2 4), wordLoop [.mass, .leg, .mass] ![]
        ![p.2 0, p.2 2, p.2 3, p.2 5]) :=
  ⟨rfl, rfl, by fits_var loop3_1, by fits_line loop3_1,
    by fits_product (p.1.1 + p.2 1) (p.1.2 + p.2 4) p y d hp
        loop3_1 check3⟩

theorem fits3_2 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check3 (pointD p y d) (loop3_2, cutTable 2 (traceTable (n := 0) [.mass, .leg]))
    (markWeight d p.1.1 (p.2 1) * waveWeight d p.1.2 (p.2 4), cutLoop 2
        (wordLoop [.mass, .leg] ![] ![p.2 0, p.2 2, p.2 3 + p.2 5])) :=
  ⟨rfl, rfl, by fits_var loop3_2, by fits_line loop3_2,
    by fits_product (p.1.1 + p.2 1) (p.1.2 + p.2 4) p y d hp
        loop3_2 check3⟩

theorem fits3_3 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check3 (pointD p y d) (loop3_3, cutTable 0 (traceTable (n := 0) [.leg, .mass]))
    (waveWeight d p.1.1 (p.2 1) * markWeight d p.1.2 (p.2 4), cutLoop 0
        (wordLoop [.leg, .mass] ![] ![p.2 0 + p.2 2, p.2 3, p.2 5])) :=
  ⟨rfl, rfl, by fits_var loop3_3, by fits_line loop3_3,
    by fits_product (p.1.1 + p.2 1) (p.1.2 + p.2 4) p y d hp
        loop3_3 check3⟩

theorem fits3_4 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check3 (pointD p y d) (loop3_4, cutTable 0 (cutTable 1 (traceTable (n := 0) [.leg])))
    (waveWeight d p.1.1 (p.2 1) * waveWeight d p.1.2 (p.2 4), cutLoop 0
        (cutLoop 1 (wordLoop [.leg] ![] ![p.2 0 + p.2 2, p.2 3 + p.2 5]))) :=
  ⟨rfl, rfl, by fits_var loop3_4, by fits_line loop3_4,
    by fits_product (p.1.1 + p.2 1) (p.1.2 + p.2 4) p y d hp
        loop3_4 check3⟩

/-- **Term 3 is a sum of weights times loops.** -/
theorem term3 (hd : 0 < d) :
    TermForm d Electron.W011022.data 3 ((sub011022 d)[2]'(by simp [sub011022])) :=
  termForm_of_check (C := check3) (Q := tabs3) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops3 (by decide +kernel) num3
    fun p hp y _ => ⟨by
      fits_energy (p.1.1 + p.1.2) p y d check3,
      .cons (fits3_1 hp) (.cons (fits3_2 hp) (.cons (fits3_3 hp) (.cons (fits3_4 hp) .nil)))⟩

end QED.FourLoop.QuenchedLoop.Num.Inner.W011022
end
