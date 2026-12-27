/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerTactics

/-!
# The subtraction terms of the table `010122` in the dimension `d`

The data of the check of `QED.FourLoop.SetOneD.Num.InnerCheck` for each term, and the proof that the
terms are those of `sub010122`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.FourLoop.QuenchedLoop.Electron (LoopData TermData crossedDet nestedDet
  allParams)

namespace QED.FourLoop.QuenchedLoop.Num.Inner.W010122

variable {d : ℝ}

/-- Loop 1 of term 1. -/
def loop1_1 : LoopData where
  word := [.leg, .light 0, .light 0]
  table := []
  lines := [[2], [5], [6], [7]]
  light := [1]
  cov := [[[(1, [5])], [(1, [5])], [(1, [6])], [(1, [5])]], [[(1, [5])], [(1, [5])], [(1,
    [6])], [(1, [5])]], [[(1, [6])], [(1, [6])], [(1, [7])], [(1, [6])]], [[(1, [5])], [(1, [5])],
    [(1, [6])], [(1, [5])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [10])], [(1, [9])]]
  weight := [(2, [2, 2, 3]), (-8, [2, 3]), (8, [3])]
  deg := 1
  full := [(2, [9, 9]), (-8, [9]), (8, [])]

/-- The data of term 1. -/
def check1 : TermData where
  inn := [(1, [0]), (1, [3]), (1, [4])]
  out := [(1, [1, 2]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [2, 6]), (1, [5, 6]), (1,
    [6, 7])]
  letters := [⟨[(1, [1, 2, 5]), (1, [1, 2, 6]), (1, [1, 2, 7]), (1, [2, 5, 6]), (1, [2, 6,
    7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [])], 1, 0⟩, ⟨[(1, [0])], 1, 0⟩,
    ⟨[(1, [1]), (1, [6])], 0, 1⟩, ⟨[(1, [1])], 0, 1⟩, ⟨[(1, [1]), (1, [2]), (1, [5]), (1, [7])],
    0, 1⟩, ⟨[(1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1, [5, 6]), (1, [6, 7])], 0, 1⟩, ⟨[(-1, [1,
    2]), (-1, [2, 6])], 0, 1⟩, ⟨[(-1, [1, 2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, some [(1,
    [0])], some [(1, [3])], some [(1, [6])], some [(1, [10])], some [(1, [9])], some [(1, [5])],
    some [(1, [8])]]
  y := 0
  energy := [(1, [0])]
  loops := [loop1_1]

/-- The tables of the loops of term 1. -/
def tabs1 : List Pairs := [traceTable (n := 1) [.leg, .light 0, .light 0]]

theorem loops1 : check1.loopsOK = true := by
  decide +kernel

theorem num1 : numOK Electron.W010122.data 1 check1 tabs1 = true := by
  decide +kernel

theorem fits1_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check1 (pointD p y d) (loop1_1, traceTable (n := 1) [.leg, .light 0, .light 0])
    (vertexWeight d p.1.1 (p.2 1 + p.2 2), wordLoop [.leg, .light 0, .light 0] ![p.1.2]
        ![p.2 0, p.2 3, p.2 4, p.2 5]) :=
  ⟨rfl, rfl, by fits_var loop1_1, by fits_line loop1_1,
    by fits_weight (p.1.1 + (p.2 1 + p.2 2)) p y d hp
        loop1_1 check1⟩

/-- **Term 1 is a sum of weights times loops.** -/
theorem term1 (hd : 0 < d) :
    TermForm d Electron.W010122.data 1 ((sub010122 d)[0]'(by simp [sub010122])) :=
  termForm_of_check (C := check1) (Q := tabs1) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops1 (by decide +kernel) num1
    fun p hp y _ => ⟨by
      fits_energy p.1.1 p y d check1,
      .cons (fits1_1 hp) .nil⟩

/-- Loop 1 of term 2. -/
def loop2_1 : LoopData where
  word := [.leg]
  table := []
  lines := [[3], [4]]
  light := []
  cov := [[[(1, [8])], [(1, [8])]], [[(1, [8])], [(1, [8])]]]
  mean := [[(1, [9])], [(1, [10])]]
  weight := [(1, [2, 2, 2, 2, 3, 3, 5, 5]), (1, [2, 2, 2, 2, 3, 3, 5, 7]), (-4, [2, 2, 2, 3,
    3, 5, 5]), (-4, [2, 2, 2, 3, 3, 5, 7]), (16, [2, 3, 3, 5, 5]), (16, [2, 3, 3, 5, 7]), (-16,
    [3, 3, 5, 5]), (-16, [3, 3, 5, 7])]
  deg := 2
  full := [(1, [1, 1, 9, 9, 9, 9]), (-4, [1, 1, 9, 9, 9]), (16, [1, 1, 9]), (-16, [1, 1]), (1,
    [1, 6, 9, 9, 9, 9]), (-4, [1, 6, 9, 9, 9]), (16, [1, 6, 9]), (-16, [1, 6])]

/-- The data of term 2. -/
def check2 : TermData where
  inn := [(1, [0, 1]), (1, [0, 6]), (1, [1, 2]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (1,
    [2, 6]), (1, [5, 6]), (1, [6, 7])]
  out := [(1, [3]), (1, [4])]
  letters := [⟨[(1, [3, 4])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [])], 1,
    0⟩, ⟨[(1, [0])], 0, 0⟩, ⟨[(1, [1])], 0, 0⟩, ⟨[(1, [2]), (1, [5]), (1, [7])], 0, 0⟩, ⟨[(1,
    [6])], 0, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [4])], 0, 1⟩, ⟨[(-1, [3])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, some [(1, [0])], some [(1, [3, 5])], some [(1, [3, 5]),
    (1, [3, 7])], some [(1, [8])], some [(1, [10])], some [(1, [9])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop2_1]

/-- The tables of the loops of term 2. -/
def tabs2 : List Pairs := [traceTable (n := 0) [.leg]]

theorem loops2 : check2.loopsOK = true := by
  decide +kernel

theorem num2 : numOK Electron.W010122.data 2 check2 tabs2 = true := by
  decide +kernel

theorem fits2_1 (hd : 0 < d) {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ}
    (hy : 0 < y) :
    Fits d check2 (pointD p y d) (loop2_1, traceTable (n := 0) [.leg])
    (outerVertex d p.1.1 p.1.2 (p.2 3 + p.2 5 + p.2 0) (p.2 4), wordLoop [.leg] ![] ![p.2 1, p.2 2])
        :=
  ⟨rfl, rfl, by fits_var loop2_1, by fits_line loop2_1,
    by fits_pair (ringDet p.1.1 p.1.2 (p.2 3 + p.2 5 + p.2 0)
        (p.2 4)) p y d hp hy hd
        loop2_1 check2⟩

/-- **Term 2 is a sum of weights times loops.** -/
theorem term2 (hd : 0 < d) :
    TermForm d Electron.W010122.data 2 ((sub010122 d)[1]'(by simp [sub010122])) :=
  termForm_of_check (C := check2) (Q := tabs2) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops2 (by decide +kernel) num2
    fun p hp y hy => ⟨by
      fits_energy (p.1.1 + p.1.2) p y d check2,
      .cons (fits2_1 hd hp hy) .nil⟩

/-- Loop 1 of term 3. -/
def loop3_1 : LoopData where
  word := [.light 0, .leg, .light 0, .mass]
  table := []
  lines := [[2], [3], [4], [5], [7]]
  light := [0]
  cov := [[[(1, [5])], [(1, [6])], [(1, [6])], [(1, [5])], [(1, [5])]], [[(1, [6])], [(1,
    [7])], [(1, [7])], [(1, [6])], [(1, [6])]], [[(1, [6])], [(1, [7])], [(1, [7])], [(1, [6])],
    [(1, [6])]], [[(1, [5])], [(1, [6])], [(1, [6])], [(1, [5])], [(1, [5])]], [[(1, [5])], [(1,
    [6])], [(1, [6])], [(1, [5])], [(1, [5])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [10])], [(1, [11])], [(1, [11])]]
  weight := [(-4, [2]), (4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(-8, [1]), (-4, [6, 9])]

/-- Loop 2 of term 3. -/
def loop3_2 : LoopData where
  word := [.light 0, .leg, .light 0]
  table := []
  lines := [[2], [3], [4], [5, 7]]
  light := [0]
  cov := [[[(1, [5])], [(1, [6])], [(1, [6])], [(1, [5])]], [[(1, [6])], [(1, [7])], [(1,
    [7])], [(1, [6])]], [[(1, [6])], [(1, [7])], [(1, [7])], [(1, [6])]], [[(1, [5])], [(1, [6])],
    [(1, [6])], [(1, [5])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [10])], [(1, [11])]]
  weight := [(4, [2, 4]), (-8, [4])]
  deg := 1
  full := [(4, [1, 9]), (-8, [1])]

/-- The data of term 3. -/
def check3 : TermData where
  inn := [(1, [1]), (1, [6])]
  out := [(1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (1, [0, 7]), (1, [2, 3]), (1,
    [2, 4]), (1, [3, 5]), (1, [3, 7]), (1, [4, 5]), (1, [4, 7])]
  letters := [⟨[(1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 7]), (1, [0, 3, 4]), (1, [0, 3,
    5]), (1, [0, 3, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2,
    4, 7]), (1, [3, 4, 5]), (1, [3, 4, 7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩,
    ⟨[(1, [])], 1, 0⟩, ⟨[(1, [1])], 1, 0⟩, ⟨[(1, [0]), (1, [3]), (1, [4])], 0, 1⟩, ⟨[(1, [0])], 0,
    1⟩, ⟨[(1, [0]), (1, [2]), (1, [5]), (1, [7])], 0, 1⟩, ⟨[(1, [0, 4]), (1, [0, 5]), (1, [0, 7]),
    (1, [3, 5]), (1, [3, 7]), (1, [4, 5]), (1, [4, 7])], 0, 1⟩, ⟨[(1, [0, 4]), (1, [0, 5]), (1,
    [0, 7]), (1, [2, 4]), (1, [4, 5]), (1, [4, 7])], 0, 1⟩, ⟨[(-1, [0, 2]), (-1, [0, 3]), (-1, [2,
    3]), (-1, [3, 5]), (-1, [3, 7])], 0, 1⟩, ⟨[(-1, [0, 2]), (-1, [0, 3]), (-1, [2, 3]), (-1, [2,
    4])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, none, none, some [(1, [0])], none,
    some [(1, [11])], some [(1, [4, 11])], some [(1, [5])], some [(1, [4, 5])], some [(1, [10])],
    some [(1, [6])], some [(1, [4, 6])], some [(1, [9])], some [(1, [7])], some [(1, [8])]]
  y := 0
  energy := [(1, [1])]
  loops := [loop3_1, loop3_2]

/-- The tables of the loops of term 3. -/
def tabs3 : List Pairs := [traceTable (n := 1) [.light 0, .leg, .light 0, .mass],
  cutTable 3 (traceTable (n := 1) [.light 0, .leg, .light 0])]

theorem loops3 : check3.loopsOK = true := by
  decide +kernel

theorem num3 : numOK Electron.W010122.data 3 check3 tabs3 = true := by
  decide +kernel

theorem fits3_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check3 (pointD p y d) (loop3_1, traceTable (n := 1) [.light 0, .leg, .light 0, .mass])
    (markWeight d p.1.2 ((p.2 4)), wordLoop [.light 0, .leg, .light 0, .mass] ![p.1.1]
        ![p.2 0, p.2 1, p.2 2, p.2 3, p.2 5]) :=
  ⟨rfl, rfl, by fits_var loop3_1, by fits_line loop3_1,
    by fits_weight (p.1.2 + p.2 4) p y d hp
        loop3_1 check3⟩

theorem fits3_2 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check3 (pointD p y d) (loop3_2, cutTable 3 (traceTable (n := 1)
        [.light 0, .leg, .light 0]))
    (waveWeight d p.1.2 ((p.2 4)), cutLoop 3 (wordLoop [.light 0, .leg, .light 0] ![p.1.1]
        ![p.2 0, p.2 1, p.2 2, p.2 3 + p.2 5])) :=
  ⟨rfl, rfl, by fits_var loop3_2, by fits_line loop3_2,
    by fits_weight (p.1.2 + p.2 4) p y d hp
        loop3_2 check3⟩

/-- **Term 3 is a sum of weights times loops.** -/
theorem term3 (hd : 0 < d) :
    TermForm d Electron.W010122.data 3 ((sub010122 d)[2]'(by simp [sub010122])) :=
  termForm_of_check (C := check3) (Q := tabs3) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops3 (by decide +kernel) num3
    fun p hp y _ => ⟨by
      fits_energy p.1.2 p y d check3,
      .cons (fits3_1 hp) (.cons (fits3_2 hp) .nil)⟩

/-- Loop 1 of term 4. -/
def loop4_1 : LoopData where
  word := [.leg, .mass]
  table := []
  lines := [[2], [5], [7]]
  light := []
  cov := [[[(1, [7])], [(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])], [(1, [7])]], [[(1,
    [7])], [(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [9])], [(1, [9])]]
  weight := [(-2, [2, 2, 2, 3]), (2, [2, 2, 2, 3, 6]), (8, [2, 2, 3]), (-12, [2, 2, 3, 6]),
    (-8, [2, 3]), (24, [2, 3, 6]), (-16, [3, 6])]
  deg := 2
  full := [(-4, [0, 1, 1, 9, 9]), (16, [0, 1, 1, 9]), (-16, [0, 1, 1]), (-2, [0, 1, 6, 9, 9,
    9]), (4, [0, 1, 6, 9, 9]), (8, [0, 1, 6, 9]), (-16, [0, 1, 6]), (-2, [0, 6, 6, 9, 9, 9]), (8,
    [0, 6, 6, 9, 9]), (-8, [0, 6, 6, 9]), (-4, [1, 1, 3, 9, 9]), (16, [1, 1, 3, 9]), (-16, [1, 1,
    3]), (-4, [1, 1, 4, 9, 9]), (16, [1, 1, 4, 9]), (-16, [1, 1, 4]), (-2, [1, 3, 6, 9, 9, 9]),
    (4, [1, 3, 6, 9, 9]), (8, [1, 3, 6, 9]), (-16, [1, 3, 6]), (-2, [1, 4, 6, 9, 9, 9]), (4, [1,
    4, 6, 9, 9]), (8, [1, 4, 6, 9]), (-16, [1, 4, 6]), (-2, [3, 6, 6, 9, 9, 9]), (8, [3, 6, 6, 9,
    9]), (-8, [3, 6, 6, 9]), (-2, [4, 6, 6, 9, 9, 9]), (8, [4, 6, 6, 9, 9]), (-8, [4, 6, 6, 9])]

/-- Loop 2 of term 4. -/
def loop4_2 : LoopData where
  word := [.leg]
  table := []
  lines := [[2], [5, 7]]
  light := []
  cov := [[[(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [9])]]
  weight := [(2, [2, 2, 2, 3, 6]), (-12, [2, 2, 3, 6]), (24, [2, 3, 6]), (-16, [3, 6])]
  deg := 2
  full := [(2, [0, 1, 1, 9, 9, 9]), (-12, [0, 1, 1, 9, 9]), (24, [0, 1, 1, 9]), (-16, [0, 1,
    1]), (2, [0, 1, 6, 9, 9, 9]), (-12, [0, 1, 6, 9, 9]), (24, [0, 1, 6, 9]), (-16, [0, 1, 6]),
    (2, [1, 1, 3, 9, 9, 9]), (-12, [1, 1, 3, 9, 9]), (24, [1, 1, 3, 9]), (-16, [1, 1, 3]), (2, [1,
    1, 4, 9, 9, 9]), (-12, [1, 1, 4, 9, 9]), (24, [1, 1, 4, 9]), (-16, [1, 1, 4]), (2, [1, 3, 6,
    9, 9, 9]), (-12, [1, 3, 6, 9, 9]), (24, [1, 3, 6, 9]), (-16, [1, 3, 6]), (2, [1, 4, 6, 9, 9,
    9]), (-12, [1, 4, 6, 9, 9]), (24, [1, 4, 6, 9]), (-16, [1, 4, 6])]

/-- The data of term 4. -/
def check4 : TermData where
  inn := [(1, [0, 1]), (1, [0, 6]), (1, [1, 3]), (1, [1, 4]), (1, [3, 6]), (1, [4, 6])]
  out := [(1, [2]), (1, [5]), (1, [7])]
  letters := [⟨[(1, [2, 5]), (1, [2, 7])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩,
    ⟨[(1, [1]), (1, [6])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [0, 6])], 1, 0⟩, ⟨[(1, [0]), (1, [3]), (1,
    [4])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [1, 3]), (1, [1, 4])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩, ⟨[(1, [5]),
    (1, [7])], 0, 1⟩, ⟨[(-1, [2])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none, some
    [(1, [3])], none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, none, none, none, some [(1, [0])], some [(1, [7])],
    some [(1, [6, 7])], some [(1, [9])], some [(1, [6, 9])], some [(1, [8])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop4_1, loop4_2]

/-- The tables of the loops of term 4. -/
def tabs4 : List Pairs := [traceTable (n := 0) [.leg, .mass], cutTable 1 (traceTable (n
  := 0) [.leg])]

theorem loops4 : check4.loopsOK = true := by
  decide +kernel

theorem num4 : numOK Electron.W010122.data 4 check4 tabs4 = true := by
  decide +kernel

theorem fits4_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check4 (pointD p y d) (loop4_1, traceTable (n := 0) [.leg, .mass])
    (vertexWeight d p.1.1 (p.2 1 + p.2 2) * markWeight d p.1.2 (p.2 4), wordLoop [.leg, .mass] ![]
        ![p.2 0, p.2 3, p.2 5]) :=
  ⟨rfl, rfl, by fits_var loop4_1, by fits_line loop4_1,
    by fits_product (p.1.1 + (p.2 1 + p.2 2)) (p.1.2 + p.2 4) p y d hp
        loop4_1 check4⟩

theorem fits4_2 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check4 (pointD p y d) (loop4_2, cutTable 1 (traceTable (n := 0) [.leg]))
    (vertexWeight d p.1.1 (p.2 1 + p.2 2) * waveWeight d p.1.2 (p.2 4), cutLoop 1
        (wordLoop [.leg] ![] ![p.2 0, p.2 3 + p.2 5])) :=
  ⟨rfl, rfl, by fits_var loop4_2, by fits_line loop4_2,
    by fits_product (p.1.1 + (p.2 1 + p.2 2)) (p.1.2 + p.2 4) p y d hp
        loop4_2 check4⟩

/-- **Term 4 is a sum of weights times loops.** -/
theorem term4 (hd : 0 < d) :
    TermForm d Electron.W010122.data 4 ((sub010122 d)[3]'(by simp [sub010122])) :=
  termForm_of_check (C := check4) (Q := tabs4) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops4 (by decide +kernel) num4
    fun p hp y _ => ⟨by
      fits_energy (p.1.1 + p.1.2) p y d check4,
      .cons (fits4_1 hp) (.cons (fits4_2 hp) .nil)⟩

/-- Loop 1 of term 5. -/
def loop5_1 : LoopData where
  word := [.leg]
  table := []
  lines := [[3], [4]]
  light := []
  cov := [[[(1, [7])], [(1, [7])]], [[(1, [7])], [(1, [7])]]]
  mean := [[(1, [8])], [(1, [9])]]
  weight := [(-1, [2, 2, 2, 2, 4, 5, 5]), (4, [2, 2, 2, 4, 5, 5]), (-16, [2, 4, 5, 5]), (16,
    [4, 5, 5])]
  deg := 3
  full := [(-1, [0, 1, 1, 1, 9, 9, 9, 9]), (4, [0, 1, 1, 1, 9, 9, 9]), (-16, [0, 1, 1, 1, 9]),
    (16, [0, 1, 1, 1]), (-2, [0, 1, 1, 6, 9, 9, 9, 9]), (8, [0, 1, 1, 6, 9, 9, 9]), (-32, [0, 1,
    1, 6, 9]), (32, [0, 1, 1, 6]), (-1, [0, 1, 6, 6, 9, 9, 9, 9]), (4, [0, 1, 6, 6, 9, 9, 9]),
    (-16, [0, 1, 6, 6, 9]), (16, [0, 1, 6, 6]), (-1, [1, 1, 1, 2, 9, 9, 9, 9]), (4, [1, 1, 1, 2,
    9, 9, 9]), (-16, [1, 1, 1, 2, 9]), (16, [1, 1, 1, 2]), (-1, [1, 1, 1, 5, 9, 9, 9, 9]), (4, [1,
    1, 1, 5, 9, 9, 9]), (-16, [1, 1, 1, 5, 9]), (16, [1, 1, 1, 5]), (-1, [1, 1, 1, 7, 9, 9, 9,
    9]), (4, [1, 1, 1, 7, 9, 9, 9]), (-16, [1, 1, 1, 7, 9]), (16, [1, 1, 1, 7]), (-2, [1, 1, 2, 6,
    9, 9, 9, 9]), (8, [1, 1, 2, 6, 9, 9, 9]), (-32, [1, 1, 2, 6, 9]), (32, [1, 1, 2, 6]), (-2, [1,
    1, 5, 6, 9, 9, 9, 9]), (8, [1, 1, 5, 6, 9, 9, 9]), (-32, [1, 1, 5, 6, 9]), (32, [1, 1, 5, 6]),
    (-2, [1, 1, 6, 7, 9, 9, 9, 9]), (8, [1, 1, 6, 7, 9, 9, 9]), (-32, [1, 1, 6, 7, 9]), (32, [1,
    1, 6, 7]), (-1, [1, 2, 6, 6, 9, 9, 9, 9]), (4, [1, 2, 6, 6, 9, 9, 9]), (-16, [1, 2, 6, 6, 9]),
    (16, [1, 2, 6, 6]), (-1, [1, 5, 6, 6, 9, 9, 9, 9]), (4, [1, 5, 6, 6, 9, 9, 9]), (-16, [1, 5,
    6, 6, 9]), (16, [1, 5, 6, 6]), (-1, [1, 6, 6, 7, 9, 9, 9, 9]), (4, [1, 6, 6, 7, 9, 9, 9]),
    (-16, [1, 6, 6, 7, 9]), (16, [1, 6, 6, 7])]

/-- The data of term 5. -/
def check5 : TermData where
  inn := [(1, [0, 1]), (1, [0, 6]), (1, [1, 2]), (1, [1, 5]), (1, [1, 7]), (1, [2, 6]), (1,
    [5, 6]), (1, [6, 7])]
  out := [(1, [3]), (1, [4])]
  letters := [⟨[(1, [3, 4])], 0, 1⟩, ⟨[(1, [8, 8])], 0, 0⟩, ⟨[(1, [9])], 0, 0⟩, ⟨[(1, [0]),
    (1, [2]), (1, [5]), (1, [7])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [1, 2]), (1, [1, 5]), (1, [1, 7])],
    1, 0⟩, ⟨[(1, [1]), (1, [6])], 1, 0⟩, ⟨[(1, [0, 1]), (1, [0, 6])], 1, 0⟩, ⟨[(1, [])], 0, 1⟩,
    ⟨[(1, [4])], 0, 1⟩, ⟨[(-1, [3])], 0, 1⟩]
  atoms := [none, none, none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, some [(1, [0])], none, none, some [(1, [7])], some [(1,
    [9])], some [(1, [8])], none, none, none, none, none, none, none, none, none, none, none,
    none, none, none, none, none, none, none, some [(1, [5])], some [(1, [4, 5])]]
  y := 0
  energy := [(1, [0]), (1, [1])]
  loops := [loop5_1]

/-- The tables of the loops of term 5. -/
def tabs5 : List Pairs := [traceTable (n := 0) [.leg]]

theorem loops5 : check5.loopsOK = true := by
  decide +kernel

theorem num5 : numOK Electron.W010122.data 5 check5 tabs5 = true := by
  decide +kernel

theorem fits5_1 {p : (ℝ × ℝ) × (Fin 6 → ℝ)} (hp : p ∈ allParams 6) {y : ℝ} :
    Fits d check5 (pointD p y d) (loop5_1, traceTable (n := 0) [.leg])
    (selfVertex d p.1.1 p.1.2 (p.2 3 + p.2 5 + p.2 0) (p.2 4), wordLoop [.leg] ![] ![p.2 1, p.2 2])
        :=
  ⟨rfl, rfl, by fits_var loop5_1, by fits_line loop5_1,
    by fits_weight ((p.1.1 + (p.2 3 + p.2 5 + p.2 0))
        * (p.1.2 + p.2 4)) p y d hp
        loop5_1 check5⟩

/-- **Term 5 is a sum of weights times loops.** -/
theorem term5 (hd : 0 < d) :
    TermForm d Electron.W010122.data 5 ((sub010122 d)[4]'(by simp [sub010122])) :=
  termForm_of_check (C := check5) (Q := tabs5) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops5 (by decide +kernel) num5
    fun p hp y _ => ⟨by
      fits_energy (p.1.1 + p.1.2) p y d check5,
      .cons (fits5_1 hp) .nil⟩

end QED.FourLoop.QuenchedLoop.Num.Inner.W010122
end
