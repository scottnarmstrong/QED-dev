/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrForm
public import QED.ThreeLoopE.SetEI1IdRows
public import QED.ThreeLoopE.SetEI1Pair2

/-!
# The term `T(10,12;2)` and its rows as formal sums

The term `T(10,12;2)` (`i1BValG2`) and its rows `i1IdRowD10122`, as formal sums of words in the
kernels `g2Root` with atoms in the letters `i1IdLim`. For every rational coefficient of the rows one
comparison, checked by the kernel (`g2_row45`, ...). The kernel `9` of `g2Tab` does not occur in the
rows: it cancels only in the sum over the words of the term.

Generated from the exact data of the term.
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordTable QED.Polylog.MwordSum

namespace QED.ThreeLoopE

/-- The kernels of `i1IdT` that occur, in the numbering of `g2Root`. -/
def g2Ker : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | 2 => 6
  | 3 => 11
  | 4 => 3
  | 5 => 2
  | 6 => 10
  | 7 => 7
  | 8 => 1
  | 9 => 8
  | 10 => 13
  | 11 => 14
  | 12 => 12
  | 20 => 5
  | _ => 0

/-- The kernels that occur. -/
def g2KerL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20]

/-- The limits `g2Lim` in the numbering of `i1IdLim`. -/
def g2LimI : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 22
  | 4 => 17
  | _ => 6

/-- The words with the first letter `x`. -/
def g2Hd : ℕ → List (List ℕ)
  | 0 => [[0], [0, 2], [0, 3], [0, 7], [0, 9]]
  | 1 => [[1], [1, 2], [1, 3]]
  | 2 => [[2], [2, 0], [2, 1], [2, 2], [2, 3], [2, 7]]
  | 3 => [[3], [3, 0], [3, 1], [3, 9]]
  | 6 => [[6, 2], [6, 3], [6, 7], [6, 9]]
  | 8 => [[8], [8, 7], [8, 9]]
  | _ => []

/-- The formal sum of a word of `g2V`. -/
def g2E (w : List ℕ) : MwordSum :=
  ren id g2LimI (if okWord g2Tab w then g2Tab.fib w.length w else fibSkip g2Tab 5 9 w)

/-- The formal sum of a word of `i1IdH`, in the kernels of `g2Root`. -/
def g2H (w : List ℕ) : MwordSum := ren g2Ker id (i1IdT.fib w.length w)

/-- The coefficients of the words as formal sums. -/
def g2KS : List ℕ → MwordSum
  | [] => mul (g2H [9]) (g2H [12]) ++ g2H [1, 12]
  | [0] => i1Neg (g2H [12])
  | [1] => i1Neg (g2H [12])
  | [2] => i1Neg (g2H [9])
  | [3] => g2H [9]
  | [8] => i1Neg (g2H [12])
  | [0, 2] => [([[]], [2])]
  | [0, 3] => [([[]], [-2])]
  | [0, 7] => [([[]], [-1])]
  | [1, 2] => [([[]], [1])]
  | [1, 3] => [([[]], [-1])]
  | [2, 0] => [([[]], [1])]
  | [2, 1] => [([[]], [1])]
  | [2, 2] => [([[]], [-1])]
  | [2, 3] => [([[]], [1])]
  | [2, 7] => [([[]], [1])]
  | [3, 0] => [([[]], [-1])]
  | [3, 1] => [([[]], [-1])]
  | [6, 2] => [([[]], [1])]
  | [6, 3] => [([[]], [-1])]
  | [6, 7] => [([[]], [-1])]
  | [8, 7] => [([[]], [1])]
  | [0, 9] => [([[]], [1])]
  | [3, 9] => [([[]], [-1])]
  | [6, 9] => [([[]], [1])]
  | [8, 9] => [([[]], [-1])]
  | _ => []

/-- The formal sum of the words with a further first letter `l`. -/
def g2A1 (l : ℕ) : MwordSum := i1Dot g2Words g2KS fun w => g2E (l :: w)

/-- The formal sum of the differences for the double pole, first letter `x`. -/
def g2B1 (x : ℕ) : MwordSum := i1Dot (g2Hd x) g2KS fun w => g2E w ++ i1Neg (g2E (4 :: w.tail))

/-- The words of the rows in letters without `u`. -/
def g2CW : List (List ℕ) := [[1], [23], [28], [31], [32], [36], [37], [0, 31], [0, 32], [0, 36],
  [0, 37], [1, 0], [1, 1], [1, 31], [1, 32], [1, 37], [23, 0], [23, 1], [23, 31], [23, 32], [23,
  37], [31, 0], [31, 1], [31, 31], [31, 32], [31, 37], [32, 0], [32, 1], [32, 37], [1, 0, 31], [1,
  0, 32], [1, 0, 37], [1, 1, 31], [1, 1, 32], [1, 31, 0], [1, 31, 1], [1, 31, 31], [1, 32, 0], [1,
  32, 1], [1, 32, 37], [23, 0, 31], [23, 0, 32], [23, 0, 37], [23, 1, 31], [23, 1, 32], [23, 31, 0],
  [23, 31, 1], [23, 31, 31], [23, 32, 0], [23, 32, 1], [23, 32, 37], [31, 0, 31], [31, 0, 32], [31,
  0, 37], [31, 1, 31], [31, 1, 32], [31, 31, 0], [31, 31, 1], [31, 31, 31], [31, 32, 0], [31, 32,
  1], [31, 32, 37]]

/-- The atom of a word in letters without `u`. -/
def g2At (w : List ℕ) : MwordSum := [([[], w.map fun i => (i1IdT.leadOf i).2], [1])]

/-- The formal sum of a product of a row. -/
def g2Row (I : Input) : MwordSum :=
  I.flatMap fun q => q.2.1.foldr (fun w S => mul (g2At w) S) [([q.2.2.map g2Ker], q.1)]

/-- Only the kernels of `g2KerL` occur in the row. -/
def g2Ok (I : Input) : Bool := I.all fun q => (q.2.2.all fun j => g2KerL.contains j) &&
  q.2.1.all fun w => g2CW.contains w

theorem g2_atoms : (g2CW.all fun w => equal (i1IdT.fib w.length w) (g2At w)) = true := by
  decide +kernel

/-- Row `6`, the double pole at the zero of `h + u (D + k)`. -/
def g2In49 : Input :=
  i1IdRowD10122_6_0 ++ i1IdRowD10122_6_1 ++ i1IdRowD10122_6_2 ++ i1IdRowD10122_6_3

/-- Row `1`. -/
def g2In46 : Input :=
  i1IdRowD10122_1_0 ++ i1IdRowD10122_1_1 ++ i1IdRowD10122_1_2 ++ i1IdRowD10122_1_3

/-- Row `7`. -/
def g2In50 : Input :=
  i1IdRowD10122_7_0 ++ i1IdRowD10122_7_1 ++ i1IdRowD10122_7_2 ++ i1IdRowD10122_7_3

theorem g2_row45 : (g2Ok i1IdRowD10122_0_0 &&
    equal (g2Row i1IdRowD10122_0_0) (g2B1 8)) = true := by
  decide +kernel

theorem g2_row49 : (g2Ok g2In49 &&
    equal (g2Row g2In49) (g2A1 5 ++ i1Neg (g2A1 4))) = true := by
  decide +kernel

theorem g2_row46 : (g2Ok g2In46 &&
    equal (g2Row g2In46) (g2Row g2In49 ++ i1Neg (g2B1 1))) = true := by
  decide +kernel

theorem g2_row50 : (g2Ok g2In50 &&
    equal (g2Row g2In50) (g2Row g2In49 ++ (g2A1 4 ++ i1Neg (g2A1 1)))) = true := by
  decide +kernel

theorem g2_row21 : (g2Ok i1IdRowD10122_2_0 &&
    equal (g2Row i1IdRowD10122_2_0) (g2KS [] ++ g2B1 0)) = true := by
  decide +kernel

theorem g2_row47 : (g2Ok i1IdRowD10122_3_0 &&
    equal (g2Row i1IdRowD10122_3_0) (g2B1 8)) = true := by
  decide +kernel

theorem g2_row48 : (g2Ok i1IdRowD10122_4_0 &&
    equal (g2Row i1IdRowD10122_4_0) (g2B1 3)) = true := by
  decide +kernel

theorem g2_row20 : (g2Ok i1IdRowD10122_5_0 &&
    equal (g2Row i1IdRowD10122_5_0) (g2B1 2)) = true := by
  decide +kernel

theorem g2_row51 : (g2Ok i1IdRowD10122_8_0 &&
    equal (g2Row i1IdRowD10122_8_0) (g2B1 6)) = true := by
  decide +kernel

end QED.ThreeLoopE
