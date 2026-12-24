/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrForm
public import QED.ThreeLoopE.SetEI1IdRows
public import QED.ThreeLoopE.SetEI1Pair6

/-!
# The rows of `T(12,13;6)` as formal sums

For every rational coefficient of the rows `i1IdRowD12136` the row is a sum of words of `g6Tab`
with the coefficients `g6KS` (`g6_row17`, ...), checked by the kernel. The kernels of the roots
with `m` occur in single words, but not in these sums. The comparison is up to four constants
(`g6CR`): the words `[1]` and `[1, 1]` vanish, and two logarithms are the negatives of two others.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.MwordTable QED.Polylog.MwordSum

namespace QED.ThreeLoopE

section Reduce

/-- Replace every constant `a` of a sum of words by `(f a).1` times the constants `(f a).2`. -/
def i1Red (f : List ℕ → ℤ × List (List ℕ)) (S : MwordSum) : MwordSum :=
  S.map fun p =>
    let q := p.1.tail.foldr (fun a t => ((f a).1 * t.1, (f a).2.foldr insAtom t.2)) (1, [])
    (p.1.headD [] :: q.2, p.2.map (q.1 * ·))

variable {f : List ℕ → ℤ × List (List ℕ)} {Λ : ℕ → ℝ} {Y : List ℕ → ℝ}

/-- The replacement does not change the value if it is correct for every constant. -/
theorem i1Red_value (hf : ∀ a, mwordInf (a.map Λ) =
    (f a).1 * ((f a).2.map fun b => mwordInf (b.map Λ)).prod) (S : MwordSum) :
    value 0 Λ Y (i1Red f S) = value 0 Λ Y S := by
  have hp (n : ℤ) (c : List ℤ) : poly 0 (c.map (n * ·)) = n * poly 0 c := by
    cases c <;> simp [poly]
  have hi (F : List ℕ → ℝ) (l t : List (List ℕ)) :
      ((l.foldr insAtom t).map F).prod = (l.map F).prod * (t.map F).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons, insAtom_prod, ih, List.map_cons, List.prod_cons, mul_assoc]
  have ha (l : List (List ℕ)) :
      ((l.foldr (fun a t => ((f a).1 * t.1, (f a).2.foldr insAtom t.2)) ((1 : ℤ), [])).1 : ℝ) *
        ((l.foldr (fun a t => ((f a).1 * t.1, (f a).2.foldr insAtom t.2)) ((1 : ℤ), [])).2.map
          fun b => mwordInf (b.map Λ)).prod = (l.map fun b => mwordInf (b.map Λ)).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons, List.map_cons, List.prod_cons, ← ih, hf a, hi]
      push_cast; ring
  rw [value, value, i1Red, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  simp only [Function.comp_apply, keyValue, List.headD_cons, List.tail_cons, hp, ← ha p.1.tail]
  ring

end Reduce

/-- The kernels of `i1IdT` that occur, in the numbering of `g6Root`. -/
def g6Ker : ℕ → ℕ
  | 1 => 4
  | 2 => 5
  | 3 => 12
  | 4 => 2
  | 6 => 10
  | 7 => 6
  | 8 => 1
  | 9 => 3
  | 13 => 9
  | 14 => 11
  | 15 => 7
  | 16 => 8
  | _ => 0

/-- The kernels that occur. -/
def g6KerL : List ℕ := [0, 1, 2, 3, 4, 6, 7, 8, 9, 13, 14, 15, 16]

/-- The limits `g6Lim` in the numbering of `i1IdLim`. -/
def g6LimI : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 17
  | 3 => 3
  | 4 => 12
  | _ => 2

/-- The words with the first letter `x`. -/
def g6Hd : ℕ → List (List ℕ)
  | 0 => [[0], [0, 4], [0, 5], [0, 7]]
  | 1 => [[1], [1, 4], [1, 5]]
  | 4 => [[4], [4, 0], [4, 1], [4, 7]]
  | 5 => [[5], [5, 0], [5, 1], [5, 7]]
  | 6 => [[6], [6, 4], [6, 7]]
  | _ => []

/-- The constants that vanish or are the negative of another one. -/
def g6CR : List ℕ → ℤ × List (List ℕ)
  | [1] => (0, [])
  | [1, 1] => (0, [])
  | [11] => (-1, [[13]])
  | [18] => (-1, [[3]])
  | a => (1, [a])

/-- The formal sum of a word of `g6V`. -/
def g6E (w : List ℕ) : MwordSum :=
  ren id g6LimI (if okWord g6Tab w then g6Tab.fib w.length w else fibSkip g6Tab 3 7 w)

/-- The formal sum of a word of `i1IdH`, in the kernels of `g6Root`. -/
def g6H (w : List ℕ) : MwordSum := ren g6Ker id (i1IdT.fib w.length w)

/-- The coefficients of the words as formal sums. -/
def g6KS : List ℕ → MwordSum
  | [] => i1Neg (mul (g6H [4]) (g6H [13])) ++ i1Neg (g6H [1, 13])
  | [0] => g6H [13]
  | [1] => g6H [13] ++ g6H [13]
  | [4] => g6H [4]
  | [5] => i1Neg (g6H [4])
  | [6] => g6H [13]
  | [0, 4] => [([[]], [-1])]
  | [0, 5] => [([[]], [2])]
  | [1, 4] => [([[]], [-2])]
  | [1, 5] => [([[]], [2])]
  | [4, 0] => [([[]], [-1])]
  | [4, 1] => [([[]], [-2])]
  | [5, 0] => [([[]], [1])]
  | [5, 1] => [([[]], [2])]
  | [6, 4] => [([[]], [-1])]
  | [0, 7] => [([[]], [-1])]
  | [4, 7] => [([[]], [-1])]
  | [5, 7] => [([[]], [1])]
  | [6, 7] => [([[]], [1])]
  | _ => []

/-- The formal sum of the words with a further first letter `l`. -/
def g6A1 (l : ℕ) : MwordSum := i1Dot g6Words g6KS fun w => g6E (l :: w)

/-- The formal sum of the differences for the double pole, first letter `x`. -/
def g6B1 (x : ℕ) : MwordSum := i1Dot (g6Hd x) g6KS fun w => g6E w ++ i1Neg (g6E (2 :: w.tail))

/-- The words of the rows in letters without `u`. -/
def g6CW : List (List ℕ) := [[23], [24], [26], [38], [40], [41], [0, 31], [0, 39], [0, 40], [0,
    41], [1, 0], [1, 31], [1, 40], [1, 41], [23, 0], [23, 1], [23, 31], [23, 40], [23, 41], [31,
    0], [31, 1], [31, 31], [31, 40], [31, 41], [40, 0], [40, 1], [40, 41], [1, 0, 31], [1, 0, 40],
    [1, 0, 41], [1, 1, 31], [1, 1, 40], [1, 31, 0], [1, 31, 1], [1, 31, 31], [1, 40, 0], [1, 40,
    1], [1, 40, 41], [23, 0, 31], [23, 0, 40], [23, 0, 41], [23, 1, 31], [23, 1, 40], [23, 31, 0],
    [23, 31, 1], [23, 31, 31], [23, 40, 0], [23, 40, 1], [23, 40, 41], [31, 0, 31], [31, 0, 40],
    [31, 0, 41], [31, 1, 31], [31, 1, 40], [31, 31, 0], [31, 31, 1], [31, 31, 31], [31, 40, 0],
    [31, 40, 1], [31, 40, 41]]

/-- The atom of a word in letters without `u`. -/
def g6At (w : List ℕ) : MwordSum := [([[], w.map fun i => (i1IdT.leadOf i).2], [1])]

/-- The formal sum of a product of a row. -/
def g6Row (I : Input) : MwordSum :=
  I.flatMap fun q => q.2.1.foldr (fun w S => mul (g6At w) S) [([q.2.2.map g6Ker], q.1)]

/-- Only the kernels of `g6KerL` occur in the row. -/
def g6Ok (I : Input) : Bool := I.all fun q => (q.2.2.all fun j => g6KerL.contains j) &&
  q.2.1.all fun w => g6CW.contains w

/-- The row is the sum `S`, up to the constants `g6CR`. -/
def g6Chk (I : Input) (S : MwordSum) : Bool :=
  g6Ok I && equal (i1Red g6CR (g6Row I)) (i1Red g6CR S)

theorem g6_atoms : (g6CW.all fun w => equal (i1IdT.fib w.length w) (g6At w)) = true := by
  decide +kernel

theorem g6_row39 : g6Chk (i1IdRowD12136_0_0) (g6B1 4) = true := by
  decide +kernel

theorem g6_row45 : g6Chk (i1IdRowD12136_1_0) (g6B1 6) = true := by
  decide +kernel

theorem g6_row58 : g6Chk (i1IdRowD12136_2_0) (g6B1 5) = true := by
  decide +kernel

theorem g6_row21 : g6Chk (i1IdRowD12136_4_0) (g6KS [] ++ g6B1 0) = true := by
  decide +kernel

theorem g6_row49 : g6Chk (i1IdRowD12136_7_0 ++ i1IdRowD12136_7_1 ++ i1IdRowD12136_7_2 ++
    i1IdRowD12136_7_3 ++ i1IdRowD12136_7_4) (g6A1 3 ++ i1Neg (g6A1 2)) = true := by
  decide +kernel

theorem g6_row50 : g6Chk (i1IdRowD12136_8_0 ++ i1IdRowD12136_8_1 ++ i1IdRowD12136_8_2 ++
    i1IdRowD12136_8_3 ++ i1IdRowD12136_8_4) (i1Neg (g6A1 1) ++ g6A1 3) = true := by
  decide +kernel

theorem g6_row46 : g6Chk (i1IdRowD12136_3_0 ++ i1IdRowD12136_3_1 ++ i1IdRowD12136_3_2 ++
    i1IdRowD12136_3_3 ++ i1IdRowD12136_3_4) (g6Row (i1IdRowD12136_7_0 ++ i1IdRowD12136_7_1 ++
    i1IdRowD12136_7_2 ++ i1IdRowD12136_7_3 ++ i1IdRowD12136_7_4) ++ i1Neg (g6B1 1)) = true := by
  decide +kernel

variable {h D k m u : ℝ}

/-- The replacement of the constants is correct. -/
theorem g6CR_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (a : List ℕ) :
    mwordInf (a.map (i1IdLim h D k)) =
      (g6CR a).1 * ((g6CR a).2.map fun b => mwordInf (b.map (i1IdLim h D k))).prod := by
  have hS : 0 < h + D + k := by linarith
  have q : 0 < h * D + 2 * h * k + D ^ 2 + D * k := by
    have : h * D + 2 * h * k + D ^ 2 + D * k = (h + D) * (D + k) + h * k := by ring
    rw [this]; positivity
  unfold g6CR
  split
  · simp [i1IdLim, mwordInf_c1]
  · simp [i1IdLim, mwordInf_c11]
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, i1IdLim]
    rw [mwordInf_singleton (by positivity), mwordInf_singleton (by positivity), ← inv_div, log_inv]
    push_cast; ring
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, i1IdLim]
    rw [mwordInf_singleton (by positivity), mwordInf_singleton (by positivity), ← inv_div, log_inv]
    push_cast; ring
  · simp

end QED.ThreeLoopE
