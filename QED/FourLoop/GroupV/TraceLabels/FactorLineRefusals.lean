/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.ChargeRefusals
public import QED.FourLoop.GroupV.TraceLabels.FactorLines

/-! # Right and wrong registers for the lines of a factor

`okRunsC` compares the words of the last registers with the terms of a line. Wrong coefficients,
lines, terms and registers must be refused. The first theorems say that the terms of the lines of
charge vertices and of self-energies can be met by words of a run. -/

@[expose] public section

open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point
open QED.FourLoop.LineTrace (Point lineNos chargeTerms massTerms closed matchAll Term)

namespace QED.FourLoop.LineTrace.PackedSound.LineRefusals

/-! ### The terms of the lines -/

/-- All lines have the number 4. -/
def four : List (ℕ × ℤ) → ℕ := fun _ => 4
/-- The term as a word of a run: without the inverse lines. -/
def noLines (t : Term) : Term := ⟨t.c, [], t.q, t.w⟩
/-- The lines of the factor `x` have `n` external vertices, and their terms `f` can be met. -/
def met (x : ReadingFactor) (n : ℕ) (f : List Point → List Term) : Bool :=
  (factorWords x).all fun v =>
    let u := v.map toLinePoint
    decide (u.count .probe = n) && (f u).all (fun t => closed t.q t.w) &&
      matchAll (lineNos four u) ((f u).map noLines) (f u)

theorem charge_met : (ChargeRefusals.cases.all fun c =>
    met (.vertex false c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1) 1 (chargeTerms four 1)) = true := by
  decide +kernel
theorem charge_lines : (ChargeRefusals.cases.all fun c =>
    !(factorWords (.vertex false c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1)).isEmpty) = true := by
  decide +kernel
theorem mass_met : ([([0, 0], 0), ([0, 0], 2), ([0, 1, 0, 1], 1), ([0, 1, 1, 0], 0),
    ([0, 1, 0, 2, 1, 2], 0)].all fun c : List Photon × ℕ =>
      met (.mass c.1 c.2) 0 (massTerms four 1)) = true := by decide +kernel

/-! ### Registers of small programs -/

/-- A step with one instruction. -/
def step (i : PackedTest.Ins) (tl : PackedTest.LP) : PackedTest.LP :=
  .st 11 0 0 0 (.cons 1 0 i 0 .nil) .nil tl
/-- `n` lines with the momentum 0. -/
def lines : ℕ → PackedTest.LP
  | 0 => .nil
  | n + 1 => step (.vec .nil .nil) (lines n)
/-- The register `n + 1` gets the word with `n` lines. -/
def part (n : ℕ) : Part := ⟨1, lines n, [0], (0, n + 1), []⟩
/-- The term with `n` lines, the coefficient `c` and the inverse lines `d`. -/
def term (n : ℕ) (c : ℤ) (d : List ℕ) : Term := ⟨[[c]], d, [], List.replicate n (.line [])⟩

theorem word_right : okRunsC [4] [term 2 1 [4]] [part 2] [(3, [])] = true := by decide +kernel
/-- Another coefficient, another sign. -/
theorem word_coeff : okRunsC [4] [term 2 2 [4]] [part 2] [(3, [])] = false := by decide +kernel
theorem word_sign : okRunsC [4] [term 2 (-1) [4]] [part 2] [(3, [])] = false := by decide +kernel
/-- No inverse line, one too many, another one. -/
theorem base_none : okRunsC [] [term 2 1 [4]] [part 2] [(3, [])] = false := by decide +kernel
theorem base_more : okRunsC [4, 4] [term 2 1 [4]] [part 2] [(3, [])] = false := by decide +kernel
theorem base_other : okRunsC [5] [term 2 1 [4]] [part 2] [(3, [])] = false := by decide +kernel
/-- Another word, a term too many, no term. -/
theorem word_other : okRunsC [4] [term 1 1 [4]] [part 2] [(3, [])] = false := by decide +kernel
theorem terms_more : okRunsC [4] [term 2 1 [4], term 2 1 [4]] [part 2] [(3, [])] = false := by
  decide +kernel
theorem terms_none : okRunsC [4] [] [part 2] [(3, [])] = false := by decide +kernel
/-- A register that comes twice counts twice; two registers give two words. -/
theorem reg_twice : okRunsC [4] [term 2 1 [4]] [part 2] [(3, []), (3, [])] = false := by
  decide +kernel
theorem reg_double : okRunsC [4] [term 2 1 [4], term 2 1 [4]] [part 2] [(3, []), (3, [])] =
    true := by decide +kernel
theorem reg_two : okRunsC [4] [term 2 1 [4], term 1 1 [4]] [part 2, part 1] [(3, []), (2, [])] =
    true := by decide +kernel
/-- One of the two registers is left out. -/
theorem reg_left : okRunsC [4] [term 2 1 [4], term 1 1 [4]] [part 2, part 1] [(3, [])] = false := by
  decide +kernel
/-- A register that no part has, also behind a right one; no register. -/
theorem reg_unknown : okRunsC [4] [term 2 1 [4]] [part 2] [(5, [])] = false := by decide +kernel
theorem reg_behind : okRunsC [4] [term 2 1 [4]] [part 2] [(3, []), (5, [])] = false := by
  decide +kernel
theorem reg_none : okRunsC [4] [term 2 1 [4]] [part 2] [] = false := by decide +kernel
/-- At most 13 vectors. -/
theorem long_right : okRunsC [4] [term 13 1 [4]] [part 13] [(14, [])] = true := by decide +kernel
theorem long_wrong : okRunsC [4] [term 14 1 [4]] [part 14] [(15, [])] = false := by decide +kernel
/-- A register with an open index. -/
def opened : Part := ⟨1, step (.opn 1 .nil) .nil, [0], (0, 1), []⟩
theorem open_index : (wparts [opened] [(0, (.start, 0))]).map
    (fun S => (S.lookup 1).map fun x => x.1.o) = some (some [1]) := by decide +kernel
theorem open_wrong : okRunsC [4] [⟨[[1]], [4], [], [.idx 1]⟩] [opened] [(1, [])] = false := by
  decide +kernel

end QED.FourLoop.LineTrace.PackedSound.LineRefusals
