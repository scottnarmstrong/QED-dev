/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.Basic
public import QED.Polylog.MovingWord

/-!
# The table `WB2`: letters and evaluation

The output of the `u` step of side B is a sum of rational prefactors times products of a word in
`s` and a word in `g`, in the charts `gt` (`q < p`) and `lt` (`p < q`). This file has the letters
and the evaluation of a list of terms.
-/

@[expose] public section

open Real QED.Polylog

namespace QED.ThreeLoopE

/-- A term: numerator, denominator, constant, word in `s`, word in `g`. -/
abbrev I1TabTerm := ℤ × ℕ × ℕ × List ℕ × List ℕ

/-- The constants `1, ζ(2), ζ(3), ζ(2)²`. -/
noncomputable def i1WB2Const : ℕ → ℝ
  | 0 => 1
  | 1 => π ^ 2 / 6
  | 2 => zeta3
  | _ => (π ^ 2 / 6) ^ 2

/-- Value of a list of terms, with letters `S` for the words in `s` and `G` for those in `g`. -/
noncomputable def i1TabSum (S G : ℕ → ℝ) (T : List I1TabTerm) (s g : ℝ) : ℝ :=
  (T.map fun c => (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 * mword (c.2.2.2.1.map S) s *
    mword (c.2.2.2.2.map G) g).sum

/-- The letters of the words in `s`, chart `gt`. -/
noncomputable def i1WB2SGt (g : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (2 * g + 1) / (g + 1) ^ 2
  | 3 => (g + 1) ^ 2 / (2 * g ^ 2 + 2 * g + 1)
  | 4 => 1 / (g + 1)
  | 5 => (2 * g + 1) / (g + 1)
  | 6 => (2 * g + 1) / (2 * g ^ 2 + 2 * g + 1)
  | 7 => (g + 1) / (g ^ 2 + g + 1)
  | _ => (g + 1) * (2 * g + 1) / (3 * g ^ 2 + 3 * g + 1)

/-- The letters of the words in `g`, chart `gt`. -/
noncomputable def i1WB2GGt : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | _ => 1 / 2

/-- The letters of the words in `s`, chart `lt`. -/
noncomputable def i1WB2SLt (g : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (2 * g + 1) / g ^ 2
  | 2 => (g + 1) ^ 2 / g ^ 2
  | 3 => (g + 1) / g ^ 2
  | 4 => (g + 1) * (2 * g + 1) / g ^ 2
  | 5 => (g + 1) ^ 4 / (g ^ 2 * (2 * g ^ 2 + 2 * g + 1))
  | 6 => (g + 1) ^ 2 * (2 * g + 1) / (g ^ 2 * (2 * g ^ 2 + 2 * g + 1))
  | 7 => (g + 1) ^ 3 / (g ^ 2 * (g ^ 2 + g + 1))
  | _ => (g + 1) ^ 3 * (2 * g + 1) / (g ^ 2 * (3 * g ^ 2 + 3 * g + 1))

/-- The letters of the words in `g`, chart `lt`. -/
noncomputable def i1WB2GLt : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | _ => 1

end QED.ThreeLoopE

end
