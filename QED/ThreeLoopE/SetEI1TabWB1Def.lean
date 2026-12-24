/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordRoots
public import QED.ThreeLoopE.SetEI1TabWB2

/-!
# The table `WB1`: letters and evaluation

The output of the `t` step of side B is a sum over poles in `u`, with rational coefficients in
`(s, g)`, of sums of words in `u`, `s` and `g`, in the charts `gt` (`q < p`) and `lt` (`p < q`).
The words in `u` have letters that are rational in `(s, g)`; some are negative, that is, the word
has a positive root, and then it is continued through its roots by `mwordGlues`. This file has the
letters, the positive roots and the evaluation of a list of terms.
-/

@[expose] public section

open Real QED.Polylog

namespace QED.ThreeLoopE

/-- A term: coefficient, number of the constant (`i1WB2Const`), words in `u`, `s` and `g`. -/
abbrev I1B1Term := ℤ × ℕ × List ℕ × List ℕ × List ℕ

/-- Value of a list of terms at `(u, s, g)`. The words in `u` have the letters `U` and are glued at
the roots `Z`; the words in `s` and `g` have the letters `S` and `G`. -/
noncomputable def i1B1Sum (Z : Finset ℝ) (U S G : ℕ → ℝ) (T : List I1B1Term) (u s g : ℝ) : ℝ :=
  (T.map fun c => (c.1 : ℝ) * i1WB2Const c.2.1 *
    mwordGlues 0 (Z.sort (· ≤ ·)) (c.2.2.1.map U) u * mword (c.2.2.2.1.map S) s *
      mword (c.2.2.2.2.map G) g).sum

/-- The letters of the words in `u`, chart `gt`. -/
noncomputable def i1BUGt (s g : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => (s * g ^ 2 + 2 * s * g + s + 2 * g + 1) / g ^ 2
  | 4 => -(g ^ 2 * s / (s * g ^ 2 + 2 * s * g + s + 2 * g + 1))
  | 5 => -((s * g ^ 2 + 2 * s * g + s + 2 * g + 1) / (g ^ 2 * s))
  | 6 => (g + 1) ^ 2 * (s + 1) / g ^ 2
  | 7 => (2 * s * g ^ 2 + 2 * s * g + s + g ^ 2 + 2 * g + 1) / g ^ 2
  | 8 => -((s * g ^ 2 + s * g + s + g + 1) / (g * (s * g + s + 1)))
  | 9 => -(s * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1) / g ^ 2)
  | 10 => (3 * s * g ^ 2 + 3 * s * g + s + 2 * g ^ 2 + 3 * g + 1) / (g * (s * g + s + 2 * g + 1))
  | 11 => (s * g ^ 2 + 2 * s * g + s + 2 * g + 1) / ((g + 1) ^ 2 * (s + 1))
  | 12 => (g + 1) ^ 2 * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1) / (g ^ 2 * (2 * g + 1))
  | 13 => s * (s * g ^ 2 + 2 * s * g + s + 2 * g + 1) / ((s * g + s + 1) * (s * g + s + 2 * g + 1))
  | _ => s

/-- The positive roots of the letters `i1BUGt`. -/
noncomputable def i1BZGt (s g : ℝ) : Finset ℝ :=
  {-i1BUGt s g 2, -i1BUGt s g 4, -i1BUGt s g 5, -i1BUGt s g 8, -i1BUGt s g 9}

/-- The letters of the words in `s`, chart `gt`. -/
noncomputable def i1BSGt (g : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1 / (g + 1)
  | 3 => (2 * g + 1) / (g + 1)
  | 4 => (g + 1) / (g ^ 2 + g + 1)
  | 5 => (2 * g + 1) / (g + 1) ^ 2
  | 6 => (2 * g + 1) / (2 * g ^ 2 + 2 * g + 1)
  | 7 => (g + 1) ^ 2 / (2 * g ^ 2 + 2 * g + 1)
  | _ => (g + 1) * (2 * g + 1) / (3 * g ^ 2 + 3 * g + 1)

/-- The letters of the words in `g`, chart `gt`. -/
noncomputable def i1BGGt : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | _ => 1 / 2

/-- The letters of the words in `u`, chart `lt`. -/
noncomputable def i1BULt (s g : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => g ^ 2 * s / (g + 1) ^ 2
  | 4 => g ^ 2 * s / (s * g ^ 2 + g ^ 2 + 2 * g + 1)
  | 5 => -(g ^ 4 * s / ((g + 1) ^ 2 * (2 * g + 1)))
  | 6 => -(s * (s * g ^ 2 + 2 * g + 1) / (g + 1) ^ 2)
  | 7 => (s * g ^ 2 + g ^ 2 + 2 * g + 1) / (g + 1) ^ 2
  | 8 => -(g ^ 4 * s / ((g + 1) ^ 2 * (s * g ^ 2 + 2 * g + 1)))
  | 9 => -((g + 1) ^ 2 * (s * g ^ 2 + 2 * g + 1) / (g ^ 4 * s))
  | 10 => (2 * s * g ^ 4 + 2 * s * g ^ 3 + s * g ^ 2 + g ^ 4 + 4 * g ^ 3 + 6 * g ^ 2 + 4 * g + 1) /
      (g ^ 2 * (g + 1) ^ 2)
  | 11 => -((s * g ^ 4 + s * g ^ 3 + s * g ^ 2 + g ^ 3 + 3 * g ^ 2 + 3 * g + 1) / (g * (g + 1) * (s
      * g ^ 2 + g + 1)))
  | 12 => g ^ 2 * s * (s * g ^ 2 + 2 * g + 1) / ((s * g ^ 2 + g + 1) * (s * g ^ 2 + 2 * g ^ 2 + 3 *
      g + 1))
  | 13 => (3 * s * g ^ 4 + 3 * s * g ^ 3 + s * g ^ 2 + 2 * g ^ 4 + 7 * g ^ 3 + 9 * g ^ 2 + 5 * g +
      1) / (g * (g + 1) * (s * g ^ 2 + 2 * g ^ 2 + 3 * g + 1))
  | _ => (s * g ^ 2 + 2 * g + 1) / g ^ 2

/-- The positive roots of the letters `i1BULt`. -/
noncomputable def i1BZLt (s g : ℝ) : Finset ℝ :=
  {-i1BULt s g 2, -i1BULt s g 5, -i1BULt s g 6, -i1BULt s g 8, -i1BULt s g 9, -i1BULt s g 11}

/-- The letters of the words in `s`, chart `lt`. -/
noncomputable def i1BSLt (g : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (g + 1) / g ^ 2
  | 2 => (2 * g + 1) / g ^ 2
  | 3 => (g + 1) ^ 2 / g ^ 2
  | 4 => (g + 1) * (2 * g + 1) / g ^ 2
  | 5 => (g + 1) ^ 3 / (g ^ 2 * (g ^ 2 + g + 1))
  | 6 => (g + 1) ^ 2 * (2 * g + 1) / (g ^ 2 * (2 * g ^ 2 + 2 * g + 1))
  | 7 => (g + 1) ^ 4 / (g ^ 2 * (2 * g ^ 2 + 2 * g + 1))
  | _ => (g + 1) ^ 3 * (2 * g + 1) / (g ^ 2 * (3 * g ^ 2 + 3 * g + 1))

/-- The letters of the words in `g`, chart `lt`. -/
noncomputable def i1BGLt : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | _ => 1 / 2

end QED.ThreeLoopE

end
