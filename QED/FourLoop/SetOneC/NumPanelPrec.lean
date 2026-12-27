/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Nat.Notation

/-!
# Group I(c), decimals: the precision of the regular panels

The files `NumPanel1` to `NumPanel5` contain polynomials with coefficients in units of
`2 ^ (-prec)`, packed with `width` binary digits for each coefficient.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Num.Panel

/-- The number of binary places of the approximate solutions on the regular panels. -/
abbrev prec : ℕ := 240

/-- The number of binary digits of one coefficient of these solutions. -/
abbrev width : ℕ := prec + 5

end QED.FourLoop.DressedLoop.Num.Panel

end
