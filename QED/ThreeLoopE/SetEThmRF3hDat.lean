/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRF3hSrc
import Mathlib.Tactic.Eval
public meta import QED.ThreeLoopE.SetEThmRF3hSrc

/-!
# The data of f3h for Theorem R

`data` is the literal rebuilt from `SetEThmRF3hSrc` at elaboration. The rebuilding is not trusted:
everything that is used about `data` is checked by the kernel on the literal.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3h.R

/-- The density of f3h: 23 polynomials, 15 atoms, 9 terms with 3,145 numerator monomials. -/
noncomputable def data : ThmR.Data := eval% dataD

end QED.ThreeLoopE.SetEF3h.R
