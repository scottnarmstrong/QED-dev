/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossSum
public import QED.ThreeLoopE.SetEF3bRBound
public import QED.ThreeLoopE.SetEF3gRBound

/-!
# The terms of f3b and f3g in the finite sum

`termB` and `termG` are the terms of f3b (which stands for f3b and f3e) and f3g in `crossSum`, with
the densities of their data for Theorem R. `crossSum_bg_dom`: every density of the sum is dominated.

**Coefficients.** The first term of the data is four times the unsubtracted density
`bTerm .one false` or `fgTerm .one` (`SetEF3b.R.bare_eq`, `SetEF3g.R.bare_eq`). These densities have
the weights `1` (`1 / 2` each for f3b and f3e) and `1 / 2` in `crossB`; this gives `1 / 4` and
`1 / 8`. The other terms of the data are the letters in `famB` and `famG` (`SetEFamBG`). The
domination does not depend on the coefficients.
-/

@[expose] public section

open QED.ThreeLoopE

namespace QED.ChainProof.SetECrossMaj

/-- The term of f3b, which stands for f3b and f3e. -/
noncomputable def termB : ETerm 3 := ⟨4, fun _ => 1 / 4, SetEF3b.R.data.dens⟩

/-- The term of f3g. -/
noncomputable def termG : ETerm 3 := ⟨4, fun _ => 1 / 8, SetEF3g.R.data.dens⟩

section Terms

variable {c : ℂ → ℂ} (hc : ContinuousAt c 4)
include hc

/-- The data of f3b for Theorem R. -/
theorem dom_f3b : (⟨4, c, SetEF3b.R.data.dens⟩ : ETerm 3).Dom :=
  ETerm.dom_of_pMaj hc (by norm_num) (by norm_num) SetEF3b.R.data_le

/-- The data of f3g for Theorem R. -/
theorem dom_f3g : (⟨4, c, SetEF3g.R.data.dens⟩ : ETerm 3).Dom :=
  ETerm.dom_of_pMaj hc (by norm_num) (by norm_num) SetEF3g.R.data_le

end Terms

theorem termB_dom : termB.Dom := dom_f3b continuousAt_const

theorem termG_dom : termG.Dom := dom_f3g continuousAt_const

/-- **Every density of the finite sum is dominated.** -/
theorem crossSum_bg_dom : (crossSum termB termG).Dom := crossSum_dom termB_dom termG_dom

end QED.ChainProof.SetECrossMaj
