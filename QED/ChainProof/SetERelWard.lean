/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterRel
public import QED.ThreeLoopE.SetESelfEWard

/-!
# The Ward relations of the sharp two-loop blocks

`relWardA`, `relWardB`: the relations `RelWardA`, `RelWardB` of `SetELetterRel`, from the
certificates `crWard_value` and `rbWard_value` (total derivatives in the electron parameters).
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj

/-- A certificate value in the form of `vtxDamp`. -/
theorem vtxDamp_of_value {q : List (ℤ × ℤ)} {C : LetterCert} {k : ℤ} (h : VtxValue q C k)
    {d : ℝ} (h4 : 4 < d) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    vtxDamp q C.data d x y = k * vtxDamp q C.value d x y := by
  have e := (h x y (d / 2) hx hy (by linarith)).2
  simp only [vtxDamp, Complex.ofReal_re, vtxVal]
  rw [e]
  push_cast
  ring

/-- **`RelWardA`**: `V = -2 W` for the crossed block. -/
theorem relWardA : RelWardA := by
  intro d h4 _ x y hx hy
  exact_mod_cast vtxDamp_of_value crWard_value h4 hx hy

/-- **`RelWardB`**: `V = -4 W` for the rainbow block, `W` in the normalization of `rbW`. -/
theorem relWardB : RelWardB := by
  intro d h4 _ x y hx hy
  exact_mod_cast vtxDamp_of_value rbWard_value h4 hx hy

end QED.ChainProof.SetECrossMaj
