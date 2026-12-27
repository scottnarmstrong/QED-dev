/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordListSound

/-!
# A cheaper check of the terms at rest

`restOK_of_fast`: the variables of the polynomial of the scalar products need not be checked for
each term, they are known from `Cod.wick_low`.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.WordData

open Sparse

variable (W : WordData)

/-- The checks of a term at rest without its scalar products. -/
def termFast (t : List ℕ × List ℕ × Sparse) : Bool :=
  decide (t.1.length = W.loop.lines.length) && ((W.restDen t.1).all fun k => decide (1 ≤ k)) &&
    decide ((W.rest.pairs t.2.1).length ≤ 4) &&
    decide (t.2.1.length = W.rest.dots.length) &&
    t.2.2.all fun m => m.2.all fun i => decide (i = 10)

variable {W}

theorem restOK_of_fast (hL : W.rest.loops ≤ 3) (h : W.linesOK = true)
    (h0 : W.H₀.all W.termFast = true) (h1 : W.H₁.all W.termFast = true) : W.restOK = true := by
  have key {t : List ℕ × List ℕ × Sparse} (ht : W.termFast t = true) : W.termOK t = true := by
    rw [termOK, Bool.and_eq_true]
    refine ⟨ht, List.all_eq_true.2 fun m hm => List.all_eq_true.2 fun i hi => ?_⟩
    exact decide_eq_true (Cod.wick_low hL _ m hm i hi)
  simp only [restOK, Bool.and_eq_true, List.all_eq_true] at h0 h1 ⊢
  exact ⟨⟨h, fun t ht => key (h0 t ht)⟩, fun t ht => key (h1 t ht)⟩

end QED.FourLoop.QuenchedLoop.Num.WordData
end
