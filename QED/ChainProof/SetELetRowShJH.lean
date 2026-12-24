/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetRowSh
public import QED.ChainProof.SetELetF3jA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sharp rows of the self-energy block, f2b

The parts of the letters of f3j and f3h with the sharp one-loop function `expSh` in terms of `shK`
and the part `V₀b` of the two-loop form factor.

* `F3j.row_sharp`: the second summand of the letter `A` of f3j is `1 / 2` of `shK V₀b`.
* `F3h.row_sharp`: the value of the term `2` of f3h, and of its mirror, is `3 / 4` of `shK V₀b`;
  `F3h.row_sharp₂`: both together are `3 / 2` of it.
* `rowV₀_add`: the two parts are the form factor.
-/

@[expose] public section

open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.SetECert

namespace QED.ChainProof.SetECrossMaj

/-- The part of the two-loop form factor from f2b. -/
noncomputable def rowV₀b : ℂ → ℝ → ℝ → ℂ := ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem)

/-- The two parts are the two-loop form factor. -/
theorem rowV₀_add (d : ℂ) (x y : ℝ) : rowV₀a d x y + rowV₀b d x y = ctV0Two d x y := rfl

/-- **The sharp row of f3j**: `1 / 2` of `shK V₀b`. -/
theorem F3j.row_sharp {d : ℝ} (h4 : 4 < d) (h5 : d < 5) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    lsum [.two (fun d => 16 * (d - 1) * (d - 2) ^ 2 / d) (cx expSh) F3j.a2bBare] d a =
      lsum [.two (fun _ => 1 / 2) shK rowV₀b] d a := by
  have h2 := relBareB d h4 h5 (a 1) (a 2) (ha 1) (ha 2)
  simp only [lsum, LVal.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rowV₀b, h2,
    shK, cx_expSh d (a 0) (ha 0), projP]
  ring

/-- **The sharp row of f3h**, for one of the two photons: `3 / 4` of `shK V₀b`. -/
theorem F3h.row_sharp {d : ℝ} {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    lsum [.two (fun d => 12 * (d - 2) / d) (cx expSh) (ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem))]
      d a = lsum [.two (fun _ => 3 / 4) shK rowV₀b] d a := by
  simp only [lsum, LVal.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rowV₀b,
    shK, cx_expSh d (a 0) (ha 0)]
  ring

/-- **The sharp row of f3h**, the terms `2` and `4` together: `3 / 2` of `shK V₀b`. -/
theorem F3h.row_sharp₂ {d : ℝ} {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) :
    lsum [.two (fun d => 12 * (d - 2) / d) (cx expSh) (ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem)),
      .two (fun d => 12 * (d - 2) / d) (cx expSh) (ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem))]
      d a = lsum [.two (fun _ => 3 / 2) shK rowV₀b] d a := by
  have h := F3h.row_sharp (d := d) ha
  simp only [lsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LVal.val] at h ⊢
  linear_combination 2 * h

end QED.ChainProof.SetECrossMaj
