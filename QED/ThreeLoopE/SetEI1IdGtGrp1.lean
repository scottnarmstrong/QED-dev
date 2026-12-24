/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1IdGtFam
public import QED.ThreeLoopE.SetEI1IdGtGrp
import Mathlib.Tactic.FieldSimp

/-!
# The replaced group of the step in `s`, chart `gt`: the letters

`idGtN_eval`: replacement minus group is zero in the letters `idGtRatS`, from the family of the
table `idGtS`.
-/

public section

open Set QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE

variable {s g : ℝ}

/-- **Replacement minus group is zero** in the letters of the step in `s`. -/
theorem idGtN_eval {B : ℝ} (hs : s ∈ Ioo 0 B) (hg : 0 < g)
    (h : MwordFamily idGtS B 0 (fun i => (idGtRatS g i).val) (fun i => (idGtRatS g i).val')
      (idGtKerS g) fun i => (idGtRatG i).val g) :
    idGtN.eval (keyVal (fun v => mwordK (idGtKerS g) 0 (v.map Nat.pred) s) fun id =>
      mwordInf ((dec 5 (idGtA1.code id)).map fun i => (idGtRatS g i).val s)) = 0 := by
  have h0 := hs.1
  refine idGtN_eval_of h hs (by sl_unfold [idGtRatG]) (fun i hi => ?_) ?_
  · have h1 : i = 0 ∨ i = 1 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by
      simpa [grpConst, or_assoc] using hi
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [grpLim] <;>
      sl_unfold [idGtRatS, idGtRatG] <;> ring1
  · sl_unfold [idGtRatS]
    field_simp
    ring

end QED.ThreeLoopE
