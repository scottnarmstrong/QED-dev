/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordBivariate
public import QED.Polylog.MovingWordAnalytic
import Mathlib.Analysis.Analytic.Constructions

/-!
# Signs and analyticity of rational letters

If all letters of the data have numerators and denominators without negative coefficients
(`BiData.posOk`), then every letter is nonnegative for positive variables, and it is an analytic
letter (`AnLetter`) in each of the two variables.
-/

public section

open Filter Topology Set

namespace QED.Polylog

theorem IPoly.analyticAt (p : IPoly) (x : ℝ) : AnalyticAt ℝ (IPoly.ev p) x := by
  induction p with
  | nil => exact analyticAt_const
  | cons a p ih => exact analyticAt_const.add (analyticAt_id.mul ih)

theorem BPoly.analyticAt_left (p : BPoly) (y x : ℝ) :
    AnalyticAt ℝ (fun y => BPoly.ev p y x) y := by
  induction p with
  | nil => exact analyticAt_const
  | cons a p ih => exact analyticAt_const.add (analyticAt_id.mul ih)

theorem BPoly.analyticAt_right (p : BPoly) (y x : ℝ) :
    AnalyticAt ℝ (fun x => BPoly.ev p y x) x := by
  induction p with
  | nil => exact analyticAt_const
  | cons a p ih => exact (IPoly.analyticAt a x).add (analyticAt_const.mul ih)

namespace BiData

variable {D : BiData} {x y : ℝ}

/-- No letter has a negative coefficient, no denominator is `0`, and a numerator is `[]` or not
`0`. -/
@[expose] def posOk (D : BiData) : Bool :=
  D.lets.all fun a => (a.1.isEmpty || a.1.isPos) && a.2.isPos

theorem posOk_get (h : D.posOk = true) (i : ℕ) : (D.lets.getD i ([], [])).1 = [] ∨
    (D.lets.getD i ([], [])).1.isPos = true ∧ (D.lets.getD i ([], [])).2.isPos = true := by
  rw [List.getD_eq_getElem?_getD]
  cases e : D.lets[i]? with
  | none => exact .inl rfl
  | some a =>
    have := List.all_eq_true.1 h a (List.mem_of_getElem? e)
    rw [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at this
    exact this.1.imp id fun h => ⟨h, this.2⟩

/-- **Letters are nonnegative.** -/
theorem c_nonneg (h : D.posOk = true) (hx : 0 < x) (hy : 0 < y) (i : ℕ) : 0 ≤ D.c x i y := by
  rcases posOk_get h i with h | ⟨h1, h2⟩
  · rw [c, h, BPoly.ev, zero_div]
  · exact (div_pos (BPoly.ev_pos hx hy h1) (BPoly.ev_pos hx hy h2)).le

/-- **Letters are analytic letters** in the first variable. -/
theorem c_anLetter_left (h : D.posOk = true) (hx : 0 < x) (hy : 0 < y) (i : ℕ) :
    AnLetter (fun y => D.c x i y) y := by
  rcases posOk_get h i with h | ⟨h1, h2⟩
  · exact .inl (Eventually.of_forall fun y => by simp only [c, h, BPoly.ev, zero_div])
  · exact .inr ⟨(BPoly.analyticAt_left _ y x).fun_div (BPoly.analyticAt_left _ y x)
      (BPoly.ev_pos hx hy h2).ne', div_pos (BPoly.ev_pos hx hy h1) (BPoly.ev_pos hx hy h2)⟩

/-- **Letters are analytic letters** in the parameter. -/
theorem c_anLetter_right (h : D.posOk = true) (hx : 0 < x) (hy : 0 < y) (i : ℕ) :
    AnLetter (fun x => D.c x i y) x := by
  rcases posOk_get h i with h | ⟨h1, h2⟩
  · exact .inl (Eventually.of_forall fun x => by simp only [c, h, BPoly.ev, zero_div])
  · exact .inr ⟨(BPoly.analyticAt_right _ y x).fun_div (BPoly.analyticAt_right _ y x)
      (BPoly.ev_pos hx hy h2).ne', div_pos (BPoly.ev_pos hx hy h1) (BPoly.ev_pos hx hy h2)⟩

end BiData

end QED.Polylog

end
