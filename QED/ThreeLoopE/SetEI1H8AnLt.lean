/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8ValueLt

/-!
# Analyticity in each variable for the table `WB2`, chart `lt`

* `tabSum_an_s`, `tabSum_an_g`: a sum of the table is analytic in `s` and in `g` at a point where
  the letters are analytic and positive, or zero.
* `anSep_wb2Lt`: `i1WB2Lt` is analytic in `s` and in `g` separately on the quadrant.
-/

@[expose] public section

open Set Filter Topology QED.Polylog

namespace QED.ThreeLoopE.H8

theorem AnSep.add {F G : ℝ → ℝ → ℝ} (hF : AnSep F) (hG : AnSep G) :
    AnSep fun s g => F s g + G s g :=
  ⟨fun s hs g hg => (hF.1 s hs g hg).add (hG.1 s hs g hg),
    fun s hs g hg => (hF.2 s hs g hg).add (hG.2 s hs g hg)⟩

theorem AnSep.mul {F G : ℝ → ℝ → ℝ} (hF : AnSep F) (hG : AnSep G) :
    AnSep fun s g => F s g * G s g :=
  ⟨fun s hs g hg => (hF.1 s hs g hg).mul (hG.1 s hs g hg),
    fun s hs g hg => (hF.2 s hs g hg).mul (hG.2 s hs g hg)⟩

/-- A finite sum over a list. -/
theorem an_listSum {α : Type*} {l : List α} {f : α → ℝ → ℝ} {y : ℝ}
    (h : ∀ a ∈ l, AnalyticAt ℝ (f a) y) : AnalyticAt ℝ (fun y => (l.map fun a => f a y).sum) y := by
  induction l with
  | nil => exact analyticAt_const
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **A sum of the table is analytic in each variable**, if the letters in `s` are analytic and
positive, or zero, and those in `g` are nonnegative. -/
theorem anSep_tabSum {S : ℝ → ℕ → ℝ} {G : ℕ → ℝ} (hS : ∀ g > 0, ∀ a, AnLetter (S · a) g)
    (hG : ∀ a, 0 ≤ G a) (T : List I1TabTerm) : AnSep fun s g => i1TabSum (S g) G T s g := by
  have hw (G : ℕ → ℝ) (hG : ∀ a, 0 ≤ G a) (w : List ℕ) (t : ℝ) (ht : 0 < t) :
      AnalyticAt ℝ (mword (w.map G)) t :=
    mword_analyticAt (fun r hr => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr; exact hG a) ht
  constructor <;> intro s hs g hg <;> refine an_listSum fun c _ => ?_
  · exact (analyticAt_const.mul (hw (S g) (fun a => (hS g hg a).nonneg.self_of_nhds) _ s hs)).mul
      analyticAt_const
  · refine (analyticAt_const.mul ?_).mul (hw G hG _ g hg)
    have h := mword_param_analyticAt (L := c.2.2.2.1.map fun a g => S g a) (t := fun _ => s)
      (fun f hf => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf; exact hS g hg a) analyticAt_const hs
    simpa only [List.map_map, Function.comp_def] using h

/-- The letters in `s` of the table are analytic in `g`. -/
theorem anLetter_wb2SLt {g : ℝ} (hg : 0 < g) (a : ℕ) : AnLetter (i1WB2SLt · a) g := by
  match a with
  | 0 => exact .inl (.of_forall fun _ => rfl)
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | n + 8 =>
    refine .inr ⟨?_, by simp only [i1WB2SLt]; positivity⟩
    simp only [i1WB2SLt]
    fun_prop (disch := positivity)

theorem wb2GLt_nonneg (a : ℕ) : 0 ≤ i1WB2GLt a := by
  match a with
  | 0 => exact le_rfl
  | 1 | n + 2 => simp only [i1WB2GLt]; norm_num

/-- **The table `WB2` in the chart `lt` is analytic in each variable.** -/
theorem anSep_wb2Lt : AnSep i1WB2Lt := by
  have h := anSep_tabSum (fun g hg => anLetter_wb2SLt hg) wb2GLt_nonneg
  unfold i1WB2Lt
  refine ((((AnSep.mul ?_ (h _)).add (.mul ?_ (h _))).add (.mul ?_ (h _))).add
    (.mul ?_ (h _))).add (.mul ?_ (h _))
  all_goals constructor <;> intro s hs g hg <;> fun_prop (disch := positivity)

end QED.ThreeLoopE.H8

end
