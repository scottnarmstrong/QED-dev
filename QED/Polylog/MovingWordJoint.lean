/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWord
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Words are jointly continuous in the end point and the letters

`mword_joint`: if every letter is either identically zero or continuous and positive in a parameter
`e`, then the word is continuous in `(e, x)` for `x > 0`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

variable {ι E : Type*} [TopologicalSpace E] {c : ι → E → ℝ}

/-- A common lower bound for the letters that are not zero. -/
theorem mword_joint_lower {w : List ι}
    (hw : ∀ i ∈ w, (∀ e, c i e = 0) ∨ Continuous (c i) ∧ ∀ e, 0 < c i e) (e₀ : E) :
    ∃ μ, 0 < μ ∧ μ ≤ 1 ∧ ∀ᶠ e in 𝓝 e₀, ∀ i ∈ w, c i e = 0 ∨ μ ≤ c i e := by
  induction w with
  | nil => exact ⟨1, one_pos, le_rfl, by simp⟩
  | cons a w ih =>
    obtain ⟨μ, h0, h1, h2⟩ := ih fun i hi => hw i (List.mem_cons_of_mem _ hi)
    rcases hw a List.mem_cons_self with h | ⟨hc, hp⟩
    · refine ⟨μ, h0, h1, h2.mono fun e he i hi => ?_⟩
      rcases List.mem_cons.1 hi with rfl | hi
      exacts [.inl (h e), he i hi]
    · refine ⟨min μ (c a e₀ / 2), lt_min h0 (half_pos (hp _)), (min_le_left _ _).trans h1, ?_⟩
      filter_upwards [h2, hc.continuousAt.eventually_const_lt (half_lt_self (hp e₀))]
        with e he h3 i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact .inr ((min_le_right _ _).trans h3.le)
      · exact (he i hi).imp_right (min_le_left _ _).trans

/-- **Joint continuity of a word.** -/
theorem mword_joint [FirstCountableTopology E] {w : List ι}
    (hw : ∀ i ∈ w, (∀ e, c i e = 0) ∨ Continuous (c i) ∧ ∀ e, 0 < c i e) (e₀ : E) {x₀ : ℝ}
    (hx : 0 < x₀) :
    ContinuousAt (fun p : E × ℝ => mword (w.map (c · p.1)) p.2) (e₀, x₀) := by
  induction w generalizing x₀ with
  | nil => simpa using continuousAt_const
  | cons a w ih =>
    have hw' := fun i hi => hw i (List.mem_cons_of_mem a hi)
    by_cases hz : ∀ i ∈ a :: w, ∀ e, c i e = 0
    · have h1 (p : E × ℝ) : mword ((a :: w).map (c · p.1)) p.2 =
          log p.2 ^ (w.length + 1) / ((w.length + 1).factorial : ℝ) := by
        rw [mword, mwordK_of_zeros fun r hr => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
          exact hz i hi _]
        simp
      simp only [h1]
      exact ((continuousAt_snd.log hx.ne').pow _).div_const _
    push Not at hz
    obtain ⟨i, hi, e₁, he₁⟩ := hz
    have hpos : ∀ e, 0 < c i e := ((hw i hi).resolve_left fun h => he₁ (h _)).2
    have hnz (e : E) : ¬MwordZeros 0 (c a e :: w.map (c · e)) := fun h =>
      (hpos e).ne' (h _ (List.mem_map.2 ⟨i, hi, rfl⟩ : c i e ∈ (a :: w).map (c · e)))
    have hnn (e : E) : ∀ r ∈ (a :: w).map (c · e), 0 ≤ r := fun r hr => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
      exact (hw j hj).elim (fun h => (h e).ge) fun h => (h.2 e).le
    set f : E → ℝ → ℝ := fun e t => (t + c a e)⁻¹ * mword (w.map (c · e)) t with hf
    have h2 : (fun p : E × ℝ => ∫ t, (Ioc 0 p.2).indicator (f p.1) t) =ᶠ[𝓝 (e₀, x₀)]
        fun p => mword ((a :: w).map (c · p.1)) p.2 := by
      filter_upwards [continuousAt_snd.eventually_const_lt hx] with p hp
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hp.le]
      exact (mwordK_cons (K := mwordKernel) (hnz p.1) p.2).symm
    refine ContinuousAt.congr ?_ h2
    obtain ⟨μ, hμ, hμ1, hl⟩ := mword_joint_lower hw e₀
    obtain ⟨C, hC, hb⟩ := mwordK_bound (α := ℝ) w.length (ε := 1 / 4) (by norm_num) le_rfl le_rfl
    refine tendsto_integral_filter_of_dominated_convergence
      ((Ioc 0 (x₀ + 1)).indicator fun t => C * μ ^ (-(2 * (1 / 4)) : ℝ) * t ^ (1 / 4 - 1 : ℝ))
      ?_ ?_ ?_ ?_
    · refine .of_forall fun p => ?_
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
      refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioc
      have h3 : 0 < t + c a p.1 := by
        have := hnn p.1 _ (List.mem_cons_self (a := c a p.1) (l := w.map (c · p.1)))
        linarith [ht.1]
      exact (((continuousAt_id.add continuousAt_const).inv₀ h3.ne').mul
        ((mword_continuousOn fun r hr => hnn p.1 r (List.mem_cons_of_mem _ hr)).continuousAt
          (Ioi_mem_nhds ht.1))).continuousWithinAt
    · filter_upwards [continuousAt_fst.eventually hl,
        continuousAt_snd.eventually_lt_const (lt_add_one x₀)] with p h3 h4
      refine .of_forall fun t => ?_
      by_cases ht : t ∈ Ioc 0 p.2
      · have ht' : t ∈ Ioc 0 (x₀ + 1) := ⟨ht.1, ht.2.trans h4.le⟩
        rw [indicator_of_mem ht, indicator_of_mem ht']
        have h5 : ∀ r ∈ c a p.1 :: w.map (c · p.1), r = 0 ∨ μ ≤ r := fun r hr => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (show r ∈ (a :: w).map (c · p.1) from hr)
          exact h3 j hj
        exact (hb mwordKernel 0 (w.map (c · p.1)) (by simp) μ t hμ hμ1 ht.1
          (mwordBdd_real hμ (fun r hr => h5 r (List.mem_cons_of_mem _ hr)) t)).2.2 _
          (mwordBdd_real hμ (fun r hr => h5 r (by simp_all)) t) (hnz p.1)
      · rw [indicator_of_notMem ht, norm_zero]
        exact indicator_nonneg (fun t ht => by have := ht.1; positivity) t
    · rw [integrable_indicator_iff measurableSet_Ioc]
      refine Integrable.const_mul ?_ _
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x₀ + 1)
        (r := (1 / 4 - 1 : ℝ)) (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 this
    · filter_upwards [Measure.ae_ne volume x₀] with t ht
      rcases le_or_gt t 0 with h0 | h0
      · have (p : E × ℝ) : (Ioc 0 p.2).indicator (f p.1) t = 0 :=
          indicator_of_notMem (fun h => h0.not_gt h.1) _
        simp only [this]
        rw [indicator_of_notMem fun h => h0.not_gt h.1]
        exact tendsto_const_nhds
      have hcf : Tendsto (fun p : E × ℝ => f p.1 t) (𝓝 (e₀, x₀)) (𝓝 (f e₀ t)) := by
        have h6 : ContinuousAt (fun p : E × ℝ => mword (w.map (c · p.1)) t) (e₀, x₀) :=
          ContinuousAt.comp (x := (e₀, x₀)) (f := fun p : E × ℝ => (p.1, t)) (ih hw' h0)
            (continuousAt_fst.prodMk continuousAt_const)
        have h7 : ContinuousAt (fun e => c a e) e₀ :=
          (hw a List.mem_cons_self).elim (fun h => by simpa only [h] using continuousAt_const)
            fun h => h.1.continuousAt
        have h8 : 0 < t + c a e₀ := by
          have := hnn e₀ _ (List.mem_cons_self (a := c a e₀) (l := w.map (c · e₀)))
          linarith
        have h9 : ContinuousAt (fun p : E × ℝ => c a p.1) (e₀, x₀) :=
          h7.comp (f := Prod.fst) continuousAt_fst
        exact ((continuousAt_const.add h9).inv₀ h8.ne').mul h6
      rcases lt_or_gt_of_ne ht with h | h
      · rw [indicator_of_mem (show t ∈ Ioc 0 x₀ from ⟨h0, h.le⟩)]
        refine hcf.congr' ?_
        filter_upwards [continuousAt_snd.eventually_const_lt h] with p hp
        rw [indicator_of_mem (show t ∈ Ioc 0 p.2 from ⟨h0, hp.le⟩)]
      · rw [indicator_of_notMem fun h' => h.not_ge h'.2]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [continuousAt_snd.eventually_lt_const h] with p hp
        rw [indicator_of_notMem fun h' => hp.not_ge h'.2]

end QED.Polylog

end
