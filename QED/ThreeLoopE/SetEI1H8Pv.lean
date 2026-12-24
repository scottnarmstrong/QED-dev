/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVGlueFP
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Principal values from a primitive with several exceptional points

`h8_pv`: the principal value at `a` of a finite part, from a primitive that has a limit at every
point of a finite set `S` other than `a`, and whose values at `a e^ε` and `a e^(-ε)` have a
difference that tends to `0`. No bound on the singularity of the primitive at `a` is needed.
-/

@[expose] public section

open Set Filter Real Topology

namespace QED.Polylog

variable {a c₀ v : ℝ} {G φ : ℝ → ℝ} {S : Set ℝ}

/-- The extension of `G` by its limits at the points of `S`. -/
noncomputable def h8Ext (S : Set ℝ) (G : ℝ → ℝ) (u : ℝ) : ℝ :=
  open Classical in if u ∈ S then limUnder (𝓝[≠] u) G else G u

theorem h8Ext_of_notMem {u : ℝ} (h : u ∉ S) : h8Ext S G u = G u := by
  simp [h8Ext, h]

theorem h8Ext_near (hS : S.Finite) (u : ℝ) : h8Ext S G =ᶠ[𝓝[≠] u] G := by
  have h : (S \ {u}).Finite := hS.sdiff
  filter_upwards [nhdsWithin_le_nhds (h.isClosed.isOpen_compl.mem_nhds (by simp)),
    self_mem_nhdsWithin] with y h1 h2
  exact h8Ext_of_notMem fun h3 => h1 ⟨h3, h2⟩

theorem h8Ext_nhds (hS : S.Finite) {u : ℝ} (h : u ∉ S) : h8Ext S G =ᶠ[𝓝 u] G := by
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds h] with y hy using h8Ext_of_notMem hy

theorem h8Ext_continuousAt (hS : S.Finite) {u ℓ : ℝ} (hu : u ∈ S)
    (h : Tendsto G (𝓝[≠] u) (𝓝 ℓ)) : ContinuousAt (h8Ext S G) u := by
  refine continuousAt_iff_punctured_nhds.2 ?_
  have e : h8Ext S G u = ℓ := by
    rw [h8Ext, ite_eq_left hu]; exact h.limUnder_eq
  rw [e]
  exact h.congr' (h8Ext_near hS u).symm

/-- **The principal value from a primitive with finitely many exceptional points.** -/
theorem h8_pv (ha : 0 < a) (hS : S.Finite)
    (hd : ∀ u > 0, u ≠ a → u ∉ S → HasDerivAt G (φ u / u) u)
    (h0 : MwordReg (𝓝[>] 0) G c₀) (h1 : MwordReg atTop G v)
    (hr : ∀ r ∈ S, 0 < r → r ≠ a → ∃ ℓ, Tendsto G (𝓝[≠] r) (𝓝 ℓ))
    (hj : Tendsto (fun ε => G (a * exp ε) - G (a * exp (-ε))) (𝓝[>] 0) (𝓝 0))
    (hE : ∀ ε > 0, FPable (pvCut a ε φ)) : HasPVFP φ a (v - c₀) := by
  set H := h8Ext S G with hH
  have hcH (u : ℝ) (hu : 0 < u) (hua : u ≠ a) : ContinuousAt H u := by
    by_cases h : u ∈ S
    · obtain ⟨ℓ, hℓ⟩ := hr u h hu hua
      exact h8Ext_continuousAt hS h hℓ
    · exact (hd u hu hua h).continuousAt.congr (h8Ext_nhds hS h).symm
  have hdH (u : ℝ) (hu : 0 < u) (hua : u ≠ a) (huS : u ∉ S) : HasDerivAt H (φ u / u) u :=
    (hd u hu hua huS).congr_of_eventuallyEq (h8Ext_nhds hS huS)
  have hz : MwordReg (𝓝[>] 0) H c₀ := h0.congr
    ((h8Ext_near hS 0).filter_mono (nhdsWithin_mono _ fun _ h => ne_of_gt h)).symm
  have ht : MwordReg atTop H v := by
    obtain ⟨M, hM⟩ := hS.bddAbove
    refine h1.congr ?_
    filter_upwards [eventually_gt_atTop M] with x hx
    exact (h8Ext_of_notMem fun h => absurd (hM h) (not_le.2 hx)).symm
  refine ⟨fun ε => v - c₀ - (H (a * exp ε) - H (a * exp (-ε))), fun ε hε => ?_, ?_⟩
  · set α := a * exp (-ε) with hα
    set β := a * exp ε with hβ
    have hα0 : 0 < α := by positivity
    have hαa : α < a := by
      have : exp (-ε) < 1 := exp_lt_one_iff.2 (by linarith)
      rw [hα]; nlinarith
    have haβ : a < β := by
      have : 1 < exp ε := one_lt_exp_iff.2 hε
      rw [hβ]; nlinarith
    have hlog (u : ℝ) (hu : 0 < u) : |log (u / a)| ≤ ε ↔ α ≤ u ∧ u ≤ β := by
      rw [abs_le, le_log_iff_exp_le (by positivity), log_le_iff_le_exp (by positivity),
        le_div_iff₀ ha, div_le_iff₀ ha, mul_comm (exp (-ε)), mul_comm (exp ε)]
    have hcl : ContinuousOn (fun u => H (min u α) + H (max u β) - H β) (Ioi 0) := by
      intro u hu
      have h1 : ContinuousAt H (min u α) :=
        hcH _ (lt_min hu hα0) ((min_le_right _ _).trans_lt hαa).ne
      have h2 : ContinuousAt H (max u β) :=
        hcH _ (lt_max_of_lt_left hu) (haβ.trans_le (le_max_right _ _)).ne'
      have h3 : ContinuousAt (fun u => min u α) u := by fun_prop
      have h4 : ContinuousAt (fun u => max u β) u := by fun_prop
      exact (((ContinuousAt.comp (f := fun u => min u α) (g := H) h1 h3).add
        (ContinuousAt.comp (f := fun u => max u β) (g := H) h2 h4)).sub
          continuousAt_const).continuousWithinAt
    have hr0 : MwordReg (𝓝[>] 0) (fun u => H (min u α) + H (max u β) - H β) c₀ := by
      refine hz.congr ?_
      filter_upwards [Ioo_mem_nhdsGT hα0] with u hu
      rw [min_eq_left hu.2.le, max_eq_right (by linarith [hu.2])]; ring
    have hr1 : MwordReg atTop (fun u => H (min u α) + H (max u β) - H β) (v - (H β - H α)) := by
      refine (ht.sub (mwordReg_const _ (H β - H α))).congr ?_
      filter_upwards [eventually_ge_atTop β] with u hu
      rw [min_eq_right (by linarith), max_eq_left hu]; ring
    have h := hasFP_of_primitive_off (f := pvCut a ε φ) (S := S ∪ {α, β})
      (hS.union (by simp)).countable hcl (fun u hu hS' => ?_) (hE ε hε) hr0 hr1
    · rwa [sub_right_comm] at h
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hS'
    obtain ⟨h3, h1, h2⟩ := hS'
    rcases lt_or_gt_of_ne h1 with h | h
    · rw [show pvCut a ε φ u = φ u from ite_eq_right fun h' =>
        absurd ((hlog u hu).1 h').1 (not_le.2 h)]
      refine (hdH u hu (by linarith) h3).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with x hx
      rw [min_eq_left (le_of_lt hx), max_eq_right (by linarith [mem_Iio.1 hx])]; ring
    rcases lt_or_gt_of_ne h2 with h' | h'
    · rw [show pvCut a ε φ u = 0 from ite_eq_left ((hlog u hu).2 ⟨h.le, h'.le⟩), zero_div]
      refine (hasDerivAt_const u (H α)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h h'] with x hx
      rw [min_eq_right hx.1.le, max_eq_right hx.2.le]; ring
    · rw [show pvCut a ε φ u = φ u from ite_eq_right fun h'' =>
        absurd ((hlog u hu).1 h'').2 (not_le.2 h')]
      refine ((hdH u hu (by linarith) h3).const_add (H α - H β)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h'] with x hx
      rw [min_eq_right (by linarith [mem_Ioi.1 hx]), max_eq_left (le_of_lt hx)]; ring
  · have hexp {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] 0) (𝓝 0)) (h0 : ∀ ε > 0, s ε ≠ 0) :
        Tendsto (fun ε => a * exp (s ε)) (𝓝[>] 0) (𝓝[≠] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((continuous_exp.tendsto 0).comp hs).const_mul a
      · filter_upwards [self_mem_nhdsWithin] with ε hε h
        have h2 : a * exp (s ε) = a * 1 := by simpa using h
        exact h0 ε hε (exp_eq_one_iff _ |>.1 (mul_left_cancel₀ ha.ne' h2))
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) := by simpa using hid.neg
    have hp := (hexp hid fun ε hε => (ne_of_gt hε)).eventually (h8Ext_near (G := G) hS a)
    have hm := (hexp hneg fun ε hε => (neg_ne_zero.2 (ne_of_gt hε))).eventually
      (h8Ext_near (G := G) hS a)
    have h := hj.const_sub (v - c₀)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hp, hm] with ε h1 h2
    rw [hH, h1, h2]

end QED.Polylog

end
