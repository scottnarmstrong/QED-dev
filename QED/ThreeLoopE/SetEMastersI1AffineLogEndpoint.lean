/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1AffineLogPrimitive
public import QED.ThreeLoopE.SetEMastersI1BoundaryMoments
import Mathlib.Topology.Order.LeftRight

/-!
# Endpoint values of the affine log-pole primitive

The real continuation is continuous at the dilogarithm cut.
At the zero of the logarithm the simple-pole primitive consequently
has a finite value when the pole is elsewhere.
-/

public section

open Real Set Filter Topology
open QED.TwoLoop.UnitXClose (dilogI hasDerivAt_dilogI)

namespace QED.ThreeLoopE

private theorem i1CutDilog_unit_left :
    Tendsto (fun t => i1RealCutDilog (1-t)) (𝓝[>] (0 : ℝ)) (𝓝 (π^2/6)) := by
  have H := tendsto_i1DilogRatioValue
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) (le_refl (0 : ℝ))
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))
  simp only [i1DilogRatioValue,ite_true] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
  simp [i1RealCutDilog,sub_lt_self _ (show 0 < t from ht)]

private theorem i1CutDilog_unit_right :
    Tendsto (fun t => i1RealCutDilog (1+t)) (𝓝[>] (0 : ℝ)) (𝓝 (π^2/6)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht' : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using ht.neg
  have hD := (hasDerivAt_dilogI (show (0 : ℝ) < 1 by norm_num)).continuousAt.tendsto.comp ht'
  have hL : Tendsto (fun t : ℝ => log (1+t)*log t) (𝓝[>] 0) (𝓝 0) := by
    have H := tendsto_i1BoundaryLogModel (F := fun t => 1+t) (n := 0)
      (((hasDerivAt_id' (0 : ℝ)).const_add 1).differentiableAt) (by norm_num)
      (Eventually.of_forall fun t => by simp)
    simpa [i1BoundaryLogModel] using H.2
  have H := (hL.const_sub (π^2/6)).sub hD
  simp only [sub_zero] at H
  have h0 : dilogI 0 = 0 := by simp [dilogI]
  rw [h0, sub_zero] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht'
  have ht'' : 0 < t := ht'
  have hx : 1 < 1+t := by linarith
  rw [i1RealCutDilog,ite_eq_right hx.not_gt,ite_eq_right hx.ne',
    show 1-(1+t) = -t by ring,log_neg_eq_log]
  rfl

/-- Continuity of the real dilogarithm at the endpoint of the cut. -/
theorem continuousAt_i1RealCutDilog_one : ContinuousAt i1RealCutDilog 1 := by
  have H {σ : ℝ → ℝ} {S : Set ℝ} (h : Tendsto σ (𝓝[S] 1) (𝓝[>] 0))
      (hs : ∀ t, i1RealCutDilog (1+σ t) = i1RealCutDilog t) :
      Tendsto i1RealCutDilog (𝓝[S] 1) (𝓝 (π^2/6)) :=
    (i1CutDilog_unit_right.comp h).congr hs
  have hR : Tendsto i1RealCutDilog (𝓝[>] 1) (𝓝 (π^2/6)) := by
    apply H (σ := fun t => t-1)
    · apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa only [sub_self,id] using
          (tendsto_id.mono_left nhdsWithin_le_nhds :
            Tendsto (fun t : ℝ => t) (𝓝[>] 1) (𝓝 1)).sub_const 1
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ)) (a := 1)] with t ht
        exact sub_pos.mpr ht
    · intro t
      rw [show 1+(t-1)=t by ring]
  have hL : Tendsto i1RealCutDilog (𝓝[<] 1) (𝓝 (π^2/6)) := by
    have ht : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa only [sub_self,id] using
          (tendsto_id.mono_left nhdsWithin_le_nhds :
            Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1)).const_sub 1
      · filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ)) (a := 1)] with t ht
        exact sub_pos.mpr ht
    refine (i1CutDilog_unit_left.comp ht).congr fun t => ?_
    change i1RealCutDilog (1-(1-t)) = i1RealCutDilog t
    rw [sub_sub_cancel]
  have h₁ : i1RealCutDilog 1 = π^2/6 := by simp [i1RealCutDilog]
  change Tendsto i1RealCutDilog (𝓝 1) (𝓝 (i1RealCutDilog 1))
  rw [h₁,← nhdsLE_sup_nhdsGT, tendsto_sup, ← Iio_insert,nhdsWithin_insert,tendsto_sup]
  exact ⟨⟨by rw [tendsto_pure_left,h₁]; exact pure_le_nhds _, hL⟩,hR⟩

/-- At the log zero the primitive takes the continuous dilogarithm endpoint value. -/
theorem continuousAt_i1AffineLogPolePrimitive_left {a b : ℝ} (h : a ≠ b) :
    ContinuousAt (i1AffineLogPolePrimitive a b) a := by
  have hb : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have he : -(a-b)/(b-a) = 1 := by rw [neg_sub,div_self hb]
  have hA : ContinuousAt (fun x : ℝ => -(x-b)/(b-a)) a := by fun_prop
  have hd := continuousAt_i1RealCutDilog_one.comp_of_eq hA he
  have hl : ContinuousAt (fun x : ℝ => log (x-b)) a := by
    fun_prop (disch := exact sub_ne_zero.mpr h)
  unfold i1AffineLogPolePrimitive
  simp only [h,ite_false]
  exact (hl.const_mul (log (b-a))).sub hd

end QED.ThreeLoopE
