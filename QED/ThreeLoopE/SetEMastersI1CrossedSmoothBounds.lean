/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1CrossedSubtractions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Smooth normalized coefficients give mixed difference bounds

The mixed derivative is bounded on the closed reciprocal-scale
square. Applying the scalar mean-value inequality in the two
coordinates gives the bounds for the endpoint-subtracted density.
-/

public section

open Real Set MeasureTheory
open scoped ContDiff

namespace QED.ThreeLoopE

private theorem i1Crossed_mixedLipschitz {F : ℝ × ℝ → ℝ}
    (hF : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, ContDiffAt ℝ 2 F x) :
    ∃ C : ℝ, ∀ r ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |F (r,a)-F (0,a)-(F (r,b)-F (0,b))| ≤ C*r*|a-b| := by
  let I := Icc (0 : ℝ) 1
  let D (x : ℝ × ℝ) := fderiv ℝ F x (0,1)
  let E (x : ℝ × ℝ) := fderiv ℝ D x (1,0)
  have hD (x : ℝ × ℝ) (hx : x ∈ I ×ˢ I) : ContDiffAt ℝ 1 D x :=
    ((hF x hx).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hEc : ContinuousOn E (I ×ˢ I) := by
    intro x hx
    have H : ContDiffAt ℝ 0 E x :=
      ((hD x hx).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const
    exact H.continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hEc
  refine ⟨C,?_⟩
  intro r hr a ha b hb
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have hR (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) :
      HasDerivAt (fun v => D (v,u)) (E (v,u)) v := by
    have H := ((hD (v,u) ⟨hv,hu⟩).differentiableAt (by simp)).hasFDerivAt
    have K := (hasDerivAt_id' v).prodMk (hasDerivAt_const v u)
    exact H.comp_hasDerivAt v K
  have hDr (u : ℝ) (hu : u ∈ I) : |D (r,u)-D (0,u)| ≤ C*r := by
    have H := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (hR u hu v hv).differentiableAt)
      (fun v hv => by rw [(hR u hu v hv).deriv]; exact hC (v,u) ⟨hv,hu⟩)
      (convex_Icc 0 1) h0 hr
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hr.1] using H
  have hU (v : ℝ) (hv : v ∈ I) (u : ℝ) (hu : u ∈ I) :
      HasDerivAt (fun u => F (v,u)) (D (v,u)) u := by
    have H := ((hF (v,u) ⟨hv,hu⟩).differentiableAt (by simp)).hasFDerivAt
    have K := (hasDerivAt_const u v).prodMk (hasDerivAt_id' u)
    exact H.comp_hasDerivAt u K
  have hv (u : ℝ) (hu : u ∈ I) :
      HasDerivAt (fun u => F (r,u)-F (0,u)) (D (r,u)-D (0,u)) u :=
    (hU r hr u hu).sub (hU 0 h0 u hu)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hv u hu).differentiableAt)
    (fun u hu => by rw [(hv u hu).deriv,Real.norm_eq_abs]; exact hDr u hu)
    (convex_Icc 0 1) hb ha
  simpa only [Real.norm_eq_abs] using H

/-- Smoothness through the compact edges ensures integrability of the subtracted block. -/
theorem integrableOn_i1CrossedSubtractedBlock_of_contDiff {F G : ℝ × ℝ → ℝ}
    (hF : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, ContDiffAt ℝ 2 F x)
    (hG : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, ContDiffAt ℝ 2 G x) :
    IntegrableOn (i1CrossedSubtractedBlock F G) (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1)
      ((volume : Measure ℝ).prod volume) := by
  obtain ⟨M,hM⟩ := i1Crossed_mixedLipschitz hF
  obtain ⟨N,hN⟩ := i1Crossed_mixedLipschitz hG
  refine integrableOn_i1CrossedSubtractedBlock ?_
    (fun r hr => hM r (Ioo_subset_Icc_self hr))
    (fun r hr => hN r (Ioo_subset_Icc_self hr))
  intro x hx
  have h1 : ContinuousAt (fun y : ℝ × ℝ => F (y.1,y.2)) x :=
    (hF x ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩).continuousAt
  have h2 : ContinuousAt (fun y : ℝ × ℝ => F (0,y.2)) x :=
    ((hF (0,x.2) ⟨⟨le_rfl,zero_le_one⟩,Ioo_subset_Icc_self hx.2⟩).continuousAt
      |>.comp_of_eq (show ContinuousAt (fun y : ℝ × ℝ => ((0 : ℝ),y.2)) x by fun_prop) rfl)
  have h3 : ContinuousAt (fun y : ℝ × ℝ => F (y.1,0)) x :=
    ((hF (x.1,0) ⟨Ioo_subset_Icc_self hx.1,⟨le_rfl,zero_le_one⟩⟩).continuousAt
      |>.comp_of_eq (show ContinuousAt (fun y : ℝ × ℝ => (y.1,(0 : ℝ))) x by fun_prop) rfl)
  have h4 : ContinuousAt (fun y : ℝ × ℝ => F (y.1,1)) x :=
    ((hF (x.1,1) ⟨Ioo_subset_Icc_self hx.1,⟨zero_le_one,le_rfl⟩⟩).continuousAt
      |>.comp_of_eq (show ContinuousAt (fun y : ℝ × ℝ => (y.1,(1 : ℝ))) x by fun_prop) rfl)
  have k1 : ContinuousAt (fun y : ℝ × ℝ => G (y.1,y.2)) x :=
    (hG x ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩).continuousAt
  have k2 : ContinuousAt (fun y : ℝ × ℝ => G (0,y.2)) x :=
    ((hG (0,x.2) ⟨⟨le_rfl,zero_le_one⟩,Ioo_subset_Icc_self hx.2⟩).continuousAt
      |>.comp_of_eq (show ContinuousAt (fun y : ℝ × ℝ => ((0 : ℝ),y.2)) x by fun_prop) rfl)
  have k3 : ContinuousAt (fun y : ℝ × ℝ => G (y.1,0)) x :=
    ((hG (x.1,0) ⟨Ioo_subset_Icc_self hx.1,⟨le_rfl,zero_le_one⟩⟩).continuousAt
      |>.comp_of_eq (show ContinuousAt (fun y : ℝ × ℝ => (y.1,(0 : ℝ))) x by fun_prop) rfl)
  have k4 : ContinuousAt (fun y : ℝ × ℝ => G (y.1,1)) x :=
    ((hG (x.1,1) ⟨Ioo_subset_Icc_self hx.1,⟨zero_le_one,le_rfl⟩⟩).continuousAt
      |>.comp_of_eq (show ContinuousAt (fun y : ℝ × ℝ => (y.1,(1 : ℝ))) x by fun_prop) rfl)
  have hd : x.1*x.2*(1-x.2) ≠ 0 :=
    (mul_pos (mul_pos hx.1.1 hx.2.1) (sub_pos.mpr hx.2.2)).ne'
  have hu : ContinuousAt (fun y : ℝ × ℝ => 1-y.2) x := by fun_prop
  have hh : ContinuousAt (fun y : ℝ × ℝ => y.1*y.2*(1-y.2)) x := by fun_prop
  have hL : ContinuousAt (fun y : ℝ × ℝ => -log y.1) x :=
    (continuousAt_fst.log hx.1.1.ne').neg
  have hFC (j : ℝ) : ContinuousAt (fun _ : ℝ × ℝ => F (0,j)) x := continuousAt_const
  have hGC (j : ℝ) : ContinuousAt (fun _ : ℝ × ℝ => G (0,j)) x := continuousAt_const
  have hFM : ContinuousAt (fun y : ℝ × ℝ => i1CrossedMixedDifference F y.1 y.2) x :=
    (h1.sub h2).sub ((hu.mul (h3.sub (hFC 0))).add (continuousAt_snd.mul (h4.sub (hFC 1))))
  have hGM : ContinuousAt (fun y : ℝ × ℝ => i1CrossedMixedDifference G y.1 y.2) x :=
    (k1.sub k2).sub ((hu.mul (k3.sub (hGC 0))).add (continuousAt_snd.mul (k4.sub (hGC 1))))
  exact (((hL.mul hFM).add hGM).div hh hd).continuousWithinAt

end QED.ThreeLoopE
