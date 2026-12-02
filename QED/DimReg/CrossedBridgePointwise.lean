/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopBridgeX
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FunProp

/-!
# Pointwise limit of the crossed-ladder integrand

On the open simplex, both Symanzik factors are positive. Their complex powers
are continuous in the dimension, and the pointwise limit is the massless model
integrand by the trace identity in `QED/DimReg/TwoLoopBridgeX.lean`.
-/

public section

open Complex Filter MeasureTheory Topology

namespace QED.DimReg.CrossedBridge

open QED.DimReg.TwoLoopBridgeX QED.DimReg.TwoLoopBridgeTrace
open QED.TwoLoop.UnitXClose QED.TwoLoop.UnitXGraph
open QED.Integration.Feynman (simplexSet simplexPoint)

/-- The dimension-dependent integrand pulled back to the four simplex coordinates. -/
@[expose] noncomputable def xTermS (d : ℂ) (y : Fin 4 → ℝ) : ℂ :=
  xTermD d (simplexPoint y 0) (simplexPoint y 1) (simplexPoint y 2) (simplexPoint y 3)
    (simplexPoint y 4)

private theorem gamma_continuousAt_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt Gamma z := by
  refine continuousAt_Gamma _ fun n hn => ?_
  rw [hn, neg_re, natCast_re] at hz
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hz

private theorem fixed_real_cpow_continuous {r : ℝ} (hr : 0 < r) :
    Continuous fun w : ℂ => (r : ℂ) ^ w := by
  simp only [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne')]
  fun_prop

private theorem continuousAt_xTermD_four {A M c a b : ℝ} (hU : 0 < gXU A M c a b)
    (hE : 0 < gXE A M c a b) :
    ContinuousAt (fun d => xTermD d A M c a b) 4 := by
  have hU' := fixed_real_cpow_continuous hU
  have hE' := fixed_real_cpow_continuous hE
  have hΓ₁ : ContinuousAt (fun d : ℂ => Gamma (6 - d)) 4 :=
    (gamma_continuousAt_of_re_pos (by norm_num : 0 < ((6 : ℂ) - 4).re)).comp (by fun_prop)
  have hΓ₂ : ContinuousAt (fun d : ℂ => Gamma (5 - d)) 4 :=
    (gamma_continuousAt_of_re_pos (by norm_num : 0 < ((5 : ℂ) - 4).re)).comp (by fun_prop)
  unfold xTermD
  have hψ₁ : Continuous fun d => gPsi1d d A (M / 2) M c a b := by
    unfold gPsi1d psiT1d
    fun_prop
  have hψ₂ : Continuous fun d => gPsi2d d A (M / 2) M c a b := by
    unfold gPsi2d psiT2d
    fun_prop
  have hu : ContinuousAt (fun d : ℂ => (gXU A M c a b : ℂ) ^ (-(d / 2))) 4 :=
    (hU'.comp (by fun_prop)).continuousAt
  have he₁ : ContinuousAt (fun d : ℂ => (gXE A M c a b : ℂ) ^ (d - 6)) 4 :=
    (hE'.comp (by fun_prop)).continuousAt
  have he₂ : ContinuousAt (fun d : ℂ => (gXE A M c a b : ℂ) ^ (d - 5)) 4 :=
    (hE'.comp (by fun_prop)).continuousAt
  exact (continuousAt_const.mul hu).mul
    (((hΓ₁.div_const 2).mul he₁ |>.mul hψ₁.continuousAt |>.div_const _).sub
      ((hΓ₂.div_const 2).mul he₂ |>.mul hψ₂.continuousAt |>.div_const _))

/-- The integrand converges to the real model integrand almost everywhere on the simplex. -/
theorem ae_tendsto_xTermS_four :
    ∀ᵐ y ∂(volume.restrict (simplexSet 4)),
      Tendsto (fun d : ℂ => xTermS d y) (𝓝 4) (𝓝 (crossedZero (simplexPoint y) : ℂ)) := by
  filter_upwards [QED.TwoLoop.UnitLGraphReduce.ae_simplexPoint_pos (by norm_num : 0 < 4)]
    with y hy
  have hU := gXU_pos (hy 0) (hy 1) (hy 2) (hy 3) (hy 4)
  have hE := gXE_pos (hy 0) (hy 1) (hy 2) (hy 3) (hy 4)
  have h := (continuousAt_xTermD_four hU hE).tendsto
  rw [xTermD_four hU.ne' hE.ne'] at h
  exact h

private theorem aeStronglyMeasurable_ofReal_cpow {f : (Fin 4 → ℝ) → ℝ}
    (hf : Measurable f) (hp : ∀ᵐ y ∂(volume.restrict (simplexSet 4)), 0 < f y) (a : ℂ) :
    AEStronglyMeasurable (fun y => (f y : ℂ) ^ a) (volume.restrict (simplexSet 4)) := by
  have hm : Measurable fun y => exp ((f y : ℂ).log * a) := by
    exact continuous_exp.measurable.comp
      ((continuous_ofReal.measurable.comp hf).clog.mul_const a)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [hp] with y hy
  exact (cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne') a).symm

/-- Each section in the dimension variable is measurable for the simplex measure. -/
theorem aeStronglyMeasurable_xTermS (d : ℂ) :
    AEStronglyMeasurable (xTermS d) (volume.restrict (simplexSet 4)) := by
  have hsp := QED.Integration.TwoLoop.continuous_simplexPoint' (m := 4)
  have hcoord (k : Fin 5) : Continuous fun y : Fin 4 → ℝ => simplexPoint y k :=
    (continuous_apply k).comp hsp
  let z (i : Fin 5) (y : Fin 4 → ℝ) := simplexPoint y i
  let U y := gXU (z 0 y) (z 1 y) (z 2 y) (z 3 y) (z 4 y)
  let E y := gXE (z 0 y) (z 1 y) (z 2 y) (z 3 y) (z 4 y)
  have hU : Measurable U := by dsimp [U, z, gXU]; fun_prop
  have hE : Measurable E := by dsimp [E, z, gXE, gXEn, gXU]; fun_prop
  have hp := QED.TwoLoop.UnitLGraphReduce.ae_simplexPoint_pos (by norm_num : 0 < 4)
  have hUp : ∀ᵐ y ∂(volume.restrict (simplexSet 4)), 0 < U y := by
    filter_upwards [hp] with y hy
    exact gXU_pos (hy 0) (hy 1) (hy 2) (hy 3) (hy 4)
  have hEp : ∀ᵐ y ∂(volume.restrict (simplexSet 4)), 0 < E y := by
    filter_upwards [hp] with y hy
    exact gXE_pos (hy 0) (hy 1) (hy 2) (hy 3) (hy 4)
  have hu := aeStronglyMeasurable_ofReal_cpow hU hUp (-(d / 2))
  have he₁ := aeStronglyMeasurable_ofReal_cpow hE hEp (d - 6)
  have he₂ := aeStronglyMeasurable_ofReal_cpow hE hEp (d - 5)
  have hψ₁ : Measurable fun y =>
      gPsi1d d (z 0 y) (z 1 y / 2) (z 1 y) (z 2 y) (z 3 y) (z 4 y) := by
    dsimp [z, gPsi1d, psiT1d, gXan, gXbn, gXU]
    fun_prop
  have hψ₂ : Measurable fun y =>
      gPsi2d d (z 0 y) (z 1 y / 2) (z 1 y) (z 2 y) (z 3 y) (z 4 y) := by
    dsimp [z, gPsi2d, psiT2d, gXan, gXbn, gXU]
    fun_prop
  have hUc :=
    (continuous_ofReal.measurable.comp hU).aestronglyMeasurable
      (μ := volume.restrict (simplexSet 4))
  have hM :=
    (continuous_ofReal.comp (hcoord 1)).measurable.aestronglyMeasurable
      (μ := volume.restrict (simplexSet 4))
  exact (hM.mul hu).mul
    (((aestronglyMeasurable_const.mul he₁).mul hψ₁.aestronglyMeasurable |>.div₀ (hUc.pow 4)).sub
      ((aestronglyMeasurable_const.mul he₂).mul hψ₂.aestronglyMeasurable |>.div₀ (hUc.pow 3)))

end QED.DimReg.CrossedBridge
