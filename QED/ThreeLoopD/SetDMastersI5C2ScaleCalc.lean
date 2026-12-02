/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2ScaleKernel
import QED.ThreeLoopD.SetDMastersI5C2MPL
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calculus of the radial iterated integrals

The word recursion and the real HPL comparison follow the argument of
`QED/ThreeLoopD/SetDMastersI5C2MPL.lean`.
-/

public section

open Set Filter Topology MeasureTheory
open QED.Polylog.HPL

namespace QED.ThreeLoopD

open I5C2ScaleLetter

/-- Iterated integrals of the radial logarithmic kernels. -/
@[expose] noncomputable def scaleIterated : List I5C2ScaleLetter → ℝ → ℂ
  | [], _ => 1
  | a :: w, x =>
    if AllZero ((a :: w).map shadow) then
      (hpl ((a :: w).map shadow) x : ℂ)
    else ∫ v in (0 : ℝ)..x, a.kernel v * scaleIterated w v

@[simp] theorem scaleIterated_nil (x : ℝ) : scaleIterated [] x = 1 := rfl

theorem scaleIterated_of_allZero {w : List I5C2ScaleLetter} (hw : AllZero (w.map shadow))
    (x : ℝ) : scaleIterated w x = (hpl (w.map shadow) x : ℂ) := by
  cases w with
  | nil => simp
  | cons a w => simp only [scaleIterated, hw, ↓reduceIte]

private theorem scaleIterated_cons_of_not_allZero {a : I5C2ScaleLetter}
    {w : List I5C2ScaleLetter} (hw : ¬AllZero ((a :: w).map shadow)) :
    scaleIterated (a :: w) = fun x => ∫ v in (0 : ℝ)..x, a.kernel v * scaleIterated w v := by
  funext x
  simp only [scaleIterated, hw, ↓reduceIte]

private theorem scaleShadow_kernel_nonneg (a : I5C2ScaleLetter) {x : ℝ}
    (hx : x ∈ Ioo 0 1) : 0 ≤ a.shadow.kernel x := by
  have hx0 := hx.1.le
  have hx1 := hx.2.le
  cases a <;> simp only [shadow, Letter.kernel_zero, Letter.kernel_one, Letter.kernel_negOne] <;>
    positivity

private theorem scaleIntegrand_bound {w : List I5C2ScaleLetter}
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖scaleIterated w t‖ ≤ 12 ^ w.length * |hpl (w.map shadow) t|)
    (a : I5C2ScaleLetter) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ‖a.kernel t * scaleIterated w t‖ ≤
      12 ^ (a :: w).length * (a.shadow.kernel t * |hpl (w.map shadow) t|) := by
  rw [norm_mul]
  have hk : 0 ≤ a.shadow.kernel t := scaleShadow_kernel_nonneg _ ht
  calc
    _ ≤ (12 * a.shadow.kernel t) * (12 ^ w.length * |hpl (w.map shadow) t|) :=
      mul_le_mul (norm_scaleKernel_le a ht) (hbound t ht) (norm_nonneg _) (by positivity)
    _ = _ := by rw [List.length_cons, pow_succ]; ring

private theorem scaleIntegrand_majorant {x : ℝ} (hx : x ∈ Ioo 0 1)
    {a : I5C2ScaleLetter} {w : List I5C2ScaleLetter} (haw : ¬AllZero ((a :: w).map shadow)) :
    IntervalIntegrable
      (fun t => 12 ^ (a :: w).length * (a.shadow.kernel t * |hpl (w.map shadow) t|))
      volume 0 x := by
  have h := (intervalIntegrable_kernel_mul_hpl haw hx.1.le hx.2).norm.const_mul
    (12 ^ (a :: w).length)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2
  apply h.1.congr
  apply (ae_restrict_iff' measurableSet_Ioc).2
  exact ae_of_all _ fun t ht => by
    change 12 ^ (a :: w).length * ‖a.shadow.kernel t * hpl (w.map shadow) t‖ = _
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (scaleShadow_kernel_nonneg _ ⟨ht.1, ht.2.trans_lt hx.2⟩)]

private theorem intervalIntegrable_scaleIterated_of_bound {x : ℝ} (hx : x ∈ Ioo 0 1)
    {a : I5C2ScaleLetter} {w : List I5C2ScaleLetter}
    (haw : ¬AllZero ((a :: w).map shadow)) (hc : ContinuousOn (scaleIterated w) (Ioo 0 1))
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖scaleIterated w t‖ ≤ 12 ^ w.length * |hpl (w.map shadow) t|) :
    IntervalIntegrable (fun t => a.kernel t * scaleIterated w t) volume 0 x := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2
  refine (scaleIntegrand_majorant hx haw).1.mono' ?_ ?_
  · exact (((continuousOn_scaleKernel a).mul hc).mono
      (fun _ ht => ⟨ht.1, ht.2.trans_lt hx.2⟩)).aestronglyMeasurable measurableSet_Ioc
  · exact (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun t ht =>
      scaleIntegrand_bound hb a ⟨ht.1, ht.2.trans_lt hx.2⟩

private theorem scaleIterated_continuousOn_and_bound (w : List I5C2ScaleLetter) :
    ContinuousOn (scaleIterated w) (Ioo 0 1) ∧ ∀ x ∈ Ioo (0 : ℝ) 1,
      ‖scaleIterated w x‖ ≤ 12 ^ w.length * |hpl (w.map shadow) x| := by
  induction w with
  | nil => exact ⟨continuousOn_const, fun x _ => by simp⟩
  | cons a w ih =>
    by_cases haw : AllZero ((a :: w).map shadow)
    · refine ⟨?_, fun x _ => ?_⟩
      · rw [show scaleIterated (a :: w) = _ from funext (scaleIterated_of_allZero haw)]
        exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_hpl _)
      · rw [scaleIterated_of_allZero haw, Complex.norm_real, Real.norm_eq_abs]
        exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))
    · rw [scaleIterated_cons_of_not_allZero haw]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hc := (continuousOn_scaleKernel a).mul ih.1
        exact (intervalIntegral.integral_hasDerivAt_right
          (intervalIntegrable_scaleIterated_of_bound hx haw ih.1 ih.2)
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc x hx)
          (hc.continuousAt (isOpen_Ioo.mem_nhds hx))).continuousAt.continuousWithinAt
      · have hb := intervalIntegral.norm_integral_le_of_norm_le hx.1.le
          (ae_of_all _ fun t ht => scaleIntegrand_bound ih.2 a ⟨ht.1, ht.2.trans_lt hx.2⟩)
          (scaleIntegrand_majorant hx haw)
        rw [intervalIntegral.integral_const_mul, I5C2Pole.intervalIntegral_shadow_abs haw hx] at hb
        exact hb

theorem continuousOn_scaleIterated (w : List I5C2ScaleLetter) :
    ContinuousOn (scaleIterated w) (Ioo 0 1) :=
  (scaleIterated_continuousOn_and_bound w).1

theorem norm_scaleIterated_le {x : ℝ} (hx : x ∈ Ioo 0 1) (w : List I5C2ScaleLetter) :
    ‖scaleIterated w x‖ ≤ 12 ^ w.length * |hpl (w.map shadow) x| :=
  (scaleIterated_continuousOn_and_bound w).2 x hx

theorem hasDerivAt_scaleIterated_cons (a : I5C2ScaleLetter) (w : List I5C2ScaleLetter)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (scaleIterated (a :: w)) (a.kernel x * scaleIterated w x) x := by
  by_cases haw : AllZero ((a :: w).map shadow)
  · obtain ⟨ha, hw⟩ := allZero_cons.1 haw
    have hzero := (scaleShadow_eq_zero_iff a).1 ha
    subst a
    rw [show scaleIterated (.zero :: w) = _ from funext (scaleIterated_of_allZero haw),
      scaleIterated_of_allZero hw]
    simp only [I5C2ScaleLetter.kernel, I5C2ScaleLetter.slope, factor, one_div,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact (hasDerivAt_hpl_cons Letter.zero (w.map shadow) hx).ofReal_comp
  · rw [scaleIterated_cons_of_not_allZero haw]
    have hc := (continuousOn_scaleKernel a).mul (continuousOn_scaleIterated w)
    exact intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_scaleIterated_of_bound hx haw (continuousOn_scaleIterated w)
        (fun _ ht => norm_scaleIterated_le ht w))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc x hx)
      (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem tendsto_scaleIterated_zero {w : List I5C2ScaleLetter}
    (hw : ¬AllZero (w.map shadow)) : Tendsto (scaleIterated w) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x => 12 ^ w.length * |hpl (w.map shadow) x|) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx using norm_scaleIterated_le hx w
  · simpa using (tendsto_hpl_zero hw).abs.const_mul (12 ^ w.length)

end QED.ThreeLoopD
