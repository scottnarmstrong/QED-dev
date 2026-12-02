/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingDerivBounds
import QED.Polylog.ParamHPL

/-!
# Differentiating moving-letter primitives

Differentiate the recursive integrand in its parameter on compact
interior parameter intervals. The same integrable majorant controls
the derivative recursion and its angular endpoint derivative.
-/

public section

open Set Real MeasureTheory Filter

namespace QED.ThreeLoopD

/-- Recursive parameter derivative of the angular hyperlogarithm. -/
@[expose] noncomputable def i2P2Ul_moveT : List I2UlLetter → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a::w, t, v =>
    if i2P2Ul_moveZero (a::w) then 0
    else ∫ y in Ioo 0 v,
      i2P2Ul_moveKerDeriv a t y*i2P2Ul_moveG w t y+
        i2P2Ul_moveKer a t y*i2P2Ul_moveT w t y

@[simp] theorem i2P2Ul_moveT_nil (t v : ℝ) : i2P2Ul_moveT [] t v = 0 := rfl

theorem i2P2Ul_moveT_zeroWord {w : List I2UlLetter}
    (hw : i2P2Ul_moveZero w = true) (t v : ℝ) : i2P2Ul_moveT w t v = 0 := by
  cases w <;> simp [i2P2Ul_moveT, hw]

theorem i2P2Ul_moveT_cons_of_false {a : I2UlLetter} {w : List I2UlLetter}
    (hw : i2P2Ul_moveZero (a::w) = false) (t v : ℝ) :
    i2P2Ul_moveT (a::w) t v = ∫ y in Ioo 0 v,
      i2P2Ul_moveKerDeriv a t y*i2P2Ul_moveG w t y+
        i2P2Ul_moveKer a t y*i2P2Ul_moveT w t y :=
  by simp [i2P2Ul_moveT, hw]

private theorem i2P2Ul_move_param_zero {w : List I2UlLetter}
    (hw : i2P2Ul_moveZero w = true) (t v : ℝ) :
    HasDerivAt (fun s => i2P2Ul_moveG w s v) (i2P2Ul_moveT w t v) t := by
  simp_rw [i2P2Ul_moveG_zeroWord hw,i2P2Ul_moveT_zeroWord hw]
  exact hasDerivAt_const _ _

private theorem i2P2Ul_moveT_upper_zero {a : I2UlLetter} {w : List I2UlLetter}
    (hw : i2P2Ul_moveZero (a::w) = true) (t v : ℝ) :
    HasDerivAt (i2P2Ul_moveT (a::w) t)
      (i2P2Ul_moveKerDeriv a t v*i2P2Ul_moveG w t v+
        i2P2Ul_moveKer a t v*i2P2Ul_moveT w t v) v := by
  have hh : a = .zero ∧ i2P2Ul_moveZero w = true := by
    simpa [i2P2Ul_moveZero,Bool.and_eq_true] using hw
  obtain ⟨rfl,hw'⟩ := hh
  have he : i2P2Ul_moveT (.zero::w) t = fun _ => 0 := by
    funext y
    exact i2P2Ul_moveT_zeroWord hw t y
  rw [he,i2P2Ul_moveT_zeroWord hw']
  simp [i2P2Ul_moveKerDeriv,i2P2Ul_letterDeriv]
  exact hasDerivAt_const _ _

private theorem i2P2Ul_moveT_step {c d D : ℝ} (hc : 0 < c) (hd : d < 1) (hD : 0 ≤ D)
    (a : I2UlLetter) (w : List I2UlLetter) (hw : i2P2Ul_moveZero (a::w) = false)
    (hcT : ∀ t ∈ Ioo c d, ContinuousOn (i2P2Ul_moveT w t) (Ioo 0 1))
    (hT : ∀ t ∈ Ioo c d, ∀ v ∈ Ioo (0:ℝ) 1, |i2P2Ul_moveT w t v| ≤ D*i2P2Ul_moveP v)
    (hGT : ∀ t ∈ Ioo c d, ∀ v ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s => i2P2Ul_moveG w s v) (i2P2Ul_moveT w t v) t) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c d, ∀ v ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s => i2P2Ul_moveG (a::w) s v) (i2P2Ul_moveT (a::w) t v) t ∧
      HasDerivAt (i2P2Ul_moveT (a::w) t)
        (i2P2Ul_moveKerDeriv a t v*i2P2Ul_moveG w t v+
          i2P2Ul_moveKer a t v*i2P2Ul_moveT w t v) v ∧
      |i2P2Ul_moveT (a::w) t v| ≤ C*i2P2Ul_moveP v := by
  obtain ⟨C,hC,hb⟩ := i2P2Ul_move_deriv_step_bound a w hc hd hD hT
  refine ⟨C,hC,fun t ht v hv => ?_⟩
  let g (y s : ℝ) := i2P2Ul_moveKer a s y*i2P2Ul_moveG w s y
  let g' (y s : ℝ) :=
    i2P2Ul_moveKerDeriv a s y*i2P2Ul_moveG w s y+
      i2P2Ul_moveKer a s y*i2P2Ul_moveT w s y
  have hbox : Ioo c d ⊆ Ioo (0:ℝ) 1 := fun _ h => ⟨hc.trans h.1,h.2.trans hd⟩
  have hS : Ioo (0:ℝ) v ⊆ Ioo 0 1 := fun _ h => ⟨h.1,h.2.trans hv.2⟩
  have hg (s : ℝ) (hs : s ∈ Ioo c d) : ContinuousOn (fun y => g y s) (Ioo 0 1) :=
    (continuousOn_i2P2Ul_moveKer a (hbox hs)).mul (continuousOn_i2P2Ul_moveG w (hbox hs))
  have hg' : ContinuousOn (fun y => g' y t) (Ioo 0 1) :=
    ((continuousOn_i2P2Ul_moveKerDeriv a (hbox ht)).mul
      (continuousOn_i2P2Ul_moveG w (hbox ht))).add
        ((continuousOn_i2P2Ul_moveKer a (hbox ht)).mul (hcT t ht))
  obtain ⟨hP,eP⟩ := integral_i2P2Ul_moveP' hv
  have hi : IntegrableOn (fun y => g' y t) (Ioo 0 v) := by
    refine (hP.const_mul C).mono' ((hg'.mono hS).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun y hy => ?_))
    rw [Real.norm_eq_abs]
    exact hb t ht y (hS hy)
  refine ⟨?_,?_,?_⟩
  · have hG := QED.Polylog.ParamHPL.hasDerivAt_setIntegral_param
      (g := g) (g' := g') measurableSet_Ioo ht
      (fun s hs => ((hg s hs).mono hS).aestronglyMeasurable measurableSet_Ioo)
      (integrableOn_i2P2Ul_moveG_step a w (hbox ht) hv hw)
      ((hg'.mono hS).aestronglyMeasurable measurableSet_Ioo) one_pos (hP.const_mul C)
      (fun y hy s hs _ => hb s hs y (hS hy)) ?_
    · simp_rw [i2P2Ul_moveG_cons_of_false hw,i2P2Ul_moveT_cons_of_false hw]
      exact hG.2
    · intro y hy s hs
      exact (hasDerivAt_i2P2Ul_moveKer a (hbox hs) (hS hy)).mul (hGT s hs y (hS hy))
  · have h := intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv.1.le).2 hi)
      (hg'.stronglyMeasurableAtFilter isOpen_Ioo v hv)
      (hg'.continuousAt (isOpen_Ioo.mem_nhds hv))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv.1] with y (hy : 0 < y)
    rw [i2P2Ul_moveT_cons_of_false hw,intervalIntegral.integral_of_le hy.le,
      integral_Ioc_eq_integral_Ioo]
  · rw [i2P2Ul_moveT_cons_of_false hw, ← eP, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_mono_on hi.abs (hP.const_mul C) measurableSet_Ioo
        (fun y hy => hb t ht y (hS hy)))

private theorem i2P2Ul_moveT_properties {c d : ℝ} (hc : 0 < c) (hd : d < 1) (w : List I2UlLetter) :
    (∀ t ∈ Ioo c d, ContinuousOn (i2P2Ul_moveT w t) (Ioo 0 1)) ∧
    (∀ t ∈ Ioo c d, ∀ v ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s => i2P2Ul_moveG w s v) (i2P2Ul_moveT w t v) t) ∧
    (∃ C ≥ 0, ∀ t ∈ Ioo c d, ∀ v ∈ Ioo (0:ℝ) 1, |i2P2Ul_moveT w t v| ≤ C*i2P2Ul_moveP v) := by
  induction w with
  | nil =>
    exact ⟨fun _ _ => continuousOn_const,fun _ _ _ _ => hasDerivAt_const _ _,
      ⟨0,le_rfl,fun _ _ _ _ => by simp⟩⟩
  | cons a w ih =>
    cases hZ : i2P2Ul_moveZero (a::w)
    case false =>
      obtain ⟨D,hD,h⟩ := ih.2.2
      obtain ⟨C,hC,h'⟩ := i2P2Ul_moveT_step hc hd hD a w hZ ih.1 h ih.2.1
      exact ⟨fun t ht v hv => (h' t ht v hv).2.1.continuousAt.continuousWithinAt,
        fun t ht v hv => (h' t ht v hv).1,⟨C,hC,fun t ht v hv => (h' t ht v hv).2.2⟩⟩
    case true =>
      exact ⟨fun t _ v _ => (i2P2Ul_moveT_upper_zero hZ t v).continuousAt.continuousWithinAt,
        fun t _ v _ => i2P2Ul_move_param_zero hZ t v,
        ⟨0,le_rfl,fun t _ v _ => by rw [i2P2Ul_moveT_zeroWord hZ,abs_zero,zero_mul]⟩⟩

theorem i2P2Ul_moveT_bound {c d : ℝ} (hc : 0 < c) (hd : d < 1) (w : List I2UlLetter) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c d, ∀ v ∈ Ioo (0:ℝ) 1, |i2P2Ul_moveT w t v| ≤ C*i2P2Ul_moveP v :=
  (i2P2Ul_moveT_properties hc hd w).2.2

private theorem i2P2Ul_move_param_box {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < t/2 ∧ (1+t)/2 < 1 ∧ t ∈ Ioo (t/2) ((1+t)/2) :=
  ⟨half_pos ht.1,by linarith [ht.2],half_lt_self ht.1,by linarith [ht.2]⟩

theorem continuousOn_i2P2Ul_moveT (w : List I2UlLetter) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (i2P2Ul_moveT w t) (Ioo 0 1) := by
  obtain ⟨h₀,h₁,h₂⟩ := i2P2Ul_move_param_box ht
  exact (i2P2Ul_moveT_properties h₀ h₁ w).1 t h₂

theorem hasDerivAt_i2P2Ul_moveG_param (w : List I2UlLetter) {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => i2P2Ul_moveG w s v) (i2P2Ul_moveT w t v) t := by
  obtain ⟨h₀,h₁,h₂⟩ := i2P2Ul_move_param_box ht
  exact (i2P2Ul_moveT_properties h₀ h₁ w).2.1 t h₂ v hv

theorem hasDerivAt_i2P2Ul_moveT_upper (a : I2UlLetter) (w : List I2UlLetter) {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (i2P2Ul_moveT (a::w) t)
      (i2P2Ul_moveKerDeriv a t v*i2P2Ul_moveG w t v+
        i2P2Ul_moveKer a t v*i2P2Ul_moveT w t v) v := by
  cases hZ : i2P2Ul_moveZero (a::w)
  case true => exact i2P2Ul_moveT_upper_zero hZ t v
  case false =>
    obtain ⟨h₀,h₁,h₂⟩ := i2P2Ul_move_param_box ht
    have h := i2P2Ul_moveT_properties h₀ h₁ w
    obtain ⟨_,hD,h₃⟩ := h.2.2
    obtain ⟨_,_,htop⟩ := i2P2Ul_moveT_step h₀ h₁ hD a w hZ h.1 h₃ h.2.1
    exact (htop t h₂ v hv).2.1

end QED.ThreeLoopD
