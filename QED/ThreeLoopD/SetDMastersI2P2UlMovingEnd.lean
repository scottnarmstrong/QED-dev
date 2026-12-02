/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingEndBounds
import QED.Polylog.ParamHPL
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Parameter calculus at the full angular endpoint

For words whose first letter differs from one, the full-interval bound
permits parameter differentiation and continuity from the left in the
angular endpoint.
-/

public section

open Set Real MeasureTheory Filter Topology

namespace QED.ThreeLoopD

private theorem i2P2Ul_move_full_step {c d : ℝ} (hc : 0 < c) (hd : d < 1)
    {a : I2UlLetter} (ha : a ≠ .one) (w : List I2UlLetter)
    (hw : i2P2Ul_moveZero (a::w) = false) {t : ℝ} (ht : t ∈ Ioo c d) :
    IntegrableOn (fun y => i2P2Ul_moveKer a t y*i2P2Ul_moveG w t y) (Ioo 0 1) ∧
    IntegrableOn (fun y => i2P2Ul_moveKerDeriv a t y*i2P2Ul_moveG w t y+
        i2P2Ul_moveKer a t y*i2P2Ul_moveT w t y) (Ioo 0 1) ∧
    HasDerivAt (fun s => i2P2Ul_moveG (a::w) s 1) (i2P2Ul_moveT (a::w) t 1) t := by
  let g (y s : ℝ) := i2P2Ul_moveKer a s y*i2P2Ul_moveG w s y
  let k (y s : ℝ) := i2P2Ul_moveKerDeriv a s y*i2P2Ul_moveG w s y+
    i2P2Ul_moveKer a s y*i2P2Ul_moveT w s y
  have ht' : Ioo c d ⊆ Ioo (0:ℝ) 1 := fun _ h => ⟨hc.trans h.1,h.2.trans hd⟩
  have hg (s : ℝ) (hs : s ∈ Ioo c d) : ContinuousOn (fun y => g y s) (Ioo 0 1) :=
    (continuousOn_i2P2Ul_moveKer a (ht' hs)).mul (continuousOn_i2P2Ul_moveG w (ht' hs))
  have hk : ContinuousOn (fun y => k y t) (Ioo 0 1) :=
    ((continuousOn_i2P2Ul_moveKerDeriv a (ht' ht)).mul
      (continuousOn_i2P2Ul_moveG w (ht' ht))).add
        ((continuousOn_i2P2Ul_moveKer a (ht' ht)).mul (continuousOn_i2P2Ul_moveT w (ht' ht)))
  obtain ⟨⟨A,_,hA⟩,⟨B,_,hB⟩⟩ := i2P2Ul_move_end_bounds hc hd ha w hw
  have hi : IntegrableOn (fun y => g y t) (Ioo 0 1) :=
    (integrableOn_i2P2Ul_moveRootDom.const_mul A).mono'
      ((hg t ht).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun y hy => by
        rw [Real.norm_eq_abs]
        exact hA t ht y hy))
  have hf := QED.Polylog.ParamHPL.hasDerivAt_setIntegral_param
    (g := g) (g' := k) measurableSet_Ioo ht
    (fun s hs => (hg s hs).aestronglyMeasurable measurableSet_Ioo) hi
    (hk.aestronglyMeasurable measurableSet_Ioo) one_pos
    (integrableOn_i2P2Ul_moveRootDom.const_mul B) (fun y hy s hs _ => hB s hs y hy)
    (fun y hy s hs => (hasDerivAt_i2P2Ul_moveKer a (ht' hs) hy).mul
      (hasDerivAt_i2P2Ul_moveG_param w (ht' hs) hy))
  refine ⟨hi,hf.1,?_⟩
  simp_rw [i2P2Ul_moveG_cons_of_false hw,i2P2Ul_moveT_cons_of_false hw]
  exact hf.2

private theorem i2P2Ul_move_full_at {a : I2UlLetter} (ha : a ≠ .one) (w : List I2UlLetter)
    (hw : i2P2Ul_moveZero (a::w) = false) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun y => i2P2Ul_moveKer a t y*i2P2Ul_moveG w t y) (Ioo 0 1) ∧
    IntegrableOn (fun y => i2P2Ul_moveKerDeriv a t y*i2P2Ul_moveG w t y+
        i2P2Ul_moveKer a t y*i2P2Ul_moveT w t y) (Ioo 0 1) ∧
    HasDerivAt (fun s => i2P2Ul_moveG (a::w) s 1) (i2P2Ul_moveT (a::w) t 1) t :=
  i2P2Ul_move_full_step (half_pos ht.1) (d := (1+t)/2) (by linarith [ht.2]) ha w hw
    ⟨half_lt_self ht.1,by linarith [ht.2]⟩

theorem integrableOn_i2P2Ul_move_full {a : I2UlLetter} (ha : a ≠ .one) (w : List I2UlLetter)
    (hw : i2P2Ul_moveZero (a::w) = false) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun y => i2P2Ul_moveKer a t y*i2P2Ul_moveG w t y) (Ioo 0 1) ∧
    IntegrableOn (fun y => i2P2Ul_moveKerDeriv a t y*i2P2Ul_moveG w t y+
        i2P2Ul_moveKer a t y*i2P2Ul_moveT w t y) (Ioo 0 1) :=
  ⟨(i2P2Ul_move_full_at ha w hw ht).1,(i2P2Ul_move_full_at ha w hw ht).2.1⟩

theorem hasDerivAt_i2P2Ul_moveG_param_one (w : List I2UlLetter)
    (hw : w.headD .zero ≠ .one) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => i2P2Ul_moveG w s 1) (i2P2Ul_moveT w t 1) t := by
  cases w with
  | nil => exact hasDerivAt_const _ _
  | cons a w =>
    cases hZ : i2P2Ul_moveZero (a::w)
    case false => exact (i2P2Ul_move_full_at hw w hZ ht).2.2
    case true =>
      simp_rw [i2P2Ul_moveG_zeroWord hZ,i2P2Ul_moveT_zeroWord hZ]
      exact hasDerivAt_const _ _

private theorem tendsto_i2P2Ul_full_primitive {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    Tendsto (fun v => ∫ y in Ioo 0 v, f y) (𝓝[<] 1) (𝓝 (∫ y in Ioo 0 1, f y)) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hf
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hc
  have h := (hc 1 ⟨zero_le_one,le_rfl⟩).tendsto
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at h
  have hmem : Ioo (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hs : Icc (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := mem_of_superset hmem Ioo_subset_Icc_self
  have h' := h.mono_left (nhdsWithin_le_iff.2 hs)
  refine h'.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
  rw [intervalIntegral.integral_of_le hv.1.le,integral_Ioc_eq_integral_Ioo]

theorem tendsto_i2P2Ul_moveG_upper_one (w : List I2UlLetter)
    (hw : w.headD .zero ≠ .one) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (i2P2Ul_moveG w t) (𝓝[<] 1) (𝓝 (i2P2Ul_moveG w t 1)) := by
  cases w with
  | nil => exact tendsto_const_nhds
  | cons a w =>
    cases hZ : i2P2Ul_moveZero (a::w)
    case true =>
      have e : i2P2Ul_moveG (a::w) t = fun v =>
          log v ^ (a::w).length/(Nat.factorial (a::w).length:ℝ) :=
        funext (i2P2Ul_moveG_zeroWord hZ t)
      rw [e]
      exact (((continuousAt_log one_ne_zero).pow _).div_const _).tendsto.mono_left
        nhdsWithin_le_nhds
    case false =>
      simpa only [show i2P2Ul_moveG (a::w) t =
        fun v => ∫ y in Ioo 0 v, i2P2Ul_moveKer a t y*i2P2Ul_moveG w t y from
          funext (i2P2Ul_moveG_cons_of_false hZ t)] using
        tendsto_i2P2Ul_full_primitive (integrableOn_i2P2Ul_move_full (a := a) hw w hZ ht).1

theorem tendsto_i2P2Ul_moveT_upper_one (w : List I2UlLetter)
    (hw : w.headD .zero ≠ .one) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (i2P2Ul_moveT w t) (𝓝[<] 1) (𝓝 (i2P2Ul_moveT w t 1)) := by
  cases w with
  | nil => exact tendsto_const_nhds
  | cons a w =>
    cases hZ : i2P2Ul_moveZero (a::w)
    case true => rw [show i2P2Ul_moveT (a::w) t = fun _ => 0 from
                     funext (i2P2Ul_moveT_zeroWord hZ t)]
                 exact tendsto_const_nhds
    case false =>
      simpa only [show i2P2Ul_moveT (a::w) t =
        fun v => ∫ y in Ioo 0 v, i2P2Ul_moveKerDeriv a t y*i2P2Ul_moveG w t y+
          i2P2Ul_moveKer a t y*i2P2Ul_moveT w t y from
            funext (i2P2Ul_moveT_cons_of_false hZ t)] using
        tendsto_i2P2Ul_full_primitive (integrableOn_i2P2Ul_move_full (a := a) hw w hZ ht).2

end QED.ThreeLoopD
