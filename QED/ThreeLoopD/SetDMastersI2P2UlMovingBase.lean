/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingKernel
public import QED.ThreeLoopD.SetDMastersI2P2UlMovingMajorant
import QED.Polylog.HPLCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moving-letter primitive recursion

The purely zero words use the usual logarithm normalization.
The majorant controls every other recursion step at the lower end
and gives differentiation in the angular upper endpoint.
-/

public section

open Set Real MeasureTheory Filter
open scoped Interval

namespace QED.ThreeLoopD

/-- Recognition of a word consisting only of zero letters. -/
@[expose] def i2P2Ul_moveZero : List I2UlLetter → Bool
  | [] => true
  | a::w => decide (a = .zero) && i2P2Ul_moveZero w

/-- Angular hyperlogarithm for the moving poles. -/
@[expose] noncomputable def i2P2Ul_moveG : List I2UlLetter → ℝ → ℝ → ℝ
  | [], _, _ => 1
  | a::w, t, v =>
    if i2P2Ul_moveZero (a::w) then log v ^ (w.length+1)/(Nat.factorial (w.length+1):ℝ)
    else ∫ y in Ioo 0 v, i2P2Ul_moveKer a t y*i2P2Ul_moveG w t y

@[simp] theorem i2P2Ul_moveG_nil (t v : ℝ) : i2P2Ul_moveG [] t v = 1 := rfl

theorem i2P2Ul_moveG_zeroWord {w : List I2UlLetter}
    (hw : i2P2Ul_moveZero w = true) (t v : ℝ) :
    i2P2Ul_moveG w t v = log v ^ w.length/(Nat.factorial w.length:ℝ) := by
  cases w <;> simp [i2P2Ul_moveG, hw]

theorem i2P2Ul_moveG_cons_of_false {a : I2UlLetter} {w : List I2UlLetter}
    (hw : i2P2Ul_moveZero (a::w) = false) (t v : ℝ) :
    i2P2Ul_moveG (a::w) t v = ∫ y in Ioo 0 v, i2P2Ul_moveKer a t y*i2P2Ul_moveG w t y :=
  by simp [i2P2Ul_moveG, hw]

theorem continuousOn_i2P2Ul_moveKer (a : I2UlLetter) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (i2P2Ul_moveKer a t) (Ioo 0 1) := by
  unfold i2P2Ul_moveKer
  exact (continuousOn_id.sub continuousOn_const).inv₀ (fun _ hv => i2P2Ul_moveKer_ne ht hv)

theorem i2P2Ul_moveKer_uniform {c t v : ℝ} (hc : 0 < c)
    (ht : t ∈ Ioo c 1) (hv : v ∈ Ioo (0:ℝ) 1) (a : I2UlLetter) :
    let K := 1+2/c^2
    |i2P2Ul_moveKer a t v| ≤ K*(1/v+1/(1-v)) ∧
      (a ≠ .zero → |i2P2Ul_moveKer a t v| ≤ K*(1/(1-v))) := by
  let K := 1+2/c^2
  have hK : 1 ≤ K := le_add_of_nonneg_right (div_nonneg two_pos.le (sq_nonneg c))
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h0 := one_div_pos.mpr hv.1
  have h1 := one_div_pos.mpr (sub_pos.mpr hv.2)
  have he : 1 ≤ 1/(1-v) := (one_le_div (sub_pos.mpr hv.2)).2 (by linarith [hv.1])
  have step : K*(1/(1-v)) ≤ K*(1/v+1/(1-v)) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h0.le) hK0
  by_cases ha : a = .zero
  · subst a
    rw [i2P2Ul_moveKer_fixed.1,abs_of_pos h0]
    refine ⟨?_,fun h => (h rfl).elim⟩
    exact (le_mul_of_one_le_left h0.le hK).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h1.le) hK0)
  by_cases hb : a = .one
  · subst a
    rw [i2P2Ul_moveKer_fixed.2,abs_neg,abs_of_pos h1]
    have h := le_mul_of_one_le_left h1.le hK
    exact ⟨h.trans step,fun _ => h⟩
  have ht0 := hc.trans ht.1
  have h := i2P2Ul_moveKer_ext_bound ha hb ⟨ht0,ht.2⟩ ⟨hv.1.le,hv.2.le⟩
  have hh : 2*(1-t)/t^2 ≤ 2/c^2 := by
    refine (div_le_div_of_nonneg_right (show 2*(1-t) ≤ 2 by linarith) (sq_nonneg t)).trans ?_
    exact div_le_div_of_nonneg_left two_pos.le (sq_pos_of_pos hc)
      (pow_le_pow_left₀ hc.le ht.1.le 2)
  have hb' : |i2P2Ul_moveKer a t v| ≤ K*(1/(1-v)) :=
    (h.trans hh).trans (show 2/c^2 ≤ K by unfold K; linarith)
      |>.trans (le_mul_of_one_le_right hK0 he)
  exact ⟨hb'.trans step,fun _ => hb'⟩

theorem i2P2Ul_moveG_zeroWord_bound (w : List I2UlLetter)
    (hw : i2P2Ul_moveZero w = true) :
    ∃ C ≥ 0, ∀ t v : ℝ, v ∈ Ioo 0 1 → |i2P2Ul_moveG w t v| ≤ C*(1/sqrt v) := by
  obtain ⟨A,hA,h⟩ := QED.Polylog.HPL.abs_log_pow_le w.length (δ := 1/2) (by norm_num)
  let N : ℝ := Nat.factorial w.length
  have hN : 0 < N := by unfold N; exact_mod_cast Nat.factorial_pos w.length
  refine ⟨A/N,div_nonneg hA hN.le,fun t v hv => ?_⟩
  rw [i2P2Ul_moveG_zeroWord hw,abs_div,abs_of_pos hN,abs_pow,one_div,sqrt_eq_rpow,
    ← rpow_neg hv.1.le,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h v ⟨hv.1,hv.2.le⟩) hN.le

private theorem i2P2Ul_move_step_bound {c : ℝ} (hc : 0 < c) (a : I2UlLetter)
    (w : List I2UlLetter) (h : i2P2Ul_moveZero (a::w) = false)
    (hIH : i2P2Ul_moveZero w = false → ∃ C ≥ 0, ∀ t ∈ Ioo c 1, ∀ v ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveG w t v| ≤ C*i2P2Ul_moveP v) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c 1, ∀ v ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveKer a t v*i2P2Ul_moveG w t v| ≤ C*i2P2Ul_moveP' v := by
  let K := 1+2/c^2
  have hK : 0 ≤ K := by unfold K; positivity
  cases hZ : i2P2Ul_moveZero w
  case true =>
    have ha : a ≠ .zero := by
      intro he
      simp [i2P2Ul_moveZero,hZ,he] at h
    obtain ⟨A,hA,hg⟩ := i2P2Ul_moveG_zeroWord_bound w hZ
    refine ⟨2*(K*A),by positivity,fun t ht v hv => ?_⟩
    rw [abs_mul]
    have hK' := (i2P2Ul_moveKer_uniform hc ht hv a).2 ha
    calc
      _ ≤ (K*(1/(1-v)))*(A*(1/sqrt v)) :=
        mul_le_mul hK' (hg t v hv) (abs_nonneg _)
          (mul_nonneg hK (one_div_nonneg.mpr (sub_nonneg.mpr hv.2.le)))
      _ = (K*A)*((1/sqrt v)*(1/(1-v))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (i2P2Ul_moveP'_dom hv)
        (mul_nonneg hK hA)).trans_eq (by ring)
  case false =>
    obtain ⟨A,hA,hg⟩ := hIH hZ
    refine ⟨2*(K*A),by positivity,fun t ht v hv => ?_⟩
    rw [abs_mul]
    have hK' := (i2P2Ul_moveKer_uniform hc ht hv a).1
    calc
      _ ≤ (K*(1/v+1/(1-v)))*(A*i2P2Ul_moveP v) :=
        mul_le_mul hK' (hg t ht v hv) (abs_nonneg _)
          (mul_nonneg hK (add_nonneg (one_div_nonneg.mpr hv.1.le)
            (one_div_nonneg.mpr (sub_nonneg.mpr hv.2.le))))
      _ = _ := by unfold i2P2Ul_moveP'; ring

private theorem i2P2Ul_moveG_zero_deriv (a : I2UlLetter) (w : List I2UlLetter)
    (hw : i2P2Ul_moveZero (a::w) = true) (t : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (i2P2Ul_moveG (a::w) t)
      (i2P2Ul_moveKer a t v*i2P2Ul_moveG w t v) v := by
  have hh : a = .zero ∧ i2P2Ul_moveZero w = true := by
    simpa [i2P2Ul_moveZero,Bool.and_eq_true] using hw
  obtain ⟨rfl,hw'⟩ := hh
  have he : i2P2Ul_moveG (.zero::w) t =
      fun y => log y ^ (w.length+1)/(Nat.factorial (w.length+1):ℝ) := by
    funext y
    exact i2P2Ul_moveG_zeroWord hw t y
  rw [he,i2P2Ul_moveKer_fixed.1,i2P2Ul_moveG_zeroWord hw']
  refine (((hasDerivAt_log hv.ne').pow (w.length+1)).div_const _).congr_deriv ?_
  simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
  have hN : (Nat.factorial w.length:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero w.length)
  have hn : (↑(w.length+1):ℝ) ≠ 0 := by positivity
  field_simp [hN,hv.ne',hn]

private theorem i2P2Ul_moveG_step {c : ℝ} (hc : 0 < c) (a : I2UlLetter) (w : List I2UlLetter)
    (hw : i2P2Ul_moveZero (a::w) = false)
    (hcW : ∀ t ∈ Ioo c 1, ContinuousOn (i2P2Ul_moveG w t) (Ioo 0 1))
    (hW : i2P2Ul_moveZero w = false → ∃ C ≥ 0, ∀ t ∈ Ioo c 1, ∀ v ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveG w t v| ≤ C*i2P2Ul_moveP v) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c 1, ∀ v ∈ Ioo (0:ℝ) 1,
      IntegrableOn (fun y => i2P2Ul_moveKer a t y*i2P2Ul_moveG w t y) (Ioo 0 v) ∧
      HasDerivAt (i2P2Ul_moveG (a::w) t)
        (i2P2Ul_moveKer a t v*i2P2Ul_moveG w t v) v ∧
      |i2P2Ul_moveG (a::w) t v| ≤ C*i2P2Ul_moveP v := by
  obtain ⟨C,hC,hb⟩ := i2P2Ul_move_step_bound hc a w hw hW
  refine ⟨C,hC,fun t ht v hv => ?_⟩
  let f (y : ℝ) := i2P2Ul_moveKer a t y*i2P2Ul_moveG w t y
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨hc.trans ht.1,ht.2⟩
  have hf : ContinuousOn f (Ioo 0 1) :=
    (continuousOn_i2P2Ul_moveKer a ht').mul (hcW t ht)
  have hS : Ioo (0:ℝ) v ⊆ Ioo 0 1 := fun _ h => ⟨h.1,h.2.trans hv.2⟩
  obtain ⟨hP,eP⟩ := integral_i2P2Ul_moveP' hv
  have hi : IntegrableOn f (Ioo 0 v) := by
    refine (hP.const_mul C).mono' ((hf.mono hS).aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun y hy => ?_))
    rw [Real.norm_eq_abs]
    exact hb t ht y (hS hy)
  refine ⟨hi,?_,?_⟩
  · have hd := intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv.1.le).2 hi)
      (hf.stronglyMeasurableAtFilter isOpen_Ioo v hv)
      (hf.continuousAt (isOpen_Ioo.mem_nhds hv))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv.1] with y (hy : 0 < y)
    rw [i2P2Ul_moveG_cons_of_false hw, intervalIntegral.integral_of_le hy.le,
      integral_Ioc_eq_integral_Ioo]
  · rw [i2P2Ul_moveG_cons_of_false hw, ← eP, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_mono_on hi.abs (hP.const_mul C) measurableSet_Ioo
        (fun y hy => hb t ht y (hS hy)))

private theorem i2P2Ul_moveG_properties {c : ℝ} (hc : 0 < c) (w : List I2UlLetter) :
    (∀ t ∈ Ioo c 1, ContinuousOn (i2P2Ul_moveG w t) (Ioo 0 1)) ∧
    (i2P2Ul_moveZero w = false → ∃ C ≥ 0, ∀ t ∈ Ioo c 1, ∀ v ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveG w t v| ≤ C*i2P2Ul_moveP v) := by
  induction w with
  | nil => exact ⟨fun _ _ => continuousOn_const,fun h => Bool.noConfusion h⟩
  | cons a w ih =>
    cases hZ : i2P2Ul_moveZero (a::w)
    case false =>
      obtain ⟨C,hC,h⟩ := i2P2Ul_moveG_step hc a w hZ ih.1 ih.2
      exact ⟨fun t ht v hv => (h t ht v hv).2.1.continuousAt.continuousWithinAt,
        fun _ => ⟨C,hC,fun t ht v hv => (h t ht v hv).2.2⟩⟩
    case true =>
      exact ⟨fun t _ v hv =>
        (i2P2Ul_moveG_zero_deriv a w hZ t hv.1).continuousAt.continuousWithinAt,
        fun h => Bool.noConfusion h⟩

theorem i2P2Ul_moveG_bound {c : ℝ} (hc : 0 < c) {w : List I2UlLetter}
    (hw : i2P2Ul_moveZero w = false) :
    ∃ C ≥ 0, ∀ t ∈ Ioo c 1, ∀ v ∈ Ioo (0:ℝ) 1,
      |i2P2Ul_moveG w t v| ≤ C*i2P2Ul_moveP v :=
  (i2P2Ul_moveG_properties hc w).2 hw

theorem continuousOn_i2P2Ul_moveG (w : List I2UlLetter) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (i2P2Ul_moveG w t) (Ioo 0 1) :=
  (i2P2Ul_moveG_properties (half_pos ht.1) w).1 t ⟨half_lt_self ht.1,ht.2⟩

theorem hasDerivAt_i2P2Ul_moveG_upper (a : I2UlLetter) (w : List I2UlLetter) {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (i2P2Ul_moveG (a::w) t)
      (i2P2Ul_moveKer a t v*i2P2Ul_moveG w t v) v := by
  cases hZ : i2P2Ul_moveZero (a::w)
  case true => exact i2P2Ul_moveG_zero_deriv a w hZ t hv.1
  case false =>
    have h := i2P2Ul_moveG_properties (half_pos ht.1) w
    obtain ⟨_,_,hh⟩ := i2P2Ul_moveG_step (half_pos ht.1) a w hZ h.1 h.2
    exact (hh t ⟨half_lt_self ht.1,ht.2⟩ v hv).2.1

theorem integrableOn_i2P2Ul_moveG_step (a : I2UlLetter) (w : List I2UlLetter) {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hw : i2P2Ul_moveZero (a::w) = false) :
    IntegrableOn (fun y => i2P2Ul_moveKer a t y*i2P2Ul_moveG w t y) (Ioo 0 v) := by
  have h := i2P2Ul_moveG_properties (half_pos ht.1) w
  obtain ⟨_,_,hh⟩ := i2P2Ul_moveG_step (half_pos ht.1) a w hw h.1 h.2
  exact (hh t ⟨half_lt_self ht.1,ht.2⟩ v hv).1

end QED.ThreeLoopD
