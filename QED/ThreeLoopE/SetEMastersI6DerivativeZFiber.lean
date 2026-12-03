/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeChart
public import QED.ThreeLoopE.SetEMastersI6DerivativeLogPrimitives
import QED.Polylog.Deriv
import QED.Polylog.ExtraIntegrals

/-!
# The bounded logarithmic fiber in the derivative chart

Every factor containing z is affine. The product of logarithms is a
finite sum of shifted logarithm pairs. Integrating the dilogarithm by
parts uses the same shifted logarithms against two positive reciprocals.
-/

public section

open Set Real MeasureTheory QED.Polylog
open scoped BigOperators

namespace QED.ThreeLoopE

/-- Shifts in the first logarithm. -/
@[expose] def i6ZLShift (w : ℝ) : Fin 4 → ℝ := ![w, 1 - w, 0, 1]

/-- Multiplicities in the first logarithm. -/
@[expose] def i6ZLSign : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- Shifts in the z-dependent part of the second logarithm. -/
@[expose] def i6ZPShift (w : ℝ) : Fin 3 → ℝ := ![1, w, 1 - w]

/-- Multiplicities in the z-dependent part of the second logarithm. -/
@[expose] def i6ZPSign : Fin 3 → ℝ := ![2, -1, -1]

/-- The z-dependent part of the second logarithm. -/
@[expose] noncomputable def i6DerivPZ (w z : ℝ) : ℝ :=
  2 * log (1 + z) - log (z + w) - log (z + 1 - w)

/-- The elementary bounded moment of the first logarithm. -/
@[expose] noncomputable def i6ZLogMoment (w h : ℝ) : ℝ :=
  ∑ i : Fin 4, i6ZLSign i *
    (i6LinearLogPrim (h + i6ZLShift w i) - i6LinearLogPrim (i6ZLShift w i))

/-- The evaluated moment of a product of two shifted logarithms. -/
@[expose] noncomputable def i6ZLogPairMoment (a b h : ℝ) : ℝ :=
  if a = b then i6LinearLogSqPrim (h + a) - i6LinearLogSqPrim a
  else if b < a then
    i6LinearLogPairPrim (a - b) (h + b) - i6LinearLogPairPrim (a - b) b
  else
    i6LinearLogPairPrim (b - a) (h + a) - i6LinearLogPairPrim (b - a) a

/-- The bounded moment of the two logarithms. -/
@[expose] noncomputable def i6ZProductMoment (w h : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 3, (i6ZLSign i * i6ZPSign j) *
    i6ZLogPairMoment (i6ZLShift w i) (i6ZPShift w j) h

/-- The bounded moment of the first logarithm against a positive reciprocal. -/
@[expose] noncomputable def i6ZDivMoment (w b h : ℝ) : ℝ :=
  ∑ i : Fin 4, i6ZLSign i *
    (i6LinearLogDivPrim (i6ZLShift w i) b h - i6LinearLogDivPrim (i6ZLShift w i) b 0)

/-- The bounded moment of the dilogarithm. -/
@[expose] noncomputable def i6ZDilogMoment (w h : ℝ) : ℝ :=
  h * Li₂ (i6DerivZ w h) + 2 * i6ZLogMoment w h -
    w * i6ZDivMoment w w h - (1 - w) * i6ZDivMoment w (1 - w) h

private theorem i6_zShifts_nonneg {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) :
    (∀ i, 0 ≤ i6ZLShift w i) ∧ (∀ j, 0 ≤ i6ZPShift w j) := by
  have hw0 := hw.1.le
  have hw1 : 0 ≤ 1 - w := by linarith [hw.2]
  constructor <;> intro i <;> fin_cases i <;> first | exact hw0 | exact hw1 | norm_num [i6ZLShift,
    i6ZPShift]

/-- The first logarithm is the sum of four shifted logarithms. -/
theorem i6_derivL_eq_logs {w z : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hz : 0 < z) :
    i6DerivL w z = ∑ i : Fin 4, i6ZLSign i * log (z + i6ZLShift w i) := by
  have hw0 := hw.1
  have hz1 : 0 < z + 1 - w := by linarith [hw.2]
  unfold i6DerivL i6DerivH
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) hz1.ne',
    log_mul hz.ne' (by positivity)]
  simp [Fin.sum_univ_four, i6ZLSign, i6ZLShift]
  rw [show z + 1 - w = z + (1 - w) by ring]
  ring

private theorem i6_derivPZ_eq_logs (w z : ℝ) :
    i6DerivPZ w z = ∑ j : Fin 3, i6ZPSign j * log (z + i6ZPShift w j) := by
  simp [Fin.sum_univ_three, i6DerivPZ, i6ZPSign, i6ZPShift]
  rw [show z + 1 - w = z + (1 - w) by ring, add_comm 1 z]
  ring

private theorem i6_integral_logPair_value {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) :
    (∫ z in Ioo (0 : ℝ) h, log (z + a) * log (z + b)) = i6ZLogPairMoment a b h := by
  unfold i6ZLogPairMoment
  rcases lt_trichotomy b a with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne', ite_eq_left hlt, i6_integral_linearLogPair_of_lt hb hlt hh]
  · rw [ite_eq_left rfl, i6_integral_linearLogPair_same ha hh]
  · rw [ite_eq_right hgt.ne, ite_eq_right hgt.not_gt]
    simpa only [mul_comm] using i6_integral_linearLogPair_of_lt ha hgt hh

/-- The first logarithm is absolutely integrable and its bounded moment is elementary. -/
theorem i6_integral_zLog {w h : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hh : 0 < h) :
    IntegrableOn (i6DerivL w) (Ioo 0 h) ∧
      (∫ z in Ioo (0 : ℝ) h, i6DerivL w z) = i6ZLogMoment w h := by
  let f (i : Fin 4) (z : ℝ) := i6ZLSign i * log (z + i6ZLShift w i)
  have he (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) h) : i6DerivL w z = ∑ i : Fin 4, f i z :=
    i6_derivL_eq_logs hw hz.1
  have hf (i : Fin 4) : IntegrableOn (f i) (Ioo 0 h) :=
    ((i6_linearLog_integrable (i6ZLShift w i) h).1.mono_set Ioo_subset_Ioc_self).const_mul _
  have hi : IntegrableOn (fun z => ∑ i : Fin 4, f i z) (Ioo 0 h) :=
    integrable_finsetSum _ (fun i _ => hf i)
  refine ⟨hi.congr_fun
    (fun z hz => (he z hz).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_finsetSum _ (fun i _ => hf i)]
  unfold i6ZLogMoment f
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, i6_integral_linearLog ((i6_zShifts_nonneg hw).1 i) hh]

/-- The product of the logarithms has the indicated finite sum of shifted moments. -/
theorem i6_integral_zProduct {w h : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hh : 0 < h) :
    IntegrableOn (fun z => i6DerivL w z * i6DerivPZ w z) (Ioo 0 h) ∧
      (∫ z in Ioo (0 : ℝ) h, i6DerivL w z * i6DerivPZ w z) = i6ZProductMoment w h := by
  let f (i : Fin 4) (j : Fin 3) (z : ℝ) :=
    (i6ZLSign i * i6ZPSign j) * (log (z + i6ZLShift w i) * log (z + i6ZPShift w j))
  obtain ⟨hs, hp⟩ := i6_zShifts_nonneg hw
  have hf (i : Fin 4) (j : Fin 3) : IntegrableOn (f i j) (Ioo 0 h) :=
    ((i6_linearLogPair_integrable (hs i) (hp j) hh).1.mono_set Ioo_subset_Ioc_self).const_mul _
  have he (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) h) :
      i6DerivL w z * i6DerivPZ w z = ∑ i : Fin 4, ∑ j : Fin 3, f i j z := by
    rw [i6_derivL_eq_logs hw hz.1, i6_derivPZ_eq_logs, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    ring
  have hi (i : Fin 4) := integrable_finsetSum _ (fun j (_ : j ∈ Finset.univ) => hf i j)
  have hfi : IntegrableOn (fun z => ∑ i : Fin 4, ∑ j : Fin 3, f i j z) (Ioo 0 h) :=
    integrable_finsetSum _ (fun i _ => hi i)
  refine ⟨hfi.congr_fun
    (fun z hz => (he z hz).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_finsetSum _ (fun i _ => hi i)]
  unfold i6ZProductMoment
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hf i j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [integral_const_mul, i6_integral_logPair_value (hs i) (hp j) hh]

/-- The first logarithm against a reciprocal is integrable even at the zero endpoint. -/
theorem i6_integral_zDiv {w b h : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hb : 0 < b) (hh : 0 < h) :
    IntegrableOn (fun z => i6DerivL w z / (z + b)) (Ioo 0 h) ∧
      (∫ z in Ioo (0 : ℝ) h, i6DerivL w z / (z + b)) = i6ZDivMoment w b h := by
  let f (i : Fin 4) (z : ℝ) := i6ZLSign i * (log (z + i6ZLShift w i) / (z + b))
  have hs := (i6_zShifts_nonneg hw).1
  have hI (i : Fin 4) := i6_integral_linearLogDiv (hs i) hb hh
  have hf (i : Fin 4) : IntegrableOn (f i) (Ioo 0 h) :=
    ((hI i).1.1.mono_set Ioo_subset_Ioc_self).const_mul _
  have he (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) h) :
      i6DerivL w z / (z + b) = ∑ i : Fin 4, f i z := by
    rw [i6_derivL_eq_logs hw hz.1, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    ring
  have hi : IntegrableOn (fun z => ∑ i : Fin 4, f i z) (Ioo 0 h) :=
    integrable_finsetSum _ (fun i _ => hf i)
  refine ⟨hi.congr_fun
    (fun z hz => (he z hz).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_finsetSum _ (fun i _ => hf i)]
  unfold i6ZDivMoment f
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, (hI i).2]

private theorem i6_Z_bounds {w z : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hz : 0 ≤ z) :
    i6DerivZ w z ∈ Ioc (0 : ℝ) 1 := by
  have hw0 := hw.1
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have hW : 0 < i6DerivW w := mul_pos hw0 hw1
  have hH : 0 < i6DerivH w z := by rw [i6_derivH_expand]; positivity
  unfold i6DerivZ
  refine ⟨div_pos hW hH, (div_le_one hH).2 ?_⟩
  rw [i6_derivH_expand]
  exact le_add_of_nonneg_left (by positivity)

private theorem i6_Z_dilogContinuousOn {w h : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) :
    ContinuousOn (fun z => Li₂ (i6DerivZ w z)) (Icc 0 h) := by
  refine continuousOn_Li₂.comp ?_ ?_
  · unfold i6DerivZ
    refine continuousOn_const.div (by unfold i6DerivH; fun_prop) ?_
    have hw0 := hw.1
    have hw1 : 0 < 1 - w := by linarith [hw.2]
    have hW : 0 < i6DerivW w := mul_pos hw0 hw1
    intro z hz
    rw [i6_derivH_expand]
    have hz0 := hz.1
    positivity
  · intro z hz
    have b := i6_Z_bounds hw hz.1
    exact ⟨by linarith [b.1], b.2⟩

private theorem i6_Z_dilog_deriv {w z : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hz : 0 < z) :
    HasDerivAt (fun z => Li₂ (i6DerivZ w z))
      (-(i6DerivL w z / (z + w)) - i6DerivL w z / (z + (1 - w))) z := by
  have hw0 := hw.1
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have hW : 0 < i6DerivW w := mul_pos hw0 hw1
  have hz1 : 0 < z + 1 - w := by linarith
  have H := mul_pos (show 0 < z + w by positivity) hz1
  have hu : i6DerivZ w z < 1 := by
    unfold i6DerivZ
    apply (div_lt_one H).2
    change i6DerivW w < i6DerivH w z
    rw [i6_derivH_expand]
    exact lt_add_of_pos_left _ (by positivity)
  have he : 1 - i6DerivZ w z = z * (z + 1) / i6DerivH w z := by
    unfold i6DerivZ
    rw [i6_derivH_expand]
    have h0 : 0 < z * (z + 1) + i6DerivW w := by positivity
    field_simp
    ring
  have hD : HasDerivAt (i6DerivH w) ((2 * z) + 1) z := by
    unfold i6DerivH
    refine (((hasDerivAt_id' z).add_const w).fun_mul
      (((hasDerivAt_id' z).add_const 1).sub_const w)).congr_deriv ?_
    ring
  have hd := (hasDerivAt_const z (i6DerivW w)).fun_div hD H.ne'
  have h := (hasDerivAt_Li₂' ⟨(i6_Z_bounds hw hz.le).1, hu⟩).comp z hd
  refine h.congr_deriv ?_
  rw [he, ← log_inv, inv_div]
  unfold i6DerivZ i6DerivL i6DerivH
  field_simp
  ring

/-- The dilogarithm fiber reduces to an endpoint and three logarithmic moments. -/
theorem i6_integral_zDilog {w h : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hh : 0 < h) :
    IntegrableOn (fun z => Li₂ (i6DerivZ w z)) (Ioo 0 h) ∧
      (∫ z in Ioo (0 : ℝ) h, Li₂ (i6DerivZ w z)) = i6ZDilogMoment w h := by
  have hw0 := hw.1
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  let S (z : ℝ) := Li₂ (i6DerivZ w z)
  have hS : ContinuousOn S (Icc 0 h) := i6_Z_dilogContinuousOn hw
  have hi : IntegrableOn S (Ioo 0 h) :=
    (hS.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨hL, vL⟩ := i6_integral_zLog hw hh
  obtain ⟨hD, vD⟩ := i6_integral_zDiv hw hw0 hh
  obtain ⟨hE, vE⟩ := i6_integral_zDiv hw hw1 hh
  let f (z : ℝ) := S z - 2 * i6DerivL w z + w * (i6DerivL w z / (z + w)) +
    (1 - w) * (i6DerivL w z / (z + (1 - w)))
  have hf : IntegrableOn f (Ioo 0 h) :=
    (((hi.sub (hL.const_mul 2)).add (hD.const_mul w)).add (hE.const_mul (1 - w)))
  have hfd (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) h) :
      HasDerivAt (fun z => z * S z) (f z) z := by
    refine ((hasDerivAt_id' z).fun_mul (i6_Z_dilog_deriv hw hz.1)).congr_deriv ?_
    have hz0 := hz.1
    unfold f
    field_simp
    ring
  have hfI : IntervalIntegrable f volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hh.le).2 hf
  have he : (∫ z in Ioo (0 : ℝ) h, f z) = h * S h := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le
        (continuousOn_id.mul hS) hfd hfI]
    simp only [Pi.mul_apply, id_eq, zero_mul, sub_zero]
  have e1 := integral_add ((hi.sub (hL.const_mul 2)).add (hD.const_mul w))
    (hE.const_mul (1 - w))
  have e2 := integral_add (hi.sub (hL.const_mul 2)) (hD.const_mul w)
  have e3 := integral_sub hi (hL.const_mul 2)
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3
  unfold f at he
  rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_const_mul, vL, vD, vE] at he
  refine ⟨hi, ?_⟩
  unfold i6ZDilogMoment
  change (∫ z in Ioo (0 : ℝ) h, S z) =
    h * S h + 2 * i6ZLogMoment w h - w * i6ZDivMoment w w h - (1 - w) * i6ZDivMoment w (1 - w) h
  linarith only [he]

/-- The scale-dependent dilogarithm in terms of two logarithmic reciprocal moments. -/
theorem i6_Z_dilog_eq_moments {w h : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hh : 0 < h) :
    Li₂ (i6DerivZ w h) = π ^ 2 / 6 - i6ZDivMoment w w h - i6ZDivMoment w (1 - w) h := by
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  obtain ⟨hD, eD⟩ := i6_integral_zDiv hw hw.1 hh
  obtain ⟨hE, eE⟩ := i6_integral_zDiv hw hw1 hh
  let f (z : ℝ) := -(i6DerivL w z / (z + w)) - i6DerivL w z / (z + (1 - w))
  have hi : IntegrableOn f (Ioo 0 h) := hD.neg.sub hE
  have hd (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) h) :
      HasDerivAt (fun z => Li₂ (i6DerivZ w z)) (f z) z := by
    refine (i6_Z_dilog_deriv hw hz.1).congr_deriv ?_
    unfold f
    ring
  have e : (∫ z in Ioo (0 : ℝ) h, f z) = Li₂ (i6DerivZ w h) - Li₂ (i6DerivZ w 0) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le
        (i6_Z_dilogContinuousOn hw) hd
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hh.le |>.2 hi)]
  have he : i6DerivZ w 0 = 1 := by
    unfold i6DerivZ i6DerivW i6DerivH
    simp [hw.1.ne', hw1.ne']
  change (∫ z : ℝ, (-(fun z => i6DerivL w z / (z + w)) -
    (fun z => i6DerivL w z / (z + (1 - w)))) z ∂volume.restrict (Ioo 0 h)) = _ at e
  have es := integral_sub hD.neg hE
  simp only [Pi.neg_apply] at es
  rw [integral_neg, eD, eE] at es
  simp only [Pi.sub_apply, Pi.neg_apply] at e
  rw [es, he, Li₂_one] at e
  linarith only [e]

end QED.ThreeLoopE
