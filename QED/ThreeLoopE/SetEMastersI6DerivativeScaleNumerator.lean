/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeScaleMoments
public import QED.ThreeLoopE.SetEMastersI6DerivativeTwo
import QED.Polylog.Basic

/-!
# The two coefficients of the compact scale numerator

The two bounded logarithms and the dilogarithm fiber are combined with
the evaluated share logarithm. All operations here are on rational
coefficients and finite words.
-/

public section

open MeasureTheory Set Real QED.Polylog QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

open I6MovingLetter (zero one negShare negInvShare)
open I6PeriodExpr I6AffineExpr

/-- Order of the physical shifts. -/
@[expose] def i6ScaleShiftRank : I6MovingLetter → ℕ
  | zero => 0
  | negShare => 1
  | negInvShare => 2
  | one => 3

private theorem i6_scaleShift_lt {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2))
    {a b : I6MovingLetter} (h : i6ScaleShiftRank a < i6ScaleShiftRank b) :
    i6ScaleShift w a < i6ScaleShift w b := by
  cases a <;> cases b <;> simp [i6ScaleShiftRank] at h <;> simp only [i6ScaleShift] <;>
    linarith [hw.1,hw.2]

private theorem i6_pairMoment_comm (a b h : ℝ) :
    i6ZLogPairMoment a b h = i6ZLogPairMoment b a h := by
  rcases lt_trichotomy a b with hl | rfl | hg
  · simp [i6ZLogPairMoment, hl, hl.ne, hl.ne', not_lt_of_ge hl.le]
  · rfl
  · simp [i6ZLogPairMoment, hg, hg.ne, hg.ne', not_lt_of_ge hg.le]

/-- The product moment for an unordered pair of shifts. -/
@[expose] def i6ScalePair (a b : I6MovingLetter) : I6AffineExpr :=
  if a = b then i6ScaleSquare a
  else if i6ScaleShiftRank b < i6ScaleShiftRank a then i6ScaleCross a b
  else i6ScaleCross b a

private theorem i6_atScale_pair {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (a b : I6MovingLetter) :
    atScale s t (i6ScalePair a b) =
      i6ZLogPairMoment (i6ScaleShift (i6ShareOfOdds s) a)
        (i6ScaleShift (i6ShareOfOdds s) b) (i6ScaleOfUnit t) := by
  by_cases hab : a = b
  · subst b
    simpa [i6ScalePair] using i6_atScale_square hs ht a
  unfold i6ScalePair
  rw [ite_eq_right hab]
  have hw := i6_shareOfOdds_mem hs
  split
  next h => exact i6_atScale_cross hs ht (i6_scaleShift_lt hw h)
  next h =>
    have he : i6ScaleShiftRank a ≠ i6ScaleShiftRank b := by
      cases a <;> cases b <;> simp_all [i6ScaleShiftRank]
    rw [i6_pairMoment_comm]
    exact i6_atScale_cross hs ht (i6_scaleShift_lt hw ((le_of_not_gt h).lt_of_ne he))

/-- The logarithm primitive with its lower endpoint subtracted. -/
@[expose] def i6ScaleLogDelta (a : I6MovingLetter) : I6AffineExpr :=
  plus (i6ScaleLogPrim a) (scale (-1) (i6ScaleLogPrim0 a), [])

/-- Affine word representation of the first logarithm moment. -/
@[expose] def i6ScaleLMoment : I6AffineExpr :=
  plus (plus (i6ScaleLogDelta negShare) (i6ScaleLogDelta negInvShare))
    (plus (smul (-1) (i6ScaleLogDelta zero)) (smul (-1) (i6ScaleLogDelta one)))

private theorem i6_atScale_delta {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (a : I6MovingLetter) :
    atScale s t (i6ScaleLogDelta a) =
      i6LinearLogPrim (i6ScaleOfUnit t + i6ScaleShift (i6ShareOfOdds s) a) -
        i6LinearLogPrim (i6ScaleShift (i6ShareOfOdds s) a) := by
  rw [i6ScaleLogDelta, atScale_plus, i6_atScale_logPrim hs ht]
  have he (P : I6PeriodExpr) : atScale s t (P, []) = value (i6ShareOfOdds s) s t P :=
    by simp [atScale, value]
  simp [he, value_scale, i6_value_logPrim0 hs, sub_eq_add_neg]

private theorem i6_atScale_LMoment {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    atScale s t i6ScaleLMoment = i6ZLogMoment (i6ShareOfOdds s) (i6ScaleOfUnit t) := by
  simp only [i6ScaleLMoment, atScale_plus, atScale_smul, i6_atScale_delta hs ht,
    i6ZLogMoment, Fin.sum_univ_succ, Fin.sum_univ_zero, i6ZLShift, i6ZLSign, i6ScaleShift,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  push_cast
  ring

/-- The product moment against the three weighted shifts. -/
@[expose] def i6ScaleProductRow (a : I6MovingLetter) : I6AffineExpr :=
  plus (smul 2 (i6ScalePair a one))
    (plus (smul (-1) (i6ScalePair a negShare)) (smul (-1) (i6ScalePair a negInvShare)))

/-- Affine word representation of the product moment. -/
@[expose] def i6ScalePMoment : I6AffineExpr :=
  plus (plus (i6ScaleProductRow negShare) (i6ScaleProductRow negInvShare))
    (plus (smul (-1) (i6ScaleProductRow zero)) (smul (-1) (i6ScaleProductRow one)))

private theorem i6_atScale_PMoment {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    atScale s t i6ScalePMoment = i6ZProductMoment (i6ShareOfOdds s) (i6ScaleOfUnit t) := by
  simp only [i6ScalePMoment, i6ScaleProductRow, atScale_plus, atScale_smul, i6_atScale_pair hs ht,
    i6ZProductMoment, Fin.sum_univ_succ, Fin.sum_univ_zero, i6ZLShift, i6ZLSign,
    i6ZPShift, i6ZPSign,
    i6ScaleShift, Matrix.cons_val_zero, Matrix.cons_val_succ]
  push_cast
  ring

/-- The first logarithm prefixed by a shift differential. -/
@[expose] def i6ScaleDivL (a : I6MovingLetter) : I6PeriodExpr :=
  i6ScalePrefix a (i6ScaleLog negShare) ++ i6ScalePrefix a (i6ScaleLog negInvShare) ++
    scale (-1) (i6ScalePrefix a (i6ScaleLog zero)) ++ scale (-1) (i6ScalePrefix a (i6ScaleLog one))

private theorem i6_value_scaleDivL {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    {a : I6MovingLetter} (ha : a ≠ zero) :
    value (i6ShareOfOdds s) s t (i6ScaleDivL a) =
      i6ZDivMoment (i6ShareOfOdds s) (i6ScaleShift (i6ShareOfOdds s) a) (i6ScaleOfUnit t) := by
  have hw := i6_shareOfOdds_mem hs
  have hh := i6_scaleOfUnit_pos ht
  have hb := i6_scaleShift_pos hw ha
  have e (b : I6MovingLetter) :=
    (i6_integral_linearLogDiv (i6_scaleShift_nonneg hw b) hb hh).2
  simp only [i6ScaleDivL, value_append, value_scale, i6_value_scaleLogDiv hs ht _ ha]
  rw [e negShare, e negInvShare, e zero, e one]
  simp only [i6ZDivMoment, Fin.sum_univ_succ, Fin.sum_univ_zero, i6ZLShift, i6ZLSign,
    Matrix.cons_val_zero, Matrix.cons_val_succ, i6ScaleShift]
  push_cast
  ring

/-- The constant zeta-two period. -/
@[expose] def i6ScaleZetaTwo : I6PeriodExpr :=
  [{coefficient := -1, constants := [[zero,one]]}]

private theorem i6_value_zetaTwo (r s t : ℝ) : value r s t i6ScaleZetaTwo = π ^ 2 / 6 := by
  simp [i6ScaleZetaTwo, value, I6PeriodTerm.value, I6PeriodTerm.scaleCoefficient,
    i6MovingHPL, i6_movingReg_zetaTwo]

/-- Affine word representation of the dilogarithm moment. -/
@[expose] def i6ScaleDMoment : I6AffineExpr :=
  let D := i6ScaleDivL negShare
  let E := i6ScaleDivL negInvShare
  plus (smul 2 i6ScaleLMoment)
    (scale (-1) (i6WeightShift negShare D) ++ scale (-1) (i6WeightShift negInvShare E),
      i6ScaleZetaTwo ++ scale (-1) D ++ scale (-1) E)

private theorem i6_atScale_DMoment {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    atScale s t i6ScaleDMoment = i6ZDilogMoment (i6ShareOfOdds s) (i6ScaleOfUnit t) := by
  simp only [i6ScaleDMoment, atScale_plus, atScale_smul, i6_atScale_LMoment hs ht]
  unfold atScale i6ZDilogMoment
  rw [i6_Z_dilog_eq_moments (i6_shareOfOdds_mem hs) (i6_scaleOfUnit_pos ht)]
  simp only [value_append, value_scale, i6_value_weightShift, i6_value_zetaTwo,
    i6_value_scaleDivL hs ht (show negShare ≠ zero by decide),
    i6_value_scaleDivL hs ht (show negInvShare ≠ zero by decide), i6ScaleShift]
  push_cast
  ring

/-- The integrated share weight. -/
@[expose] def i6ScaleJ : I6PeriodExpr := [{coefficient := -2, shareWord := [zero]}]

private theorem i6_value_scaleJ {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    value (i6ShareOfOdds s) s t i6ScaleJ = i6DerivJ (i6ShareOfOdds s) := by
  have hs0 := hs.1
  have hp : 0 < 1 + s := by positivity
  have he : i6DerivOdds (i6ShareOfOdds s) = s := by
    unfold i6DerivOdds i6ShareOfOdds
    have he : 1 - s / (1 + s) = (1 + s)⁻¹ := by field_simp; ring
    rw [he]
    field_simp
  simp [i6ScaleJ, value, I6PeriodTerm.value, I6PeriodTerm.scaleCoefficient, i6MovingHPL,
    I6MovingLetter.fixed, QED.Polylog.HPL.AllZero, i6DerivJ, he]

/-- The factor containing the outer scale in the logarithmic companion. -/
@[expose] def i6ScalePH : I6PeriodExpr :=
  i6ScaleLog0 negShare ++ i6ScaleLog0 negInvShare ++ scale 3 (i6ScaleLog negShare) ++
    scale 3 (i6ScaleLog negInvShare) ++ scale (-4) (i6ScaleLog zero)

private theorem i6_value_scalePH {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    value (i6ShareOfOdds s) s t i6ScalePH = i6DerivPH (i6ShareOfOdds s) (i6ScaleOfUnit t) := by
  let w := i6ShareOfOdds s
  let h := i6ScaleOfUnit t
  have hw : 0 < w := (i6_shareOfOdds_mem hs).1
  have he : 0 < 1 - w := by linarith [(i6_shareOfOdds_mem hs).2]
  have hh : 0 < h := i6_scaleOfUnit_pos ht
  have hw' : 0 < h + w := add_pos hh hw
  have he' : 0 < h + 1 - w := by linarith
  have hH : 0 < i6DerivH w h := mul_pos hw' he'
  have hW : 0 < i6DerivW w := mul_pos hw he
  unfold i6DerivPH
  change _ = log (i6DerivW w * i6DerivH w h ^ 3 / h ^ 4)
  rw [log_div (mul_pos hW (pow_pos hH _)).ne' (pow_pos hh _).ne',
    log_mul hW.ne' (pow_pos hH _).ne']
  have a : log (i6DerivW w) = log w + log (1 - w) := log_mul hw.ne' he.ne'
  have b : log (i6DerivH w h) = log (h + w) + log (h + 1 - w) := log_mul hw'.ne' he'.ne'
  simp only [i6ScalePH, value_append, value_scale, i6_value_scaleLog0 hs, i6_value_scaleLog hs ht,
    i6ScaleShift, add_zero, log_pow, a, b]
  push_cast
  dsimp only [w, h]
  ring

/-- The integrated share logarithm in the compact coordinates. -/
@[expose] def i6ScaleQ : I6PeriodExpr :=
  scale 2 (i6ScaleZetaTwo ++
    [{coefficient := 2, shareWord := [zero,one]},
      {coefficient := 2, shareWord := [zero,negShare]}]) ++
    scale 2 (multiply i6ScaleJ ([{shareWord := [negShare]}] ++ scale (-1) (i6ScaleLog one))) ++
    [{coefficient := -2, scaleWord := [zero,negShare]},
      {coefficient := 2, scaleWord := [zero,negInvShare]}]

private theorem i6_value_scaleQ {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    value (i6ShareOfOdds s) s t i6ScaleQ = i6DerivQClosed (i6ShareOfOdds s) (i6ScaleOfUnit t) := by
  have hs0 := hs.1
  have hp : 0 < 1 + s := by positivity
  have ht1 := sub_pos.mpr ht.2
  have hh := i6_scaleOfUnit_pos ht
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hOne : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos,le_rfl⟩
  have e1 : i6DerivOdds (i6ShareOfOdds s) = s := by
    unfold i6DerivOdds i6ShareOfOdds
    have e : 1 - s / (1 + s) = (1 + s)⁻¹ := by field_simp; ring
    rw [e]
    field_simp
  have e2 : i6ScaleOfUnit t / (i6ScaleOfUnit t + 1) = t := by
    have e : 0 < i6ScaleOfUnit t + 1 := add_pos hh one_pos
    apply (div_eq_iff e.ne').2
    unfold i6ScaleOfUnit
    field_simp
    ring
  have e3 := Li₂_add_Li₂_neg (x := s) (by rw [abs_of_pos hs0]; exact hs.2.le)
  have e4 := i6_movingHPL_negative_dilog (k := negShare) hOne hs one_pos rfl rfl
  have e5 := i6_movingHPL_negative_dilog (k := negShare) hs' ht hs0 rfl rfl
  have e6 := i6_movingHPL_negative_dilog (k := negInvShare) hs' ht (inv_pos.mpr hs0) rfl rfl
  rw [div_one, dilogI_eq_Li₂ ⟨by linarith [hs.2], by linarith⟩] at e4
  rw [div_inv_eq_mul] at e6
  have e7 : i6MovingHPL 1 [negShare] s = log (1 + s) := by
    simpa only [div_one] using i6_movingHPL_negShare_log hOne hs
  have e8 (u v : ℝ) : i6MovingHPL u [] v = 1 := rfl
  unfold i6DerivQClosed i6ScaleQ
  rw [e1, e2]
  dsimp only
  rw [log_div hp.ne' (add_pos hh one_pos).ne']
  simp only [value_append, value_scale, value_multiply hs ht, i6_value_zetaTwo,
    i6_value_scaleJ hs, i6_value_scaleLog hs ht, i6ScaleShift]
  simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    I6PeriodTerm.value, I6PeriodTerm.scaleCoefficient, pow_zero, List.prod_nil, e8,
    mul_one, e4, e5, e6, e7, i6_movingHPL_unit_dilog hOne hs]
  push_cast
  linarith [e3]

/-- Word expression for the whole numerator after the two bounded fibers. -/
@[expose] def i6ScaleNumerator : I6AffineExpr :=
  plus (weight (i6ScaleQ ++ multiply i6ScaleJ i6ScalePH) i6ScaleLMoment)
    (weight i6ScaleJ (plus i6ScalePMoment i6ScaleDMoment))

/-- The computed word expression is the numerator of the two-dimensional period. -/
theorem i6_atScale_numerator {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    let w := i6ShareOfOdds s
    let h := i6ScaleOfUnit t
    atScale s t i6ScaleNumerator =
      (i6DerivQClosed w h + i6DerivJ w * i6DerivPH w h) * i6ZLogMoment w h +
        i6DerivJ w * (i6ZProductMoment w h + i6ZDilogMoment w h) := by
  simp only [i6ScaleNumerator, atScale_plus, atScale_weight hs ht, value_append,
    value_multiply hs ht, i6_value_scaleQ hs ht, i6_value_scaleJ hs, i6_value_scalePH hs ht,
    i6_atScale_LMoment hs ht, i6_atScale_PMoment hs ht, i6_atScale_DMoment hs ht]

end QED.ThreeLoopE
