/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeTransport
public import QED.ThreeLoopE.SetEMastersI6DerivativeNumeratorData

/-!
# Data for the outer share integration

The affine numerator is normalized before taking the scale constant term and
transporting the moving words. These operations preserve the
absolutely integrable scale fibers.
-/

public section

open MeasureTheory Set Real Filter Topology

namespace QED.ThreeLoopE

open I6PeriodExpr I6AffineExpr

/-- Collect the two affine coefficients before applying the scale differentials. -/
@[expose] def i6ScaleNumeratorData : I6AffineExpr :=
  (i6NumeratorG0, i6NumeratorG1)

/-- The compact scale primitive for the collected numerator. -/
@[expose] def i6ScalePrimitiveData : I6PeriodExpr :=
  i6ScaleIntegrate i6ScaleNumeratorData

/-- The retained regular scale words. -/
@[expose] def i6RegularScaleData : I6PeriodExpr := regularScale i6ScalePrimitiveData

/-- The remaining integrand, represented with fixed words. -/
@[expose] def i6ShareData : I6PeriodExpr := i6TransportScale i6RegularScaleData

private theorem i6_regularScale_head (P : I6PeriodExpr) :
    ∀ p ∈ regularScale P, p.scaleWord.head? ≠ some I6MovingLetter.one := by
  intro p hp
  unfold regularScale at hp
  obtain ⟨q, _, hp⟩ := List.mem_flatMap.mp hp
  unfold I6PeriodTerm.regularScale at hp
  obtain ⟨u, hu, he⟩ := List.mem_filterMap.mp hp
  split at he
  next _ =>
    cases he
    exact head_ne_one_of_mem_i6MovingRegExpandWord _ hu
  next _ => contradiction

/-- Almost every scale integral is a fixed-word sum divided by the share weight. -/
theorem i6_shareData_fiber {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hi : IntegrableOn (i6DerivativeTwo (i6ShareOfOdds s)) (Ioi 0)) :
    (∫ h in Ioi (0 : ℝ), i6DerivativeTwo (i6ShareOfOdds s) h) =
      (i6DerivW (i6ShareOfOdds s))⁻¹ *
        evaluate (i6ShareOfOdds s) (fun w => i6MovingHPL 1 w s) (fun _ => 1)
          (i6MovingReg 1) i6ShareData := by
  let w := i6ShareOfOdds s
  rw [i6ShareData, i6RegularScaleData,
    i6_evaluate_transportScale hs _ (i6_regularScale_head i6ScalePrimitiveData)]
  exact i6_scale_integral_value_of_data hs hi i6ScaleNumeratorData i6ScalePrimitiveData
    (fun _ ht => i6_atScale_numeratorData hs ht) (fun _ _ => rfl)

end QED.ThreeLoopE
