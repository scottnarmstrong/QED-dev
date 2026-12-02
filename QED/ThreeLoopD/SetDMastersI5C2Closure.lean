/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2CertTensor31

/-!
# The closed outer coefficient

The verified rational tensor certificate identifies the regularized
outer integral with the harmonic polylogarithm expression.
-/

public section

open Set Real QED.Polylog MeasureTheory

namespace QED.ThreeLoopD

open I5C2Cert

theorem integral_i5C2KernelV_eq_closed {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (∫ v in (0 : ℝ)..1, (i5C2KernelV (s ^ 2) v : ℂ)) =
      ((i5K2x (s ^ 2) -
        (1 + 2 * log 2 - 2 * log 2 ^ 2 - π ^ 2 / 6) * i5F0 (s ^ 2) -
        (1 - 2 * log 2) * i5K1x (s ^ 2) : ℝ) : ℂ) := by
  let L := group0 ++ group1 ++ group2 ++ group3 ++ group4
  have hi := integral_i5C2KernelV_eq_regular_of_eval hs L fun G => by
    simp only [L, i5C2OuterPrimitiveWords_eq_groups, i5C2_evalOuterAt_append,
      group0_eval, group1_eval, group2_eval, group3_eval, group4_eval]
  let ρ := I5C2OuterScalar.value s .residueRatio
  have hz : I5C2TensorTerm.eval ρ s
      (I5C2TensorTerm.regularToTensor L ++ I5C2TensorTerm.ofScale (-1) i5C2ExpectedScale) = 0 := by
    calc
      _ = I5C2TensorTerm.eval ρ s tensorUncollected := by
        simp only [L, tensorUncollected, I5C2TensorTerm.regularToTensor_append,
          I5C2TensorTerm.eval_append, tensorGroup0_eval, tensorGroup1_eval, tensorGroup2_eval,
          tensorGroup3_eval, tensorGroup4_eval, tensorTargetNeg_eval]
      _ = _ := (tensorRoot_eval ρ s).trans (tensorRoot_zero ρ hs)
  rw [I5C2TensorTerm.eval_append, I5C2TensorTerm.regularToTensor,
    I5C2TensorTerm.eval_ofOuter hs, I5C2TensorTerm.eval_ofScale] at hz
  have he : i5C2EvalOuterAt s (fun w => I5C2Pole.iterated s w 1) (i5C2RegularOuter L) =
      I5C2ScaleTerm.eval (i5C2ScalePeriods ρ) s i5C2ExpectedScale := by
    apply sub_eq_zero.mp
    simpa only [Rat.cast_neg, Rat.cast_one, neg_one_mul, sub_eq_add_neg] using hz
  rw [hi, he, eval_i5C2ExpectedScale hs]

end QED.ThreeLoopD
