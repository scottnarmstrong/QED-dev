/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplNorm
import Mathlib.Tactic.IntervalCases
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkDensity3Data
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkPrimitive3Data

/-!
# Set (d), master I₁₂: order-3 bulk primitive

The rational HPL coefficients come from partial fractions and
integration by parts. The exact derivative is checked by rational
coefficient comparison.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD

open Letter

private def i12HSBadBulk3PrimDerivativeTerms : List I12HSBadHplTerm :=
  i12HSBadBulkPrimitive3Terms.flatMap I12HSBadHplTerm.derivative

private def i12HSBadBulk3PrimNum : List I12HSBadHplTerm :=
  (i12HSBadBulk3PrimDerivativeTerms).map (I12HSBadHplTerm.shift 0 4 4)

private def i12HSBadBulk3PrimDen : List I12HSBadHplTerm :=
  (i12HSBadBulkDensity3Terms).map (I12HSBadHplTerm.shift 0 4 4)

private def i12HSBadBulk3PrimKey (w : List Letter) : ℕ := i12HSBadHplWordCode w % 32

private def i12HSBadBulk3PrimCheck (k : ℕ) : Bool :=
  i12HSBadHplCheck (i12HSBadHplBucket i12HSBadBulk3PrimKey k i12HSBadBulk3PrimNum)
    (i12HSBadHplBucket i12HSBadBulk3PrimKey k i12HSBadBulk3PrimDen)

private theorem i12HSBadBulk3PrimCheck0 : i12HSBadBulk3PrimCheck 0 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck1 : i12HSBadBulk3PrimCheck 1 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck2 : i12HSBadBulk3PrimCheck 2 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck3 : i12HSBadBulk3PrimCheck 3 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck4 : i12HSBadBulk3PrimCheck 4 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck5 : i12HSBadBulk3PrimCheck 5 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck6 : i12HSBadBulk3PrimCheck 6 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck7 : i12HSBadBulk3PrimCheck 7 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck8 : i12HSBadBulk3PrimCheck 8 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck9 : i12HSBadBulk3PrimCheck 9 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck10 : i12HSBadBulk3PrimCheck 10 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck11 : i12HSBadBulk3PrimCheck 11 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck12 : i12HSBadBulk3PrimCheck 12 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck13 : i12HSBadBulk3PrimCheck 13 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck14 : i12HSBadBulk3PrimCheck 14 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck15 : i12HSBadBulk3PrimCheck 15 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck16 : i12HSBadBulk3PrimCheck 16 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck17 : i12HSBadBulk3PrimCheck 17 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck18 : i12HSBadBulk3PrimCheck 18 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck19 : i12HSBadBulk3PrimCheck 19 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck20 : i12HSBadBulk3PrimCheck 20 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck21 : i12HSBadBulk3PrimCheck 21 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck22 : i12HSBadBulk3PrimCheck 22 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck23 : i12HSBadBulk3PrimCheck 23 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck24 : i12HSBadBulk3PrimCheck 24 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck25 : i12HSBadBulk3PrimCheck 25 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck26 : i12HSBadBulk3PrimCheck 26 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck27 : i12HSBadBulk3PrimCheck 27 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck28 : i12HSBadBulk3PrimCheck 28 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck29 : i12HSBadBulk3PrimCheck 29 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck30 : i12HSBadBulk3PrimCheck 30 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCheck31 : i12HSBadBulk3PrimCheck 31 = true := by
  decide +kernel

private theorem i12HSBadBulk3PrimCertificate (k : ℕ) : i12HSBadBulk3PrimCheck k = true := by
  by_cases hk : k < 32
  · interval_cases k
    · exact i12HSBadBulk3PrimCheck0
    · exact i12HSBadBulk3PrimCheck1
    · exact i12HSBadBulk3PrimCheck2
    · exact i12HSBadBulk3PrimCheck3
    · exact i12HSBadBulk3PrimCheck4
    · exact i12HSBadBulk3PrimCheck5
    · exact i12HSBadBulk3PrimCheck6
    · exact i12HSBadBulk3PrimCheck7
    · exact i12HSBadBulk3PrimCheck8
    · exact i12HSBadBulk3PrimCheck9
    · exact i12HSBadBulk3PrimCheck10
    · exact i12HSBadBulk3PrimCheck11
    · exact i12HSBadBulk3PrimCheck12
    · exact i12HSBadBulk3PrimCheck13
    · exact i12HSBadBulk3PrimCheck14
    · exact i12HSBadBulk3PrimCheck15
    · exact i12HSBadBulk3PrimCheck16
    · exact i12HSBadBulk3PrimCheck17
    · exact i12HSBadBulk3PrimCheck18
    · exact i12HSBadBulk3PrimCheck19
    · exact i12HSBadBulk3PrimCheck20
    · exact i12HSBadBulk3PrimCheck21
    · exact i12HSBadBulk3PrimCheck22
    · exact i12HSBadBulk3PrimCheck23
    · exact i12HSBadBulk3PrimCheck24
    · exact i12HSBadBulk3PrimCheck25
    · exact i12HSBadBulk3PrimCheck26
    · exact i12HSBadBulk3PrimCheck27
    · exact i12HSBadBulk3PrimCheck28
    · exact i12HSBadBulk3PrimCheck29
    · exact i12HSBadBulk3PrimCheck30
    · exact i12HSBadBulk3PrimCheck31
  · have h (w : List Letter) : i12HSBadBulk3PrimKey w ≠ k :=
      fun he => hk (he ▸ Nat.mod_lt _ (by norm_num))
    have he (ts : List I12HSBadHplTerm) : i12HSBadHplBucket i12HSBadBulk3PrimKey k ts = [] := by
      simp [i12HSBadHplBucket, h]
    simp only [i12HSBadBulk3PrimCheck, he]
    rfl

/-- The antiderivative certificate holds throughout the open scale interval. -/
theorem hasDerivAt_i12HSBadBulkPrimitive3 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadHplEval i12HSBadBulkPrimitive3Terms)
      (i12HSBadHplEval i12HSBadBulkDensity3Terms x) x := by
  refine (hasDerivAt_i12HSBadHplEval _ hx).congr_deriv ?_
  apply i12HSBadHplEval_eq_of_normal 0 4 4 _ _ ?_ ?_ ?_ hx
  · change ∀ m ∈ i12HSBadBulk3PrimDerivativeTerms, 0 ≤ 4 + m.oneSubPower ∧ 0 ≤ 4 + m.oneAddPower
    have H : i12HSBadBulk3PrimDerivativeTerms.all
        (fun m => decide (0 ≤ 4 + m.oneSubPower ∧ 0 ≤ 4 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : i12HSBadBulkDensity3Terms.all
        (fun m => decide (0 ≤ 4 + m.oneSubPower ∧ 0 ≤ 4 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · exact i12HSBadHplNormal_eq_of_buckets _ _ _ i12HSBadBulk3PrimCertificate

end QED.ThreeLoopD
