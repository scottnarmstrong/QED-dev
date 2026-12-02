/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceHpl
public import QED.ThreeLoopD.SetDMastersI12RHighSBadFacePrimitive3
import Mathlib.Tactic.IntervalCases

/-!
# Set (d), master I₁₂: third face coefficient has a rational HPL primitive

The generated rational density agrees with the exact Taylor density
on the integration interval.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD

private def i12HSBadFace3WireNum : List I12HSBadHplTerm :=
  (i12HSBadFaceDensity3Terms).map (I12HSBadHplTerm.shift 0 2 0)

private def i12HSBadFace3WireDen : List I12HSBadHplTerm :=
  (i12HSBadFaceDensityTerms 3).map (I12HSBadHplTerm.shift 0 2 0)

private def i12HSBadFace3WireKey (w : List Letter) : ℕ := i12HSBadHplWordCode w % 16

private def i12HSBadFace3WireCheck (k : ℕ) : Bool :=
  i12HSBadHplCheck (i12HSBadHplBucket i12HSBadFace3WireKey k i12HSBadFace3WireNum)
    (i12HSBadHplBucket i12HSBadFace3WireKey k i12HSBadFace3WireDen)

private theorem i12HSBadFace3WireCheck0 : i12HSBadFace3WireCheck 0 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck1 : i12HSBadFace3WireCheck 1 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck2 : i12HSBadFace3WireCheck 2 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck3 : i12HSBadFace3WireCheck 3 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck4 : i12HSBadFace3WireCheck 4 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck5 : i12HSBadFace3WireCheck 5 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck6 : i12HSBadFace3WireCheck 6 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck7 : i12HSBadFace3WireCheck 7 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck8 : i12HSBadFace3WireCheck 8 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck9 : i12HSBadFace3WireCheck 9 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck10 : i12HSBadFace3WireCheck 10 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck11 : i12HSBadFace3WireCheck 11 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck12 : i12HSBadFace3WireCheck 12 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck13 : i12HSBadFace3WireCheck 13 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck14 : i12HSBadFace3WireCheck 14 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCheck15 : i12HSBadFace3WireCheck 15 = true := by
  decide +kernel

private theorem i12HSBadFace3WireCertificate (k : ℕ) : i12HSBadFace3WireCheck k = true := by
  by_cases hk : k < 16
  · interval_cases k
    · exact i12HSBadFace3WireCheck0
    · exact i12HSBadFace3WireCheck1
    · exact i12HSBadFace3WireCheck2
    · exact i12HSBadFace3WireCheck3
    · exact i12HSBadFace3WireCheck4
    · exact i12HSBadFace3WireCheck5
    · exact i12HSBadFace3WireCheck6
    · exact i12HSBadFace3WireCheck7
    · exact i12HSBadFace3WireCheck8
    · exact i12HSBadFace3WireCheck9
    · exact i12HSBadFace3WireCheck10
    · exact i12HSBadFace3WireCheck11
    · exact i12HSBadFace3WireCheck12
    · exact i12HSBadFace3WireCheck13
    · exact i12HSBadFace3WireCheck14
    · exact i12HSBadFace3WireCheck15
  · have h (w : List Letter) : i12HSBadFace3WireKey w ≠ k :=
      fun he => hk (he ▸ Nat.mod_lt _ (by norm_num))
    have he (ts : List I12HSBadHplTerm) : i12HSBadHplBucket i12HSBadFace3WireKey k ts = [] := by
      simp [i12HSBadHplBucket, h]
    simp only [i12HSBadFace3WireCheck, he]
    rfl

private theorem i12HSBadFaceDensity3Terms_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval i12HSBadFaceDensity3Terms x =
      i12HSBadHplEval (i12HSBadFaceDensityTerms 3) x := by
  apply i12HSBadHplEval_eq_of_normal 0 2 0 _ _ ?_ ?_ ?_ hx
  · decide +kernel
  · decide +kernel
  · exact i12HSBadHplNormal_eq_of_buckets _ _ _ i12HSBadFace3WireCertificate

/-- The antiderivative of the real third-order face density. -/
theorem hasDerivAt_i12HSBadFacePrimitive3_density {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadHplEval i12HSBadFacePrimitive3Terms) (i12HSBadFaceScaleDensity 3 x) x :=
  (hasDerivAt_i12HSBadFacePrimitive3 hx).congr_deriv
    ((i12HSBadFaceDensity3Terms_eq hx).trans (i12HSBadFaceDensityTerms_eval 3 hx))

end QED.ThreeLoopD
