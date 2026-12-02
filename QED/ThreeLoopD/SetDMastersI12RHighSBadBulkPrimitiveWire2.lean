/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkHplCompactDensity
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkPrimitive2
import Mathlib.Tactic.IntervalCases

/-!
# Set (d), master I₁₂: order-2 bulk primitive of the actual Taylor density

The explicit partial-fraction form and the transported Taylor density
agree word by word after clearing their rational denominators.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD

private def i12HSBadBulk2WireNum : List I12HSBadHplTerm :=
  (i12HSBadBulkDensity2Terms).map (I12HSBadHplTerm.shift 0 4 4)

private def i12HSBadBulk2WireDen : List I12HSBadHplTerm :=
  (i12HSBadBulkCompactDensity 2).map (I12HSBadHplTerm.shift 0 4 4)

private def i12HSBadBulk2WireKey (w : List Letter) : ℕ := i12HSBadHplWordCode w % 16

private def i12HSBadBulk2WireCheck (k : ℕ) : Bool :=
  i12HSBadHplCheck (i12HSBadHplBucket i12HSBadBulk2WireKey k i12HSBadBulk2WireNum)
    (i12HSBadHplBucket i12HSBadBulk2WireKey k i12HSBadBulk2WireDen)

private theorem i12HSBadBulk2WireCheck0 : i12HSBadBulk2WireCheck 0 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck1 : i12HSBadBulk2WireCheck 1 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck2 : i12HSBadBulk2WireCheck 2 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck3 : i12HSBadBulk2WireCheck 3 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck4 : i12HSBadBulk2WireCheck 4 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck5 : i12HSBadBulk2WireCheck 5 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck6 : i12HSBadBulk2WireCheck 6 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck7 : i12HSBadBulk2WireCheck 7 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck8 : i12HSBadBulk2WireCheck 8 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck9 : i12HSBadBulk2WireCheck 9 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck10 : i12HSBadBulk2WireCheck 10 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck11 : i12HSBadBulk2WireCheck 11 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck12 : i12HSBadBulk2WireCheck 12 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck13 : i12HSBadBulk2WireCheck 13 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck14 : i12HSBadBulk2WireCheck 14 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCheck15 : i12HSBadBulk2WireCheck 15 = true := by
  decide +kernel

private theorem i12HSBadBulk2WireCertificate (k : ℕ) : i12HSBadBulk2WireCheck k = true := by
  by_cases hk : k < 16
  · interval_cases k
    · exact i12HSBadBulk2WireCheck0
    · exact i12HSBadBulk2WireCheck1
    · exact i12HSBadBulk2WireCheck2
    · exact i12HSBadBulk2WireCheck3
    · exact i12HSBadBulk2WireCheck4
    · exact i12HSBadBulk2WireCheck5
    · exact i12HSBadBulk2WireCheck6
    · exact i12HSBadBulk2WireCheck7
    · exact i12HSBadBulk2WireCheck8
    · exact i12HSBadBulk2WireCheck9
    · exact i12HSBadBulk2WireCheck10
    · exact i12HSBadBulk2WireCheck11
    · exact i12HSBadBulk2WireCheck12
    · exact i12HSBadBulk2WireCheck13
    · exact i12HSBadBulk2WireCheck14
    · exact i12HSBadBulk2WireCheck15
  · have h (w : List Letter) : i12HSBadBulk2WireKey w ≠ k :=
      fun he => hk (he ▸ Nat.mod_lt _ (by norm_num))
    have he (ts : List I12HSBadHplTerm) : i12HSBadHplBucket i12HSBadBulk2WireKey k ts = [] := by
      simp [i12HSBadHplBucket, h]
    simp only [i12HSBadBulk2WireCheck, he]
    rfl

private theorem i12HSBadBulkDensity2Terms_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval i12HSBadBulkDensity2Terms x =
      i12HSBadHplEval (i12HSBadBulkCompactDensity 2) x := by
  apply i12HSBadHplEval_eq_of_normal 0 4 4 _ _ ?_ ?_ ?_ hx
  · have H : i12HSBadBulkDensity2Terms.all
        (fun m => decide (0 ≤ 4 + m.oneSubPower ∧ 0 ≤ 4 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkCompactDensity 2).all
        (fun m => decide (0 ≤ 4 + m.oneSubPower ∧ 0 ≤ 4 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · exact i12HSBadHplNormal_eq_of_buckets _ _ _ i12HSBadBulk2WireCertificate

/-- Antiderivative of the bulk Taylor density on the open scale interval. -/
theorem hasDerivAt_i12HSBadBulkPrimitive2_density {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadHplEval i12HSBadBulkPrimitive2Terms)
      (i12HSBadBulkScaleDensity 2 x) x :=
  (hasDerivAt_i12HSBadBulkPrimitive2 hx).congr_deriv
    ((i12HSBadBulkDensity2Terms_eq hx).trans (i12HSBadBulkCompactDensity_eval (by decide) hx))

end QED.ThreeLoopD
