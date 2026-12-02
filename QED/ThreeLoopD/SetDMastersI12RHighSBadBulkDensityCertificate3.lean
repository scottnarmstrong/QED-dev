/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkHplCompactDensity
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkDensity3Data
import Mathlib.Tactic.IntervalCases

/-!
# Set (d), master I₁₂: exact rational comparison of the third bulk density

The explicit partial-fraction form and the transported Taylor density
agree word by word after clearing their rational denominators.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD

private def i12HSBadBulk3WireNum : List I12HSBadHplTerm :=
  (i12HSBadBulkDensity3Terms).map (I12HSBadHplTerm.shift 0 4 4)

private def i12HSBadBulk3WireDen : List I12HSBadHplTerm :=
  (i12HSBadBulkCompactDensity 3).map (I12HSBadHplTerm.shift 0 4 4)

private def i12HSBadBulk3WireKey (w : List Letter) : ℕ := i12HSBadHplWordCode w % 32

private def i12HSBadBulk3WireCheck (k : ℕ) : Bool :=
  i12HSBadHplCheck (i12HSBadHplBucket i12HSBadBulk3WireKey k i12HSBadBulk3WireNum)
    (i12HSBadHplBucket i12HSBadBulk3WireKey k i12HSBadBulk3WireDen)

private theorem i12HSBadBulk3WireCheck0 : i12HSBadBulk3WireCheck 0 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck1 : i12HSBadBulk3WireCheck 1 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck2 : i12HSBadBulk3WireCheck 2 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck3 : i12HSBadBulk3WireCheck 3 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck4 : i12HSBadBulk3WireCheck 4 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck5 : i12HSBadBulk3WireCheck 5 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck6 : i12HSBadBulk3WireCheck 6 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck7 : i12HSBadBulk3WireCheck 7 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck8 : i12HSBadBulk3WireCheck 8 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck9 : i12HSBadBulk3WireCheck 9 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck10 : i12HSBadBulk3WireCheck 10 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck11 : i12HSBadBulk3WireCheck 11 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck12 : i12HSBadBulk3WireCheck 12 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck13 : i12HSBadBulk3WireCheck 13 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck14 : i12HSBadBulk3WireCheck 14 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck15 : i12HSBadBulk3WireCheck 15 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck16 : i12HSBadBulk3WireCheck 16 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck17 : i12HSBadBulk3WireCheck 17 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck18 : i12HSBadBulk3WireCheck 18 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck19 : i12HSBadBulk3WireCheck 19 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck20 : i12HSBadBulk3WireCheck 20 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck21 : i12HSBadBulk3WireCheck 21 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck22 : i12HSBadBulk3WireCheck 22 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck23 : i12HSBadBulk3WireCheck 23 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck24 : i12HSBadBulk3WireCheck 24 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck25 : i12HSBadBulk3WireCheck 25 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck26 : i12HSBadBulk3WireCheck 26 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck27 : i12HSBadBulk3WireCheck 27 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck28 : i12HSBadBulk3WireCheck 28 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck29 : i12HSBadBulk3WireCheck 29 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck30 : i12HSBadBulk3WireCheck 30 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCheck31 : i12HSBadBulk3WireCheck 31 = true := by
  decide +kernel

private theorem i12HSBadBulk3WireCertificate (k : ℕ) : i12HSBadBulk3WireCheck k = true := by
  by_cases hk : k < 32
  · interval_cases k
    · exact i12HSBadBulk3WireCheck0
    · exact i12HSBadBulk3WireCheck1
    · exact i12HSBadBulk3WireCheck2
    · exact i12HSBadBulk3WireCheck3
    · exact i12HSBadBulk3WireCheck4
    · exact i12HSBadBulk3WireCheck5
    · exact i12HSBadBulk3WireCheck6
    · exact i12HSBadBulk3WireCheck7
    · exact i12HSBadBulk3WireCheck8
    · exact i12HSBadBulk3WireCheck9
    · exact i12HSBadBulk3WireCheck10
    · exact i12HSBadBulk3WireCheck11
    · exact i12HSBadBulk3WireCheck12
    · exact i12HSBadBulk3WireCheck13
    · exact i12HSBadBulk3WireCheck14
    · exact i12HSBadBulk3WireCheck15
    · exact i12HSBadBulk3WireCheck16
    · exact i12HSBadBulk3WireCheck17
    · exact i12HSBadBulk3WireCheck18
    · exact i12HSBadBulk3WireCheck19
    · exact i12HSBadBulk3WireCheck20
    · exact i12HSBadBulk3WireCheck21
    · exact i12HSBadBulk3WireCheck22
    · exact i12HSBadBulk3WireCheck23
    · exact i12HSBadBulk3WireCheck24
    · exact i12HSBadBulk3WireCheck25
    · exact i12HSBadBulk3WireCheck26
    · exact i12HSBadBulk3WireCheck27
    · exact i12HSBadBulk3WireCheck28
    · exact i12HSBadBulk3WireCheck29
    · exact i12HSBadBulk3WireCheck30
    · exact i12HSBadBulk3WireCheck31
  · have h (w : List Letter) : i12HSBadBulk3WireKey w ≠ k :=
      fun he => hk (he ▸ Nat.mod_lt _ (by norm_num))
    have he (ts : List I12HSBadHplTerm) : i12HSBadHplBucket i12HSBadBulk3WireKey k ts = [] := by
      simp [i12HSBadHplBucket, h]
    simp only [i12HSBadBulk3WireCheck, he]
    rfl

theorem i12HSBadBulkDensity3Terms_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval i12HSBadBulkDensity3Terms x =
      i12HSBadHplEval (i12HSBadBulkCompactDensity 3) x := by
  apply i12HSBadHplEval_eq_of_normal 0 4 4 _ _ ?_ ?_ ?_ hx
  · have H : i12HSBadBulkDensity3Terms.all
        (fun m => decide (0 ≤ 4 + m.oneSubPower ∧ 0 ≤ 4 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkCompactDensity 3).all
        (fun m => decide (0 ≤ 4 + m.oneSubPower ∧ 0 ≤ 4 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · exact i12HSBadHplNormal_eq_of_buckets _ _ _ i12HSBadBulk3WireCertificate

end QED.ThreeLoopD
