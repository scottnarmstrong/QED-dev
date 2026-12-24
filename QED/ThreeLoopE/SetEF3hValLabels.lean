/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3hSharpDefs
public import QED.ThreeLoopE.SetEF3hVal

/-!
# The labels of the density of `f3h` and the target of its certificate

The density of `f3h` has the labels `fhLabels`: the 219 labels of the certificate target and 66
scaleless labels. `f3hVal_labels` shows that the sum of their values `jetVal`, with the
coefficients and signs of the density, is the target value of `f3h`; the scaleless labels have the
value `0` (`f3hVal_completion`).
-/

public section

open QED.Algebra.IBPCert QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEF3h QED.ThreeLoopE.SetETrace
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The scaleless labels of the density of `f3h` have the total value `0`.** -/
theorem f3hVal_completion {d : ℂ} (hd : Irr d) :
    (f3hScalelessCompletion.map fun t =>
      Poly.eval d t.2 * f3hVal (toVec f3h.nProp t.1) d).sum = 0 :=
  f3hScalelessCompletion_eval_eq_zero f3hVal d fun _ hS _ hν => f3hVal_eq_zero hS hν hd

private theorem sum_ok : (fhLabels.all fun t => decide (∑ b, toVec 9 t.1 b = t.1.sum)) = true := by
  decide +kernel

theorem fhLiftSign_eq (t : List ℤ) : (fhLiftSign t : ℂ) = (-1) ^ t.sum := by
  unfold fhLiftSign
  split_ifs with h
  · rw [(Int.even_iff.2 h).neg_one_zpow, Int.cast_one]
  · rw [(Int.not_even_iff_odd.1 (mt Int.even_iff.1 h)).neg_one_zpow, Int.cast_neg, Int.cast_one]

/-- **The labels of the density of `f3h` sum to its target value**, at every irrational `d`. -/
theorem f3hVal_labels {d : ℂ} (hd : Irr d) :
    (fhLabels.map fun t => Poly.eval d t.2 * (fhLiftSign t.1 : ℂ) *
      f3hSplit9.jet.jetVal (toVec 9 t.1) d).sum = setETargetValue f3h f3hTarget f3hVal d := by
  have h : (fhLabels.map fun t => Poly.eval d t.2 * (fhLiftSign t.1 : ℂ) *
      f3hSplit9.jet.jetVal (toVec 9 t.1) d) =
      fhLabels.map fun t => Poly.eval d t.2 * f3hVal (toVec f3h.nProp t.1) d := by
    refine List.map_congr_left fun t ht => ?_
    change _ = _ * f3hSplit9.jet.certVal (toVec 9 t.1) d
    rw [DimReg.F3cJet.JetFamily.certVal, of_decide_eq_true (List.all_eq_true.1 sum_ok t ht),
      fhLiftSign_eq, mul_assoc]
  rw [h, fhLabels, List.map_append, List.sum_append, f3hVal_completion hd, add_zero,
    setETargetValue]

end QED.ThreeLoopE
