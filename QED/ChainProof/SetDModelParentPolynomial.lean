/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDLiftNumerator
public import QED.ThreeLoopD.SetDTraceCovLabelEval

/-!
# Clearing the family denominators in the completed set (d) trace

The common DR parent and the three extra closed factors give the two
polynomial representations needed to compare the trace and model words.
-/

public section

open QED.Algebra.IBPCert
open QED.ThreeLoopD.SetDCert (lbl)
open QED.ThreeLoopD.SetDCertFull (sdTarget)
open QED.ThreeLoopD.SetDLift (sdParent sdMergedNumerator sdScaleless sdCompleted_le_parent)
open QED.ThreeLoopD.SetDTrace (sdTraceEvalLabel)

namespace QED.ChainProof.SetDModel

private theorem clear_label {K : Type*} [Field K] (D : Fin 9 → K)
    (hD : ∀ i, D i ≠ 0) (t : List ℤ × Poly) (ht : t ∈ sdTarget ++ sdScaleless) :
    (∏ i : Fin 9, D i ^ sdParent i) * sdTraceEvalLabel D t.1 =
      ∏ i : Fin 9, D i ^ (sdParent i - toVec lbl.nProp t.1 i).toNat := by
  rw [sdTraceEvalLabel, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := sdCompleted_le_parent t ht i
  rw [← zpow_add₀ (hD i), ← zpow_natCast]
  congr 1
  change sdParent i + -(t.1.getD i.val 0) =
    ((sdParent i - t.1.getD i.val 0).toNat : ℤ)
  change t.1.getD i.val 0 ≤ sdParent i at hi
  omega

private theorem eval_as_sum {K : Type*} [CommRing K] (J : List ℤ → K) (d : K) (l : LinComb) :
    LinComb.eval J d l = (l.map fun t => Poly.eval d t.2 * J t.1).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [LinComb.eval_cons, List.map_cons, List.sum_cons, ih]

/-- At nonzero denominators the DR parent clears exactly to the merged numerator. -/
theorem sdModel_mergedNumerator_eval_clear {K : Type*} [Field K] (D : Fin 9 → K)
    (hD : ∀ i, D i ≠ 0) (d : K) :
    (∏ i : Fin 9, D i ^ sdParent i) *
        (LinComb.eval (sdTraceEvalLabel D) d sdTarget +
          LinComb.eval (sdTraceEvalLabel D) d sdScaleless) =
      (sdMergedNumerator.map fun t => Poly.eval d t.2 * ∏ i, D i ^ t.1 i).sum := by
  simp only [eval_as_sum, ← List.sum_append, ← List.map_append, ← List.sum_map_mul_left,
    sdMergedNumerator, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [mul_left_comm, clear_label D hD t ht]
  rfl

end QED.ChainProof.SetDModel
