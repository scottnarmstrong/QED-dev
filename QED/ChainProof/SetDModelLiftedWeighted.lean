/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedChoiceIntegral
public import QED.ChainProof.SetDModelCopiesPermutation
import QED.ChainProof.SetDModelLiftedChoiceMeasurable

/-!
# Weighted simplex integrability at the common model parent

The integrable kernel on a repeated 14-line simplex descends to an
eight-coordinate simplex with factorial-normalized closed powers.
-/

public section

open MeasureTheory
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop (mergeWeights)

namespace QED.ChainProof.SetDModel

private def closedCopies : List (Fin 8) := [5, 5, 6, 6, 7, 7]

/-- The common positive exponents in the eight grouped line coordinates. -/
@[expose] def sdModelSoftParent : Fin 8 → ℕ := ![1, 1, 1, 1, 1, 3, 3, 3]

private theorem softParent_count : sdModelSoftParent = fun i => closedCopies.count i + 1 := by
  funext i
  fin_cases i <;> decide +kernel

private def liftedRows (g : Fin 3) (j : Fin 4) (bump : Bool) : List (Fin 8) :=
  sdMomentDenom g j bump ++ sdModelLiftExtra g j bump

private theorem liftedRows_length (g : Fin 3) (j : Fin 4) (bump : Bool) :
    (liftedRows g j bump).length = 14 := by
  fin_cases g <;> fin_cases j <;> cases bump <;> decide +kernel

private def liftedClass (g : Fin 3) (j : Fin 4) (bump : Bool) (k : Fin 14) : Fin 8 :=
  (liftedRows g j bump).get (Fin.cast (liftedRows_length g j bump).symm k)

private theorem liftedClass_rows (g : Fin 3) (j : Fin 4) (bump : Bool) :
    List.ofFn (liftedClass g j bump) = liftedRows g j bump := by
  apply List.ext_getElem
  · rw [List.length_ofFn, liftedRows_length]
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, liftedClass, List.get_eq_getElem, Fin.val_cast]

private theorem liftedClass_surjective (g : Fin 3) (j : Fin 4) (bump : Bool) :
    Function.Surjective (liftedClass g j bump) := by
  fin_cases g <;> fin_cases j <;> cases bump <;> decide +kernel

private theorem liftedClass_perm (g : Fin 3) (j : Fin 4) (bump : Bool) :
    (List.ofFn (liftedClass g j bump)).Perm
      (List.ofFn (sdModelCopyMap (m := 7) closedCopies)) := by
  rw [liftedClass_rows]
  fin_cases g <;> fin_cases j <;> cases bump <;> decide +kernel

/-- The reflected lifted kernel is measurable on grouped coordinates. -/
theorem sdModel_measurable_liftedEvenKernel (w : SdSoftWord) :
    Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdModelLiftedEvenKernel w q.1 q.2) := by
  simp_rw [sdModel_liftedEvenKernel_expand]
  refine Finset.measurable_sum _ fun T _ => ?_
  generalize sdModelLiftSelections (sdModelLiftExtra w.g w.j w.bump) = l
  induction l with
  | nil => exact measurable_const
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases h : (T.card + (sdModelLiftCenter j).length) % 2 = 0
    · simp only [h, ite_true]
      exact (sdModel_measurable_liftedChoiceKernel w T j).add ih
    · simp only [h, ite_false, zero_add]
      exact ih

/-- The weighted, reflected word is integrable on the simplex of distinct lines. -/
theorem sdModel_integrable_weightedLiftedEvenKernel (w : SdSoftWord)
    (hm : w.m = 1) (hM : w.M = 1) (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0) :
    Integrable (fun q : (Fin 7 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdModelWeight sdModelSoftParent (simplexPoint q.1) *
        sdModelLiftedEvenKernel w (simplexPoint q.1) q.2)
      ((volume.restrict (simplexSet 7)).prod volume) := by
  let c := liftedClass w.g w.j w.bump
  let f (q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ)) := sdModelLiftedEvenKernel w q.1 q.2
  let μ := (volume.restrict (simplexSet 13)).prod (volume : Measure (Fin 3 → Fin 4 → ℝ))
  have hs : Function.Surjective c := liftedClass_surjective w.g w.j w.bump
  have hr : List.ofFn c = sdMomentDenom w.g w.j w.bump ++ sdModelLiftExtra w.g w.j w.bump :=
    liftedClass_rows w.g w.j w.bump
  have hi : Integrable (fun q => f (mergeWeights c (simplexPoint q.1), q.2)) μ :=
    sdModel_integrable_liftedEvenKernel (n := 13) (by decide)
      w hm hM hslot hFlip c hs hr
  have hp : (List.ofFn c).Perm (List.ofFn (sdModelCopyMap (m := 7) closedCopies)) :=
    liftedClass_perm w.g w.j w.bump
  have hf : Measurable f := sdModel_measurable_liftedEvenKernel w
  rw [softParent_count]
  exact (sdModel_integrable_collapsePerm_iff (m := 7) (ν := volume) closedCopies
    c hp f hf).mp hi

end QED.ChainProof.SetDModel
