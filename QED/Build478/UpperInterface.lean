/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RowEngine
public import QED.Build478.ClosedUpper

/-! # Closing the same insertion from a limiting upper identity -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.RowGen

open QED.FourLoop.GroupV.Path (sideVal)

noncomputable section

/-- A vanishing upper error and the checked parts and merges give a vanishing row error. -/
theorem closeFromNear (A : Bank) (S : QED.Algebra.RowCert.Side) (xs ys : List Term)
    (ps : List Part) (ms : List Merge) (hp : partsOK A ps) (hm : sumsOK A ms)
    (hi : xs.Perm (start ps)) (hl : (finish ps).Perm (left ms)) (hr : ys.Perm (right ms))
    (upper : LowerJoin.Closed A S xs) : LowerJoin.Closed A S ys := by
  change Near (sideVal S) (value A xs) at upper
  change Near (sideVal S) (value A ys)
  have hs := sum_perm (Term.val A) hi
  change value A xs = value A (start ps) at hs
  rw [hs] at upper
  refine upper.trans (Near.trans (g := value A (finish ps)) ?_ ?_)
  · unfold value start finish
    rw [sum_flat, sum_flat]
    exact near_sum _ _ _ fun p h => part_near library (hp p h)
  · unfold value
    rw [sum_perm _ hl, sum_perm _ hr]
    unfold left right
    rw [sum_flat, sum_flat]
    exact near_sum _ _ _ fun m h => merge_near library (List.all_eq_true.mp hm m h)

def nearFollows (A : Bank) (S : QED.Algebra.RowCert.Side) (xs ys : List Term) : Prop :=
  LowerJoin.Closed A S xs → LowerJoin.Closed A S ys

def nearClosing (A : Bank) (S : QED.Algebra.RowCert.Side) (xs ys : List Term)
    (ps : List Part) : Prop :=
  partsOK A ps → nearFollows A S xs ys

/-- The parts and merges close the row under the required lower and limiting upper results. -/
theorem closePartialFromNear (A : Bank) (S : QED.Algebra.RowCert.Side) (xs ys : List Term)
    (ps : List Part) (ms : List Merge) (hm : sumsOK A ms)
    (hi : xs.Perm (start ps)) (hl : (finish ps).Perm (left ms)) (hr : ys.Perm (right ms)) :
    nearClosing A S xs ys ps :=
  fun hp ho => closeFromNear A S xs ys ps ms hp hm hi hl hr ho

end

end QED.FourLoop.GroupV.Path.FormC.Trace.RowGen

end
