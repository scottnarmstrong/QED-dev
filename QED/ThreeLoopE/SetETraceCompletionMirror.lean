/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceCompletionABC
public import QED.ThreeLoopE.SetETraceCompletionDEFG

/-!
# The mirror pairs among the scaleless completions of set (e)

The completions of f3e and f3f are those of f3b and f3d with the propagators relabelled by one
permutation each, as lists of terms up to order. This compares the tables only; it says nothing
about the trace numerators.

## Main statements

* `QED.ThreeLoopE.SetETrace.f3eScalelessCompletion_perm`, `f3fScalelessCompletion_perm`: the
  relabelled list of f3b (of f3d) is a permutation of the list of f3e (of f3f).
* `QED.ThreeLoopE.SetETrace.f3eScalelessCompletion_eval`, `f3fScalelessCompletion_eval`: the
  resulting identities of evaluations, for all `d`.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open QED.Algebra.IBPCert

/-- The label of a term relabelled: entry `i` of the new label is entry `σ[i]` of the old one. -/
@[expose] def seCompletionRelabel (σ : List ℕ) (ν : List ℤ) : List ℤ := σ.map fun i => ν.getD i 0

/-- A combination equal up to order to a relabelled one has the relabelled evaluation. -/
theorem seCompletion_eval_of_perm {K : Type*} [CommRing K] (J : List ℤ → K) (d : K)
    (σ : List ℕ) {l m : LinComb}
    (h : (l.map fun term => (seCompletionRelabel σ term.1, term.2)).Perm m) :
    LinComb.eval J d m = LinComb.eval (fun ν => J (seCompletionRelabel σ ν)) d l := by
  rw [LinComb.eval_eq_sum, LinComb.eval_eq_sum, ← (h.map _).sum_eq, List.map_map]
  rfl

/-- The completion of f3e is the relabelled completion of f3b, up to the order of the terms. -/
theorem f3eScalelessCompletion_perm :
    (f3bScalelessCompletion.map fun term =>
      (seCompletionRelabel [1, 2, 0, 5, 6, 4, 3, 8, 7] term.1, term.2)).Perm
      f3eScalelessCompletion := by
  decide +kernel

/-- The completion of f3f is the relabelled completion of f3d, up to the order of the terms. -/
theorem f3fScalelessCompletion_perm :
    (f3dScalelessCompletion.map fun term =>
      (seCompletionRelabel [1, 2, 0, 7, 6, 5, 4, 3, 8] term.1, term.2)).Perm
      f3fScalelessCompletion := by
  decide +kernel

/-- The completion of f3e evaluates as that of f3b on the relabelled values. -/
theorem f3eScalelessCompletion_eval {K : Type*} [CommRing K] (J : List ℤ → K) (d : K) :
    LinComb.eval J d f3eScalelessCompletion =
      LinComb.eval (fun ν => J (seCompletionRelabel [1, 2, 0, 5, 6, 4, 3, 8, 7] ν)) d
        f3bScalelessCompletion :=
  seCompletion_eval_of_perm J d _ f3eScalelessCompletion_perm

/-- The completion of f3f evaluates as that of f3d on the relabelled values. -/
theorem f3fScalelessCompletion_eval {K : Type*} [CommRing K] (J : List ℤ → K) (d : K) :
    LinComb.eval J d f3fScalelessCompletion =
      LinComb.eval (fun ν => J (seCompletionRelabel [1, 2, 0, 7, 6, 5, 4, 3, 8] ν)) d
        f3dScalelessCompletion :=
  seCompletion_eval_of_perm J d _ f3fScalelessCompletion_perm

end QED.ThreeLoopE.SetETrace
