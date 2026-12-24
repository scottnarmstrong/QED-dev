/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.IBPCertFamily

/-!
# Checks for the `d`-dependent scaleless completions of set (e)

Generic lemmas behind the tables `f3XScalelessCompletion` of
`QED/ThreeLoopE/SetETraceCompletion*.lean`: a kernel-checkable comparison of two combinations at
`d = 4`, and the vanishing of a combination all of whose labels lie in zero sectors.

## Main statements

* `QED.ThreeLoopE.SetETrace.seCompletion_eval_four`: two combinations whose normal forms at
  `d = 4` agree have equal evaluations at `d = 4`.
* `QED.ThreeLoopE.SetETrace.seCompletion_eval_eq_zero`: a combination all of whose labels lie in
  zero sectors of a family vanishes on every value function satisfying `ZeroSectors`.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open QED.Algebra.IBPCert

/-- Every coefficient replaced by the constant polynomial equal to its value at `d = 4`. -/
@[expose] def seCompletionAtFour (l : LinComb) : LinComb :=
  l.map fun t => (t.1, [Poly.eval (4 : ℤ) t.2])

theorem seCompletion_poly_eval_four {K : Type*} [CommRing K] (p : Poly) :
    ((Poly.eval (4 : ℤ) p : ℤ) : K) = Poly.eval (4 : K) p := by
  induction p with
  | nil => simp
  | cons a p ih => simp [Poly.eval_cons, ih]

theorem seCompletion_eval_atFour {K : Type*} [CommRing K] (J : List ℤ → K) (l : LinComb) :
    LinComb.eval J 4 (seCompletionAtFour l) = LinComb.eval J 4 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Poly.eval (4 : K) [Poly.eval (4 : ℤ) a.2] * J a.1 +
      LinComb.eval J 4 (seCompletionAtFour l) = _
    simp only [Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero, seCompletion_poly_eval_four,
      LinComb.eval_cons, ih]

/-- Two combinations whose normal forms at `d = 4` (sorted by label, vanishing coefficients
dropped) agree have equal evaluations at `d = 4`. -/
theorem seCompletion_eval_four {K : Type*} [CommRing K] (J : List ℤ → K) {l m : LinComb}
    (h : LinComb.ofTerms (seCompletionAtFour l) = LinComb.ofTerms (seCompletionAtFour m)) :
    LinComb.eval J 4 l = LinComb.eval J 4 m := by
  rw [← seCompletion_eval_atFour J l, ← seCompletion_eval_atFour J m, ← LinComb.eval_ofTerms, h,
    LinComb.eval_ofTerms]

/-- A combination all of whose labels lie in zero sectors of `F` evaluates to `0` on every value
function that satisfies `F.ZeroSectors`. -/
theorem seCompletion_eval_eq_zero {K : Type*} [CommRing K] (F : Family)
    (I : (Fin F.nProp → ℤ) → K → K) (d : K) (hz : F.ZeroSectors I d) {l : LinComb}
    (h : (l.all fun term => F.zeroPred term.1) = true) :
    LinComb.eval (fun ν => I (toVec F.nProp ν) d) d l = 0 := by
  refine LinComb.eval_eq_zero_of_vanishes _ d (z := F.zeroPred)
    (fun ν hν => zeroPred_sound F I d hz ν hν) ?_
  simp only [LinComb.vanishes, List.all_eq_true, Bool.or_eq_true] at h ⊢
  exact fun t ht => Or.inl (h t ht)

end QED.ThreeLoopE.SetETrace
