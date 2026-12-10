/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelRouteMeasure
public import QED.ChainProof.SetDModelClearedWord

/-!
# Complex representatives of the model routing

The same real linear loop map can be applied to complex Wick arguments.
The closed rows of the first orientation change sign, which leaves each
denominator unchanged.
-/

public section

open Complex Matrix MvPolynomial
open QED.ChainProof.SetDWard QED.ChainProof.SetDWordTrace
open QED.Algebra.DiracTrace (dotV)
open QED.ThreeLoopD.SetDTrace (sdTraceDen sdUnitRestMomentum)
open QED.Integration.LoopWick

namespace QED.ChainProof.SetDModel

/-- The loop routing on flat complex arguments. -/
@[expose] def sdModelRouteComplex (o : Bool) (x : Fin 3 × Fin 4 → ℂ)
    (j : Fin 3 × Fin 4) : ℂ :=
  (![x (0, j.2), x (1, j.2),
    if o then x (2, j.2) - x (0, j.2) - x (1, j.2) else -x (2, j.2)] : Fin 3 → ℂ) j.1

/-- The affine soft line at an arbitrary complex argument. -/
@[expose] def sdModelSoftAffine (o : Bool) (x : Fin 3 × Fin 4 → ℂ) (i : Fin 8) (μ : Fin 4) : ℂ :=
  (∑ s, (sdSoftRows o i s : ℂ) * x (s, μ)) + if μ = 0 then (sdSoftTime i : ℂ) else 0

/-- A routed family denominator equals the corresponding soft quadratic
on any complex loop tuple. -/
theorem sdModel_eval_routedDen (o : Bool) (x : Fin 3 × Fin 4 → ℂ) (i : Fin 8) :
    eval (sdModelRouteComplex o x)
        (sdModelFamilyDenPolynomial (sdModelSoftToFamily o i).castSucc) =
      dotV (sdModelSoftAffine o x i) (sdModelSoftAffine o x i) +
        (sdSoftMass 1 1 i : ℂ) ^ 2 := by
  let k := fun s μ => sdModelRouteComplex o x (s, μ)
  have he := sdModel_eval_familyDenPolynomial (sdModelSoftToFamily o i).castSucc
    (sdModelRouteComplex o x)
  rw [he]
  change sdTraceDen (k 0) (k 1) (k 2) (sdModelSoftToFamily o i).castSucc = _
  rw [← sdModel_familyQuadratic_eq_trace _ k]
  have ha :
      sdModelFamilyAffine (sdModelSoftToFamily o i).castSucc k =
        if o = false ∧ 5 ≤ i.val then -(sdModelSoftAffine o x i) else sdModelSoftAffine o x i := by
    funext μ
    by_cases hμ : μ = 0 <;> cases o <;> fin_cases i <;>
      norm_num [sdModelFamilyAffine, sdModelFamilyRows, sdModelFamilyTime, sdModelSoftAffine,
        sdModelSoftToFamily, sdSoftRows, sdModelRouteComplex, k, Fin.sum_univ_three, hμ, sdSoftTime,
        Equiv.swap_apply_def, Pi.neg_apply, Matrix.vecHead, Matrix.vecTail] <;> ring
  have hm : (sdModelFamilyMass (sdModelSoftToFamily o i).castSucc : ℂ) =
      (sdSoftMass 1 1 i : ℂ) := by
    cases o <;> fin_cases i <;> norm_num [sdModelFamilyMass, sdSoftMass, sdModelSoftToFamily,
      Equiv.swap_apply_def, Matrix.vecHead, Matrix.vecTail]
  have hdot (v : Fin 4 → ℂ) : dotV v v = -(v 0 ^ 2) + ∑ c : Fin 3, v c.succ ^ 2 := by
    simp [dotV, QED.Minkowski.metric, Fin.sum_univ_four, Fin.sum_univ_three, pow_two]
    ring
  rw [sdModelFamilyQuadratic, ha, hm, hdot]
  split <;> simp

/-- Wick rotation and the real loop routing commute, with the shift routed
by the same matrix. -/
theorem sdModel_routeComplex_wick_sub (o : Bool) (ℓ s : Fin 3 → Fin 4 → ℝ) :
    sdModelRouteComplex o (fun j => wickArg ℓ j - (s j.1 j.2 : ℂ)) =
      fun j => wickArg (sdWordTraceRouteReal o ℓ) j - (sdWordTraceRouteReal o s j.1 j.2 : ℂ) := by
  funext j
  obtain ⟨k, μ⟩ := j
  by_cases hμ : μ = 0 <;> cases o <;> fin_cases k <;>
    simp [sdModelRouteComplex, sdWordTraceRouteReal, wickArg, hμ, ofReal_sub] <;>
    ring

/-- The pulled-back insertion evaluates to the old polynomial after routing. -/
theorem sdModel_eval_unroutePolynomial_routeComplex (o : Bool)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (x : Fin 3 × Fin 4 → ℂ) :
    eval (sdModelRouteComplex o x) (sdModelUnroutePolynomial o P) = eval x P := by
  rw [sdModelUnroutePolynomial, coe_eval₂Hom, ← eval_assoc]
  apply congrArg (fun y => eval y P)
  funext j
  obtain ⟨k, μ⟩ := j
  cases o <;> fin_cases k <;> simp [sdModelRouteComplex]
  ring

end QED.ChainProof.SetDModel
