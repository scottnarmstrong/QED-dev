/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardSlots
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The common momentum derivative of a triangle word -/

public section

open scoped Matrix.Norms.Operator

namespace QED.ChainProof.SetDNest

open QED.OneLoop (electronPropagator)
open QED.TwoLoop.Bridge (propDenom propDenom_ne_zero electronNumerator)

/-- The three product-rule terms of a triangle under a common shift. -/
@[expose] noncomputable def sdTriangleTangent (M ε : ℝ) (A B C : SetDSpinMatrix)
    (s : Fin 3 → Fin 4 → ℝ) (v : Fin 4 → ℝ) : ℂ :=
  let S i := electronPropagator M ε (s i)
  let D i := sdPropDerivative M ε (s i) v
  sdTriangleWord A B C (D 0) (S 1) (S 2) +
    sdTriangleWord A B C (S 0) (D 1) (S 2) +
    sdTriangleWord A B C (S 0) (S 1) (D 2)

/-- A common shift of the three triangle momenta differentiates each propagator in turn. -/
theorem sd_hasDerivAt_triangleTangent (M ε : ℝ) (hε : 0 < ε) (A B C : SetDSpinMatrix)
    (s : Fin 3 → Fin 4 → ℝ) (v : Fin 4 → ℝ) (x : ℝ) :
    HasDerivAt (fun h : ℝ => sdTriangleWord A B C
      (electronPropagator M ε (s 0 + h • v)) (electronPropagator M ε (s 1 + h • v))
      (electronPropagator M ε (s 2 + h • v)))
      (sdTriangleTangent M ε A B C (fun i => s i + x • v) v) x := by
  let T : SetDSpinMatrix →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin 4) ℝ ℂ).toContinuousLinearMap
  have h (i : Fin 3) := sd_hasDerivAt_propagator M ε hε (s i) v x
  have h₂ := (h 2).const_mul C
  have h₁ := (h₂.mul_const B).mul (h 1)
  have h₀ := (h₁.mul_const A).mul (h 0)
  refine (T.hasFDerivAt.comp_hasDerivAt x h₀).congr_deriv ?_
  change Matrix.trace (_ : SetDSpinMatrix) = _
  simp [sdTriangleTangent, sdTriangleWord, Matrix.add_mul, Matrix.trace_add]
  abel

/-- The derivative of the translated triangle, in terms of its common momentum tangent. -/
theorem sd_deriv_anchoredTriangle (M ε : ℝ) (hε : 0 < ε) (A B C : SetDSpinMatrix)
    (L a b v : Fin 4 → ℝ) :
    deriv (fun h : ℝ => sdAnchoredTriangle M ε A B C (L + h • v) a b) 0 =
      sdTriangleTangent M ε A B C ![L, L - a, L - a - b] v := by
  let s : Fin 3 → Fin 4 → ℝ := ![L, L - a, L - a - b]
  have h := (sd_hasDerivAt_triangleTangent M ε hε A B C s v 0).deriv
  have he : (fun x : ℝ => sdAnchoredTriangle M ε A B C (L + x • v) a b) =
      fun x : ℝ => sdTriangleWord A B C
        (electronPropagator M ε (s 0 + x • v)) (electronPropagator M ε (s 1 + x • v))
        (electronPropagator M ε (s 2 + x • v)) := by
    funext x
    have e₁ : L + x • v - a = L - a + x • v := by abel
    have e₂ : L + x • v - a - b = L - a - b + x • v := by abel
    rw [sdAnchoredTriangle, e₂, e₁]
    rfl
  rw [he]
  simpa only [zero_smul, add_zero] using h

@[fun_prop] private theorem sd_continuous_denom (M ε : ℝ) : Continuous (propDenom M ε) := by
  unfold propDenom Minkowski.dot
  fun_prop

@[fun_prop] private theorem sd_continuous_numerator (M : ℝ) :
    Continuous (electronNumerator M) := by
  unfold electronNumerator Dirac.slash Minkowski.lower
  fun_prop

theorem sd_continuous_propagator (M ε : ℝ) (hε : 0 < ε) :
    Continuous (electronPropagator M ε) :=
  ((sd_continuous_denom M ε).inv₀ (propDenom_ne_zero hε.ne')).smul (sd_continuous_numerator M)

theorem sd_continuous_propDerivative (M ε : ℝ) (hε : 0 < ε) (v : Fin 4 → ℝ) :
    Continuous (fun p => sdPropDerivative M ε p v) := by
  have h := (sd_continuous_denom M ε).inv₀ (propDenom_ne_zero hε.ne')
  have hd : Continuous (fun p => ((2 * Minkowski.dot p v : ℝ) : ℂ)) := by
    unfold Minkowski.dot
    fun_prop
  unfold sdPropDerivative
  exact (h.neg.smul continuous_const).sub ((hd.mul (h.pow 2)).smul (sd_continuous_numerator M))

end QED.ChainProof.SetDNest

end
