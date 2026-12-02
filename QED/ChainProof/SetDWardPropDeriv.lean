/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardLoop
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Matrix.Normed

/-! # The differentiated propagator in an anchored box -/

public section

open Complex
open scoped Matrix.Norms.Operator

namespace QED.ChainProof.SetDNest

open QED.OneLoop (electronPropagator)
open QED.TwoLoop.Bridge (propDenom propDenom_ne_zero electronNumerator)

private theorem sd_minkowski_dot_affine (p v : Fin 4 → ℝ) (t : ℝ) :
    Minkowski.dot (p + t • v) (p + t • v) =
      Minkowski.dot p p + t * (2 * Minkowski.dot p v) + t ^ 2 * Minkowski.dot v v := by
  simp only [Minkowski.dot_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem sd_hasDerivAt_denom (M ε : ℝ) (p v : Fin 4 → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => propDenom M ε (p + t • v))
      (((2 * Minkowski.dot (p + x • v) v : ℝ) : ℂ)) x := by
  have hr : HasDerivAt
      (fun t : ℝ => Minkowski.dot p p + t * (2 * Minkowski.dot p v) +
        t ^ 2 * Minkowski.dot v v + M ^ 2)
      (2 * Minkowski.dot (p + x • v) v) x := by
    refine ((((hasDerivAt_id' x).mul_const (2 * Minkowski.dot p v)).const_add
        (Minkowski.dot p p)).fun_add ((hasDerivAt_pow 2 x).mul_const (Minkowski.dot v v))
          |>.add_const (M ^ 2)).congr_deriv ?_
    simp only [Minkowski.dot_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc := (ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr).sub_const ((ε : ℂ) * I)
  simpa only [propDenom, sd_minkowski_dot_affine, ofRealCLM_apply, Function.comp_def] using hc

/-- The numerator derivative and the term with a repeated denominator. -/
@[expose] noncomputable def sdPropDerivative (M ε : ℝ) (p v : Fin 4 → ℝ) : SetDSpinMatrix :=
  -(propDenom M ε p)⁻¹ • Dirac.slash v -
    ((((2 * Minkowski.dot p v : ℝ) : ℂ)) * ((propDenom M ε p)⁻¹) ^ 2) • electronNumerator M p

/-- Directional differentiation of a regulated propagator along an affine real momentum. -/
theorem sd_hasDerivAt_propagator (M ε : ℝ) (hε : 0 < ε) (p v : Fin 4 → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => electronPropagator M ε (p + t • v))
      (sdPropDerivative M ε (p + x • v) v) x := by
  have hN : HasDerivAt (fun t : ℝ => electronNumerator M (p + t • v)) (-Dirac.slash v) x := by
    have h := ((hasDerivAt_id' x).smul_const (Dirac.slash v)).const_sub (electronNumerator M p)
    have he (t : ℝ) :
        electronNumerator M (p + t • v) = electronNumerator M p - t • Dirac.slash v := by
      simp only [electronNumerator, Dirac.slash_add, Dirac.slash_smul, sub_sub]
      rfl
    rw [show (fun t : ℝ => electronNumerator M (p + t • v)) =
      (fun t : ℝ => electronNumerator M p - t • Dirac.slash v) from funext he]
    exact h.congr_deriv (by rw [one_smul])
  have hD := (sd_hasDerivAt_denom M ε p v x).inv (propDenom_ne_zero hε.ne' (p + x • v))
  refine (hD.smul hN).congr_deriv ?_
  simp only [sdPropDerivative, Pi.inv_apply, div_eq_mul_inv, inv_pow, neg_mul, neg_smul,
    smul_neg, sub_eq_add_neg]

end QED.ChainProof.SetDNest

end
