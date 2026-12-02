/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2ScaleExact
public import QED.ThreeLoopD.SetDMastersI5C2ScaleEndpointAbove
import QED.ThreeLoopD.SetDMastersI5C2ScaleFactors
import QED.ThreeLoopD.SetDMastersI5C2FinitePart
import QED.Polylog.HPLLowWeight
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Pullback of real harmonic polylogarithms to the scale alphabet

The three real HPL kernels at the squared scale factor over the
radial letters. The iterated pullback follows from the chain
rule and the logarithmic finite part at zero.
-/

public section

open Set Real Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.ThreeLoopD

open I5C2ScaleLetter I5C2ScaleTerm

/-- Radial letters in the pullback of a real HPL kernel by the square map. -/
@[expose] def i5C2HplScaleLetters : Letter → List (I5C2ScaleLetter × ℤ)
  | .zero => [(.zero, 2)]
  | .one => [(.one, -1), (.negOne, -1)]
  | .negOne => [(.posI, 1), (.negI, 1)]

/-- Compiled radial word sum of a real HPL at the squared scale. -/
@[expose] def i5C2HplScale : List Letter → List I5C2ScaleTerm
  | [] => [(1, [], [])]
  | a :: w => (i5C2HplScaleLetters a).flatMap (fun p => prepend p.2 p.1 (i5C2HplScale w))

private theorem scaleKernelSum_hplScaleLetters {s : ℝ} (hs : s ∈ Ioo 0 1) (a : Letter) :
    scaleKernelSum (i5C2HplScaleLetters a) s = ((2 * s * a.kernel (s ^ 2) : ℝ) : ℂ) := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
  cases a with
  | zero =>
    simp [i5C2HplScaleLetters, scaleKernelSum, kernel, factor, I5C2ScaleLetter.slope]
    field_simp [hs0]
  | one =>
    have h1 := scaleFactor_ne_zero .one hs
    have hm := scaleFactor_ne_zero .negOne hs
    have hq : (1 : ℂ) - (s : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (show (1 : ℝ) - s ^ 2 ≠ 0 by nlinarith [hs.1, hs.2])
    simp only [factor] at h1 hm
    simp [i5C2HplScaleLetters, scaleKernelSum, kernel, factor, I5C2ScaleLetter.slope]
    field_simp [h1, hm, hq]
    ring
  | negOne =>
    have h1 := scaleFactor_ne_zero .posI hs
    have hm := scaleFactor_ne_zero .negI hs
    have hq : (1 : ℂ) + (s : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (show (1 : ℝ) + s ^ 2 ≠ 0 by positivity)
    simp only [factor] at h1 hm
    simp [i5C2HplScaleLetters, scaleKernelSum, kernel, factor, I5C2ScaleLetter.slope]
    field_simp [h1, hm, hq]
    linear_combination 2 * (s : ℂ) * Complex.I_sq

private theorem hasDerivAt_scaleHplLetters {s : ℝ} (hs : s ∈ Ioo 0 1)
    (F : I5C2OuterScalar → ℂ) (L : List (I5C2ScaleLetter × ℤ)) (W : List I5C2ScaleTerm) :
    HasDerivAt (fun x => eval F x (L.flatMap (fun p => prepend p.2 p.1 W)))
      (scaleKernelSum L s * eval F s W) s := by
  induction L with
  | nil =>
    change HasDerivAt (fun _ => 0) (0 * eval F s W) s
    rw [zero_mul]
    exact hasDerivAt_const s 0
  | cons p L ih =>
    have h := (hasDerivAt_eval_prepend hs F p.2 p.1 W).fun_add ih
    simp only [scaleKernelSum, List.map_cons, List.sum_cons] at h ⊢
    apply (h.congr_deriv (by rw [add_mul] : _ = _)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun x => eval_append F x _ _

private theorem baseValue_scaleHplLetters (F : I5C2OuterScalar → ℂ)
    (L : List (I5C2ScaleLetter × ℤ)) (W : List I5C2ScaleTerm) :
    baseValue F (L.flatMap (fun p => prepend p.2 p.1 W)) = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.flatMap_cons, baseValue_append, baseValue_prepend, ih, add_zero]

private theorem hasDerivAt_i5HplSq_cons {s : ℝ} (hs : s ∈ Ioo 0 1)
    (a : Letter) (w : List Letter) :
    HasDerivAt (I5C2Pole.i5HplSq (a :: w))
      (scaleKernelSum (i5C2HplScaleLetters a) s * I5C2Pole.i5HplSq w s) s := by
  have hsq : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
  have hd : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_id s).fun_pow 2
  have h := ((hasDerivAt_hpl_cons a w hsq).comp s (h := fun y : ℝ => y ^ 2) hd).ofReal_comp
  apply h.congr_deriv
  rw [scaleKernelSum_hplScaleLetters hs, I5C2Pole.i5HplSq]
  push_cast
  ring

/-- Evaluate the compiled HPL as its original real HPL at the squared scale. -/
theorem eval_i5C2HplScale {s : ℝ} (hs : s ∈ Ioo 0 1) (F : I5C2OuterScalar → ℂ)
    (w : List Letter) :
    eval F s (i5C2HplScale w) = I5C2Pole.i5HplSq w s := by
  induction w generalizing s with
  | nil => simp [i5C2HplScale, I5C2ScaleTerm.eval, coefficient, I5C2Pole.i5HplSq]
  | cons a w ih =>
    obtain ⟨P, eP, hP⟩ := exists_polynomial_eval F (i5C2HplScale (a :: w))
    obtain ⟨Q, eQ, hQ⟩ := I5C2Pole.exists_polynomial_i5HplSq (a :: w)
    have he : P.eval 0 = Q.eval 0 := by
      simp only [eP, eQ, i5C2HplScale, baseValue_scaleHplLetters, List.cons_ne_nil, ite_false]
    apply i5C2_eq_of_deriv_eq_of_finitePart _ hP hQ he hs
    intro x hx
    refine ⟨_, hasDerivAt_scaleHplLetters hx F _ _, ?_⟩
    rw [ih hx]
    exact hasDerivAt_i5HplSq_cons hx a w

end QED.ThreeLoopD
