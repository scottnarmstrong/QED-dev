/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2ScaleShuffle
public import QED.ThreeLoopD.SetDMastersI5C2Normalize
public import QED.ThreeLoopD.SetDMastersI5C2OuterExact
public import Mathlib.Algebra.Polynomial.Eval.Defs
import QED.Polylog.HPLLowWeight

/-!
# Rational expressions in radial iterated integrals

The scale alphabet supports shuffle products and integration by
prepending. The constant of each radial word at zero is read off
from its empty word coefficient.
-/

public section

open Set Real Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- A rational multiple of a period monomial and a radial word. -/
abbrev I5C2ScaleTerm := ℚ × List I5C2OuterScalar × List I5C2ScaleLetter

namespace I5C2ScaleTerm

/-- Specialize a rational coefficient and its period factors. -/
@[expose] noncomputable def coefficient (F : I5C2OuterScalar → ℂ) (p : I5C2ScaleTerm) : ℂ :=
  (p.1 : ℂ) * (p.2.1.map F).prod

/-- Evaluate a list of weighted scale words. -/
@[expose] noncomputable def eval (F : I5C2OuterScalar → ℂ) (s : ℝ)
    (L : List I5C2ScaleTerm) : ℂ :=
  (L.map fun p => coefficient F p * scaleIterated p.2.2 s).sum

/-- Scale every weight by the same rational coefficient. -/
@[expose] def scale (c : ℚ) (L : List I5C2ScaleTerm) : List I5C2ScaleTerm :=
  L.map fun p => (c * p.1, p.2)

/-- Multiply two radial word combinations by shuffle. -/
@[expose] def mul (L M : List I5C2ScaleTerm) : List I5C2ScaleTerm :=
  L.flatMap fun p => M.flatMap fun q =>
    (shuffle p.2.2 q.2.2).map fun w => (p.1 * q.1, p.2.1 ++ q.2.1, w)

/-- Prepend a radial letter with an integer weight. -/
@[expose] def prepend (n : ℤ) (a : I5C2ScaleLetter)
    (L : List I5C2ScaleTerm) : List I5C2ScaleTerm :=
  L.map fun p => ((n : ℚ) * p.1, p.2.1, a :: p.2.2)

/-- Lift scalar monomials to terms on the empty scale word. -/
@[expose] def ofScalars (L : List (ℚ × List I5C2OuterScalar)) : List I5C2ScaleTerm :=
  L.map fun p => (p.1, p.2, [])

theorem eval_append (F : I5C2OuterScalar → ℂ) (s : ℝ) (L M : List I5C2ScaleTerm) :
    eval F s (L ++ M) = eval F s L + eval F s M := by
  simp only [eval, List.map_append, List.sum_append]

theorem eval_scale (F : I5C2OuterScalar → ℂ) (s : ℝ) (c : ℚ) (L : List I5C2ScaleTerm) :
    eval F s (scale c L) = (c : ℂ) * eval F s L := by
  induction L with
  | nil => simp [eval, scale]
  | cons p L ih =>
    simp only [eval, scale, List.map_cons, List.sum_cons, coefficient, Rat.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem eval_ofScalars (F : I5C2OuterScalar → ℂ) (s : ℝ)
    (L : List (ℚ × List I5C2OuterScalar)) :
    eval F s (ofScalars L) = i5C2EvalSum (fun m => (m.map F).prod) L := by
  simp only [ofScalars, eval, List.map_map, Function.comp_def, coefficient, scaleIterated_nil,
    mul_one, i5C2EvalSum]

private theorem eval_shuffle_term {s : ℝ} (hs : s ∈ Ioo 0 1)
    (F : I5C2OuterScalar → ℂ) (p q : I5C2ScaleTerm) :
    eval F s ((shuffle p.2.2 q.2.2).map fun w => (p.1 * q.1, p.2.1 ++ q.2.1, w)) =
      (coefficient F p * scaleIterated p.2.2 s) * (coefficient F q * scaleIterated q.2.2 s) := by
  rw [mul_mul_mul_comm, scaleIterated_mul_scaleIterated hs]
  simp only [eval, List.map_map, Function.comp_def, coefficient, Rat.cast_mul,
    List.map_append, List.prod_append]
  generalize shuffle p.2.2 q.2.2 = W
  induction W with
  | nil => simp
  | cons w W ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem eval_mul {s : ℝ} (hs : s ∈ Ioo 0 1) (F : I5C2OuterScalar → ℂ)
    (L M : List I5C2ScaleTerm) :
    eval F s (mul L M) = eval F s L * eval F s M := by
  induction L with
  | nil => simp [eval, mul]
  | cons p L ih =>
    simp only [mul, List.flatMap_cons] at ih ⊢
    rw [eval_append, ih]
    suffices h : eval F s (M.flatMap fun q =>
        (shuffle p.2.2 q.2.2).map fun w => (p.1 * q.1, p.2.1 ++ q.2.1, w)) =
        (coefficient F p * scaleIterated p.2.2 s) * eval F s M by
      rw [h]
      simp only [eval, List.map_cons, List.sum_cons]
      ring
    clear ih
    induction M with
    | nil => simp [eval]
    | cons q M ihM =>
      simp only [List.flatMap_cons, eval_append, eval_shuffle_term hs, ihM]
      simp only [eval, List.map_cons, List.sum_cons, mul_add]

theorem hasDerivAt_eval_prepend {s : ℝ} (hs : s ∈ Ioo 0 1)
    (F : I5C2OuterScalar → ℂ) (n : ℤ) (a : I5C2ScaleLetter) (L : List I5C2ScaleTerm) :
    HasDerivAt (fun x => eval F x (prepend n a L))
      ((n : ℂ) * a.kernel s * eval F s L) s := by
  induction L with
  | nil =>
    change HasDerivAt (fun _ => 0) ((n : ℂ) * a.kernel s * 0) s
    rw [mul_zero]
    exact hasDerivAt_const s 0
  | cons p L ih =>
    have h := (hasDerivAt_scaleIterated_cons a p.2.2 hs).const_mul
      ((n : ℂ) * coefficient F p) |>.fun_add ih
    have hc : coefficient F ((n : ℚ) * p.1, p.2.1, a :: p.2.2) =
        (n : ℂ) * coefficient F p := by
      simp only [coefficient, Rat.cast_mul, Rat.cast_intCast, mul_assoc]
    have h' := h.congr_deriv (g' := (n : ℂ) * a.kernel s * eval F s (p :: L))
      (by simp only [eval, List.map_cons, List.sum_cons]; ring)
    apply h'.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun x => by
      simp only [prepend, eval, List.map_cons, List.sum_cons, hc]

private noncomputable def scaleWordMonomial (w : List I5C2ScaleLetter) : Polynomial ℂ :=
  if AllZero (w.map I5C2ScaleLetter.shadow) then
    monomial w.length (w.length.factorial : ℂ)⁻¹ else 0

private theorem scaleWordMonomial_eval_zero (w : List I5C2ScaleLetter) :
    (scaleWordMonomial w).eval 0 = if w = [] then 1 else 0 := by
  cases w with
  | nil => simp [scaleWordMonomial, allZero_nil]
  | cons a w =>
    by_cases hw : AllZero ((a :: w).map I5C2ScaleLetter.shadow)
    · rw [scaleWordMonomial, ite_eq_left hw]
      simp
    · rw [scaleWordMonomial, ite_eq_right hw]
      simp

private theorem tendsto_scaleIterated_sub_monomial (w : List I5C2ScaleLetter) :
    Tendsto (fun s => scaleIterated w s - (scaleWordMonomial w).eval (log s : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  by_cases hw : AllZero (w.map I5C2ScaleLetter.shadow)
  · have he (s : ℝ) : scaleIterated w s = (scaleWordMonomial w).eval (log s : ℂ) := by
      rw [scaleIterated_of_allZero hw, hpl_of_allZero hw]
      simp only [scaleWordMonomial, ite_eq_left hw, eval_monomial, List.length_map]
      push_cast
      rw [div_eq_mul_inv, mul_comm]
    simp only [he, sub_self]
    exact tendsto_const_nhds
  · simpa only [scaleWordMonomial, ite_eq_right hw, eval_zero, sub_zero] using
      tendsto_scaleIterated_zero hw

/-- Constant part of the radial words at zero. -/
@[expose] noncomputable def baseValue (F : I5C2OuterScalar → ℂ) (L : List I5C2ScaleTerm) : ℂ :=
  (L.map fun p => if p.2.2 = [] then coefficient F p else 0).sum

theorem baseValue_append (F : I5C2OuterScalar → ℂ) (L M : List I5C2ScaleTerm) :
    baseValue F (L ++ M) = baseValue F L + baseValue F M := by
  simp only [baseValue, List.map_append, List.sum_append]

theorem baseValue_prepend (F : I5C2OuterScalar → ℂ) (n : ℤ) (a : I5C2ScaleLetter)
    (L : List I5C2ScaleTerm) : baseValue F (prepend n a L) = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [baseValue, prepend] at ih ⊢
                   exact ih

theorem baseValue_ofScalars (F : I5C2OuterScalar → ℂ) (L : List (ℚ × List I5C2OuterScalar)) :
    baseValue F (ofScalars L) = i5C2EvalSum (fun m => (m.map F).prod) L := by
  simp only [ofScalars, baseValue, List.map_map, Function.comp_def, coefficient, ite_true,
    i5C2EvalSum]

private noncomputable def weightedScalePolynomial (F : I5C2OuterScalar → ℂ)
    (L : List I5C2ScaleTerm) : Polynomial ℂ :=
  (L.map fun p => C (coefficient F p) * scaleWordMonomial p.2.2).sum

private theorem weightedScalePolynomial_eval_zero (F : I5C2OuterScalar → ℂ)
    (L : List I5C2ScaleTerm) : (weightedScalePolynomial F L).eval 0 = baseValue F L := by
  induction L with
  | nil => simp [weightedScalePolynomial, baseValue]
  | cons p L ih =>
    simp only [weightedScalePolynomial, baseValue, List.map_cons, List.sum_cons, eval_add,
      Polynomial.eval_mul, eval_C, scaleWordMonomial_eval_zero, ih] at *
    split <;> simp

/-- Radial words have an asymptotic polynomial in the logarithm at zero. -/
theorem exists_polynomial_eval (F : I5C2OuterScalar → ℂ) (L : List I5C2ScaleTerm) :
    ∃ P : Polynomial ℂ, P.eval 0 = baseValue F L ∧
      Tendsto (fun s => eval F s L - P.eval (log s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨weightedScalePolynomial F L, weightedScalePolynomial_eval_zero F L, ?_⟩
  induction L with
  | nil =>
    change Tendsto (fun s => (0 : ℂ) - (0 : Polynomial ℂ).eval (log s : ℂ)) (𝓝[>] 0) (𝓝 0)
    simp
  | cons p L ih =>
    have h := (tendsto_scaleIterated_sub_monomial p.2.2).const_mul (coefficient F p) |>.add ih
    rw [mul_zero, zero_add] at h
    apply h.congr'
    exact Filter.Eventually.of_forall fun s => by
      simp only [eval, weightedScalePolynomial, List.map_cons, List.sum_cons, eval_add,
        Polynomial.eval_mul,
        eval_C]
      ring

end I5C2ScaleTerm

end QED.ThreeLoopD
