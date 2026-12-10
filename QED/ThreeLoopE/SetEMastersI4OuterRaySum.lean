/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRayWord
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Set (e), master I₄: finite linear combinations of ray words

Prefixing a rational letter integrates the corresponding kernel
against a word. The prefixed combination has zero constant coefficient
at the tangential base point.
-/

@[expose] public section

open Set Real Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- A finite real linear combination of words in the final ray alphabet. -/
abbrev I4RaySum := List (ℝ × List I4RayLetter)

/-- Evaluate a finite linear combination of ray words. -/
noncomputable def I4RaySum.value (s : I4RaySum) (x : ℝ) : ℝ :=
  (s.map fun (c, w) => c * i4RayWord w x).sum

/-- The logarithmic polynomial of a single ray word at zero. -/
noncomputable def i4RayWordPolynomial (w : List I4RayLetter) : Polynomial ℝ :=
  if I4OuterWordZeros (.harmonic .zero) w then C ((w.length.factorial : ℝ)⁻¹) * X ^ w.length
  else 0

/-- The logarithmic expansion of a finite ray word combination at zero. -/
noncomputable def I4RaySum.expansion (s : I4RaySum) : Polynomial ℝ :=
  (s.map fun (c, w) => C c * i4RayWordPolynomial w).sum

/-- Prepend a letter to every word in a linear combination. -/
def I4RaySum.prefix (a : I4RayLetter) (s : I4RaySum) : I4RaySum :=
  s.map fun (c, w) => (c, a :: w)

theorem i4_ray_sum_expansion (s : I4RaySum) :
    I4OuterLogExpansion (𝓝[>] 0) s.value s.expansion :=
  i4_outer_log_expansion_sum s (fun (c, w) x => c * i4RayWord w x)
    (fun (c, w) => C c * i4RayWordPolynomial w)
    (fun (c, w) _ => i4_outer_log_expansion_mul_const (i4_ray_word_expansion w) c)

@[simp] theorem i4_ray_sum_value_nil (x : ℝ) : I4RaySum.value [] x = 0 := rfl

@[simp] theorem i4_ray_sum_value_cons (s : I4RaySum) (c : ℝ) (w : List I4RayLetter) (x : ℝ) :
    I4RaySum.value ((c, w) :: s) x = c * i4RayWord w x + s.value x := rfl

theorem i4_ray_sum_value_append (s t : I4RaySum) (x : ℝ) :
    I4RaySum.value (s ++ t) x = s.value x + t.value x := by
  simp only [I4RaySum.value, List.map_append, List.sum_append]

theorem i4_ray_sum_prefix_deriv (s : I4RaySum) (a : I4RayLetter) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    HasDerivAt (I4RaySum.prefix a s).value (a.kernel x * s.value x) x := by
  induction s with
  | nil =>
    simpa only [i4_ray_sum_value_nil, mul_zero] using
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall (fun _ => rfl) : (I4RaySum.prefix a []).value =ᶠ[𝓝 x] fun _ => 0)
  | cons p s ih =>
    obtain ⟨c, w⟩ := p
    have h := ((i4_ray_word_deriv a w hx).const_mul c).add ih
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    rw [i4_ray_sum_value_cons]
    ring

private theorem i4_ray_word_polynomial_cons_coeff (a : I4RayLetter) (w : List I4RayLetter) :
    (i4RayWordPolynomial (a :: w)).coeff 0 = 0 := by
  unfold i4RayWordPolynomial
  split
  · simp [coeff_X_pow]
  · simp

theorem i4_ray_sum_prefix_const (s : I4RaySum) (a : I4RayLetter) :
    (I4RaySum.prefix a s).expansion.coeff 0 = 0 := by
  induction s with
  | nil => simp [I4RaySum.prefix, I4RaySum.expansion]
  | cons p s ih =>
    obtain ⟨c, w⟩ := p
    change (C c * i4RayWordPolynomial (a :: w) + (I4RaySum.prefix a s).expansion).coeff 0 = 0
    simp [i4_ray_word_polynomial_cons_coeff, ih]

theorem i4_ray_sum_expansion_append (s t : I4RaySum) :
    (I4RaySum.expansion (s ++ t)) = s.expansion + t.expansion := by
  simp only [I4RaySum.expansion, List.map_append, List.sum_append]

theorem i4_ray_sum_const_cons (s : I4RaySum) (c : ℝ) (w : List I4RayLetter) :
    (I4RaySum.expansion ((c, w) :: s)).coeff 0 =
      (if w = [] then c else 0) + s.expansion.coeff 0 := by
  change (C c * i4RayWordPolynomial w + s.expansion).coeff 0 = _
  cases w with
  | nil => simp [i4RayWordPolynomial]
  | cons a w => simp [i4_ray_word_polynomial_cons_coeff]

private theorem i4_ray_log_factor_expansion (a : I4RayLetter) :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => a.sign * log (a.factor x))
      (if I4OuterWordZeros (.harmonic .zero) [a] then X else 0) := by
  cases a with
  | harmonic a =>
    cases a
    · simpa [I4RayLetter.sign, I4RayLetter.factor, i4_outer_word_zeros_cons] using
        i4_outer_log_expansion_log (𝓝[>] (0 : ℝ))
    · have h : DifferentiableAt ℝ (fun x : ℝ => -log (1 - x)) 0 := by
        exact ((differentiableAt_const (1 : ℝ) |>.sub differentiableAt_id).log (by norm_num)).neg
      simpa [I4RayLetter.sign, I4RayLetter.factor, i4_outer_word_zeros_cons] using
        i4_outer_log_expansion_of_differentiable h
    · have h : DifferentiableAt ℝ (fun x : ℝ => log (1 + x)) 0 := by
        exact (differentiableAt_const (1 : ℝ) |>.add differentiableAt_id).log (by norm_num)
      simpa [I4RayLetter.sign, I4RayLetter.factor, i4_outer_word_zeros_cons] using
        i4_outer_log_expansion_of_differentiable h
  | quadratic =>
    have h : DifferentiableAt ℝ (fun x : ℝ => log (1 + x + x ^ 2)) 0 := by
      exact ((differentiableAt_const (1 : ℝ) |>.add differentiableAt_id).add
        (differentiableAt_id.pow 2)).log (by norm_num)
    simpa [I4RayLetter.sign, I4RayLetter.factor, i4_outer_word_zeros_cons] using
      i4_outer_log_expansion_of_differentiable h

theorem i4_ray_word_single (a : I4RayLetter) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord [a] x = a.sign * log (a.factor x) := by
  have ha (t : ℝ) (ht : t ∈ Ioo 0 1) :
      HasDerivAt (i4RayWord [a]) (a.kernel t) t := by
    simpa only [show ∀ u, i4RayWord [] u = 1 from fun _ => rfl, mul_one] using
      i4_ray_word_deriv a [] ht
  have hb (t : ℝ) (ht : t ∈ Ioo 0 1) :
      HasDerivAt (fun u => a.sign * log (a.factor u)) (a.kernel t) t := by
    refine ((i4_hasDerivAt_ray_log_factor a ht).const_mul a.sign).congr_deriv ?_
    cases a with
    | harmonic b => cases b <;> simp [I4RayLetter.sign]
    | quadratic => simp [I4RayLetter.sign]
  apply i4_outer_eq_of_deriv_of_expansion ha hb _ (i4_ray_log_factor_expansion a) hx
  simpa using i4_ray_word_expansion [a]

end QED.ThreeLoopE

end
