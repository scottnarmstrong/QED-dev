/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalEndpoint
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Set (e), master I₄: change of tangential scale

Changing the initial logarithm by a constant is a convolution over
pure initial-root suffixes. The shifted functions satisfy the same
word differential in the integration coordinate.
-/

@[expose] public section

open Real Set Filter Topology Polynomial

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

/-- Value of a constant logarithmic tangent on a pure initial-root word. -/
noncomputable def i4OuterTangentValue (a : α) (c : ℝ) (w : List α) : ℝ :=
  if I4OuterWordZeros a w then c ^ w.length / (w.length.factorial : ℝ) else 0

/-- Sum over decompositions of the right-hand word, appending its prefix to the left-hand word. -/
noncomputable def i4OuterWordShift (F : List α → ℝ → ℝ) (a : α) (c : ℝ)
    (v : List α) : List α → ℝ → ℝ
  | [] => F v
  | e :: w => fun x => i4OuterTangentValue a c (e :: w) * F v x +
    i4OuterWordShift F a c (v ++ [e]) w x

theorem i4_outer_word_shift_prepend_hasDerivAt {F : List α → ℝ → ℝ} {a e : α} {c x k : ℝ}
    (hF : ∀ w, HasDerivAt (F (e :: w)) (k * F w x) x) (v w : List α) :
    HasDerivAt (i4OuterWordShift F a c (e :: v) w)
      (k * i4OuterWordShift F a c v w x) x := by
  induction w generalizing v with
  | nil => exact hF v
  | cons d w ih =>
    simp only [i4OuterWordShift, List.cons_append]
    exact (((hF v).const_mul _).add (ih (v ++ [d]))).congr_deriv (by ring)

theorem i4_outer_word_shift_hasDerivAt {F : List α → ℝ → ℝ} {a e : α} {c x k : ℝ}
    (h0 : HasDerivAt (F []) 0 x) (hF : ∀ w, HasDerivAt (F (e :: w)) (k * F w x) x)
    (w : List α) :
    HasDerivAt (i4OuterWordShift F a c [] (e :: w))
      (k * i4OuterWordShift F a c [] w x) x := by
  simp only [i4OuterWordShift, List.nil_append]
  exact ((h0.const_mul _).add (i4_outer_word_shift_prepend_hasDerivAt hF [] w)).congr_deriv
    (by rw [mul_zero, zero_add])

private theorem i4_outer_word_shift_pure_zero_expansion {F : List α → ℝ → ℝ}
    {a : α} {c : ℝ} {v : List α} (hv : ¬ I4OuterWordZeros a v)
    (hF : ∀ w, ¬ I4OuterWordZeros a w → I4OuterLogExpansion (𝓝[>] 0) (F w) 0)
    (w : List α) :
    I4OuterLogExpansion (𝓝[>] 0) (i4OuterWordShift F a c v w) 0 := by
  induction w generalizing v with
  | nil => exact hF v hv
  | cons e w ih =>
    have hv' : ¬ I4OuterWordZeros a (v ++ [e]) := fun h =>
      hv (fun d hd => h d (List.mem_append_left _ hd))
    simpa only [i4OuterWordShift, mul_zero, zero_add] using
      i4_outer_log_expansion_add (i4_outer_log_expansion_mul_const (hF v hv)
        (i4OuterTangentValue a c (e :: w))) (ih hv')

theorem i4_outer_word_shift_nonpure_zero_expansion {F : List α → ℝ → ℝ}
    {a : α} {c : ℝ}
    (hF : ∀ w, ¬ I4OuterWordZeros a w → I4OuterLogExpansion (𝓝[>] 0) (F w) 0)
    {v w : List α} (hn : ¬ I4OuterWordZeros a (v ++ w)) :
    I4OuterLogExpansion (𝓝[>] 0) (i4OuterWordShift F a c v w) 0 := by
  induction w generalizing v with
  | nil => exact hF v (by simpa only [List.append_nil] using hn)
  | cons e w ih =>
    by_cases hv : I4OuterWordZeros a v
    · have htail : ¬ I4OuterWordZeros a (e :: w) := fun h =>
        hn (fun d hd => (List.mem_append.mp hd).elim (hv d) (h d))
      have hn' : ¬ I4OuterWordZeros a ((v ++ [e]) ++ w) := by
        simpa only [List.append_assoc, List.singleton_append] using hn
      simpa only [i4OuterWordShift, i4OuterTangentValue, ite_eq_right htail, zero_mul,
        zero_add] using ih hn'
    · exact i4_outer_word_shift_pure_zero_expansion hv hF (e :: w)

end QED.ThreeLoopE

end
