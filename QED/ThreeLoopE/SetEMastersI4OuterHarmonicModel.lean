/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterTwoRootModel
import QED.Polylog.HPLRegular

/-!
# Set (e), master I₄: the harmonic model in the reciprocal convention

The harmonic kernel at one changes sign in the reciprocal
convention. This sign accounts for the difference between
the two definitions of the same word.
-/

@[expose] public section

open Set Real QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- Kernel sign in the reciprocal convention, for one harmonic letter. -/
def i4OuterHarmonicSign : Letter → ℝ
  | .zero | .negOne => 1
  | .one => -1

/-- Product of the kernel signs of the letters of a word. -/
def i4OuterHarmonicWordSign (w : List Letter) : ℝ := (w.map i4OuterHarmonicSign).prod

theorem i4_outer_harmonic_word_sign_square (w : List Letter) :
    i4OuterHarmonicWordSign w * i4OuterHarmonicWordSign w = 1 := by
  induction w with
  | nil => simp [i4OuterHarmonicWordSign]
  | cons a w ih =>
    change (i4OuterHarmonicSign a * i4OuterHarmonicWordSign w) *
      (i4OuterHarmonicSign a * i4OuterHarmonicWordSign w) = 1
    cases a <;> simpa [i4OuterHarmonicSign] using ih

private theorem i4_harmonic_model_kernel_eq (a : Letter) (x : ℝ) :
    i4ReciprocalKernel i4OuterHarmonicRoot .zero .one a x =
      i4OuterHarmonicSign a * a.kernel x := by
  cases a
  · simp [i4ReciprocalKernel, i4ReciprocalCoordinate, i4OuterHarmonicRoot, i4OuterHarmonicSign,
      Letter.kernel]
  · simp only [i4ReciprocalKernel, i4ReciprocalCoordinate, i4OuterHarmonicRoot,
      i4OuterHarmonicSign, Letter.kernel, sub_zero, div_one, neg_one_mul]
    rw [← neg_sub 1 x, inv_neg]
  · simp [i4ReciprocalKernel, i4ReciprocalCoordinate, i4OuterHarmonicRoot, i4OuterHarmonicSign,
      Letter.kernel, add_comm]

private theorem i4_harmonic_model_zeros (w : List Letter) :
    I4OuterWordZeros .zero w ↔ AllZero w := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [i4_outer_word_zeros_cons, allZero_cons, ih]

private theorem i4_harmonic_model_sign_zero {w : List Letter} (h : I4OuterWordZeros .zero w) :
    i4OuterHarmonicWordSign w = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨rfl, h'⟩ := i4_outer_word_zeros_cons.mp h
    change 1 * i4OuterHarmonicWordSign w = 1
    rw [one_mul, ih h']

theorem i4_outer_harmonic_model_word (w : List Letter) (x : ℝ) :
    i4ReciprocalWord i4OuterHarmonicRoot .zero .one w x =
      i4OuterHarmonicWordSign w * hpl w x := by
  induction w generalizing x with
  | nil => simp [i4ReciprocalWord, i4OuterWord, i4OuterHarmonicWordSign]
  | cons e w ih =>
    by_cases h : I4OuterWordZeros .zero (e :: w)
    · rw [i4ReciprocalWord, i4_outer_word_of_zeros h, i4_harmonic_model_sign_zero h,
        hpl_of_allZero ((i4_harmonic_model_zeros _).1 h), one_mul]
    · have h' : ¬ AllZero (e :: w) := fun h' => h ((i4_harmonic_model_zeros _).2 h')
      rw [i4ReciprocalWord, i4OuterWord, ite_eq_right h, hpl_cons_of_not_allZero h']
      simp_rw [i4_harmonic_model_kernel_eq, show
        i4OuterWord (i4ReciprocalKernel i4OuterHarmonicRoot .zero .one) .zero =
          i4ReciprocalWord i4OuterHarmonicRoot .zero .one from rfl, ih]
      simp only [i4OuterHarmonicWordSign, List.map_cons, List.prod_cons]
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext t
      ring

end QED.ThreeLoopE

end
