/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayDensityWords
public import QED.ThreeLoopE.SetEMastersI4P2RayWord

/-!
# Set (e), master I₄: ray words of the density as integer tries

The density uses the kernel `1 / (x - 1)`, the final ray alphabet uses
`1 / (1 - x)`. A word changes by the parity of the number of these letters.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- The letter of the final ray alphabet. -/
def I4P2RayLetter.toRay : I4P2RayLetter → I4RayLetter
  | .zero => .harmonic .zero
  | .plus => .harmonic .negOne
  | .minus => .harmonic .one
  | .quad => .quadratic

/-- The sign of the change of kernel. -/
def I4P2RayLetter.toSign : I4P2RayLetter → ℤ
  | .minus => -1
  | _ => 1

/-- The product of the signs of a word, `(-1)` to the number of letters `minus`. -/
def i4P2RaySign (u : List I4P2RayLetter) : ℤ := (u.map I4P2RayLetter.toSign).prod

private theorem kernel_toRay (a : I4P2RayLetter) (x : ℝ) :
    i4P2RayKernel a x = a.toSign * a.toRay.kernel x := by
  cases a
  · simp [i4P2RayKernel, I4P2RayLetter.toSign, I4P2RayLetter.toRay, I4RayLetter.kernel,
      QED.Polylog.HPL.Letter.kernel]
  · simp [i4P2RayKernel, I4P2RayLetter.toSign, I4P2RayLetter.toRay, I4RayLetter.kernel,
      QED.Polylog.HPL.Letter.kernel]
  · simp only [i4P2RayKernel, I4P2RayLetter.toSign, I4P2RayLetter.toRay, I4RayLetter.kernel,
      QED.Polylog.HPL.Letter.kernel]
    rw [← neg_sub 1 x, inv_neg]
    push_cast
    simp
  · simp [i4P2RayKernel, I4P2RayLetter.toSign, I4P2RayLetter.toRay, I4RayLetter.kernel]

private theorem zeros_toRay (u : List I4P2RayLetter) :
    I4OuterWordZeros (.harmonic .zero) (u.map I4P2RayLetter.toRay) ↔
      I4OuterWordZeros .zero u := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.map_cons, i4_outer_word_zeros_cons, i4_outer_word_zeros_cons, ih]
    cases a <;> simp [I4P2RayLetter.toRay]

private theorem sign_of_zeros {u : List I4P2RayLetter} (h : I4OuterWordZeros .zero u) :
    i4P2RaySign u = 1 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨rfl, hu⟩ := i4_outer_word_zeros_cons.mp h
    rw [i4P2RaySign, List.map_cons, List.prod_cons, ← i4P2RaySign, ih hu]
    rfl

/-- A ray word of the density in the final ray alphabet. -/
theorem i4_p2_ray_word_toRay (u : List I4P2RayLetter) (x : ℝ) :
    i4OuterWord i4P2RayKernel .zero u x =
      i4P2RaySign u * i4RayWord (u.map I4P2RayLetter.toRay) x := by
  induction u generalizing x with
  | nil => simp [i4P2RaySign, i4RayWord, i4OuterWord]
  | cons a u ih =>
    by_cases h : I4OuterWordZeros .zero (a :: u)
    · rw [i4_outer_word_of_zeros h, sign_of_zeros h, i4RayWord,
        i4_outer_word_of_zeros ((zeros_toRay _).mpr h), List.length_map]
      push_cast
      ring
    · have h' : ¬I4OuterWordZeros (.harmonic .zero)
          (a.toRay :: u.map I4P2RayLetter.toRay) := fun H => h ((zeros_toRay (a :: u)).mp H)
      rw [List.map_cons, i4RayWord, i4OuterWord, i4OuterWord, ite_eq_right h, ite_eq_right h',
        ← intervalIntegral.integral_const_mul]
      congr 1
      funext t
      have hs : i4P2RaySign (a :: u) = a.toSign * i4P2RaySign u := rfl
      rw [ih, kernel_toRay, hs, i4RayWord]
      push_cast
      ring

/-- A ray word of the density as an integer trie. -/
theorem i4_p2_ray_word_tree (u : List I4P2RayLetter) (x : ℝ) :
    i4OuterWord i4P2RayKernel .zero u x =
      ((I4P2RayTree.ofWord (u.map I4P2RayLetter.toRay)).smul (i4P2RaySign u)).value
        u.length x := by
  rw [i4_p2_ray_word_toRay, I4P2RayTree.value_smul]
  have h := I4P2RayTree.value_ofWord (u.map I4P2RayLetter.toRay) x
  rw [List.length_map] at h
  rw [h]

end QED.ThreeLoopE

end
