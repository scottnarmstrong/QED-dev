/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterWordAlgebra
import QED.Polylog.HPLLowWeight

/-!
# Set (e), master I₄: rational letters of the final ray

The final chart uses the harmonic alphabet and the logarithmic
derivative of `1 + x + x²`. Words made entirely of harmonic letters
agree with the repository's harmonic polylogarithms.
-/

@[expose] public section

open Set Real Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- Rational factors in the final chart. -/
inductive I4RayLetter
  | harmonic (a : Letter)
  | quadratic
  deriving DecidableEq

/-- The factor indexed by a ray letter. -/
noncomputable def I4RayLetter.factor (a : I4RayLetter) (x : ℝ) : ℝ :=
  match a with
  | .harmonic .zero => x
  | .harmonic .one => 1 - x
  | .harmonic .negOne => 1 + x
  | .quadratic => 1 + x + x ^ 2

/-- The harmonic kernel or the logarithmic derivative of the quadratic factor. -/
noncomputable def I4RayLetter.kernel : I4RayLetter → ℝ → ℝ
  | .harmonic a => a.kernel
  | .quadratic => fun x => (1 + 2 * x) / (1 + x + x ^ 2)

/-- The sign relating a kernel to the logarithmic derivative of its factor. -/
def I4RayLetter.sign : I4RayLetter → ℝ
  | .harmonic .one => -1
  | _ => 1

/-- An iterated word in the final ray alphabet. -/
noncomputable def i4RayWord :=
  i4OuterWord I4RayLetter.kernel (.harmonic .zero)

theorem i4_ray_letter_factor_pos (a : I4RayLetter) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 < a.factor x := by
  cases a with
  | harmonic a =>
    cases a
    · exact hx.1
    · exact sub_pos.mpr hx.2
    · exact add_pos zero_lt_one hx.1
  | quadratic =>
    change 0 < 1 + x + x ^ 2
    nlinarith [hx.1]

theorem i4_ray_kernel_continuous (a : I4RayLetter) : ContinuousOn a.kernel (Ioo 0 1) := by
  cases a with
  | harmonic a => exact continuousOn_kernel a
  | quadratic =>
    exact (by fun_prop : ContinuousOn (fun x : ℝ => 1 + 2 * x) (Ioo 0 1)).div
      (by fun_prop) (fun _ hx => (i4_ray_letter_factor_pos .quadratic hx).ne')

theorem i4_ray_kernel_bounded (a : I4RayLetter) (ha : a ≠ .harmonic .zero)
    (b : ℝ) (hb : b < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) b, |a.kernel t| ≤ M := by
  cases a with
  | harmonic a =>
    refine ⟨(1 - b)⁻¹, inv_nonneg.mpr (sub_nonneg.mpr hb.le), fun t ht => ?_⟩
    exact abs_kernel_le (fun h => ha (congrArg I4RayLetter.harmonic h)) hb ht.1.le ht.2
  | quadratic =>
    refine ⟨3, by norm_num, fun t ht => ?_⟩
    have ht' : 0 < t := ht.1
    have hb' : t < 1 := ht.2.trans_lt hb
    change |(1 + 2 * t) / (1 + t + t ^ 2)| ≤ 3
    have hd : 0 < 1 + t + t ^ 2 := by positivity
    rw [abs_of_pos (div_pos (by positivity) hd), div_le_iff₀ hd]
    nlinarith

theorem i4_ray_word_deriv (a : I4RayLetter) (w : List I4RayLetter) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    HasDerivAt (i4RayWord (a :: w)) (a.kernel x * i4RayWord w x) x :=
  i4_hasDerivAt_outer_word_cons (K := I4RayLetter.kernel) (z := .harmonic .zero)
    (fun _ => rfl) i4_ray_kernel_continuous i4_ray_kernel_bounded
    a w hx

theorem i4_ray_word_expansion (w : List I4RayLetter) :
    I4OuterLogExpansion (𝓝[>] 0) (i4RayWord w)
      (if I4OuterWordZeros (.harmonic .zero) w then C ((w.length.factorial : ℝ)⁻¹) * X ^ w.length
        else 0) :=
  i4_outer_word_expansion_zero (K := I4RayLetter.kernel) (z := .harmonic .zero)
    (fun _ => rfl) i4_ray_kernel_continuous i4_ray_kernel_bounded w

theorem i4_ray_word_shuffle (w v : List I4RayLetter) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RayWord w x * i4RayWord v x = ((shuffle w v).map fun l => i4RayWord l x).sum :=
  i4_outer_word_shuffle (K := I4RayLetter.kernel) (z := .harmonic .zero)
    (fun _ => rfl) i4_ray_kernel_continuous i4_ray_kernel_bounded w v hx

private theorem i4_ray_word_zeros_harmonic (w : List Letter) :
    I4OuterWordZeros (.harmonic .zero) (w.map I4RayLetter.harmonic) ↔ AllZero w := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.map_cons, i4_outer_word_zeros_cons, I4RayLetter.harmonic.injEq,
      allZero_cons, ih]

theorem i4_ray_word_harmonic (w : List Letter) (x : ℝ) :
    i4RayWord (w.map I4RayLetter.harmonic) x = hpl w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    by_cases hw : AllZero (a :: w)
    · rw [i4RayWord, i4_outer_word_of_zeros ((i4_ray_word_zeros_harmonic _).2 hw),
        hpl_of_allZero hw, List.length_map]
    · have h : ¬I4OuterWordZeros (.harmonic .zero) ((a :: w).map I4RayLetter.harmonic) :=
        fun h => hw ((i4_ray_word_zeros_harmonic _).1 h)
      rw [hpl_cons_of_not_allZero hw]
      simp only [List.map_cons] at h ⊢
      simp only [i4RayWord, i4OuterWord, ite_eq_right h, I4RayLetter.kernel]
      simp_rw [show i4OuterWord I4RayLetter.kernel (.harmonic .zero) = i4RayWord from rfl, ih]

theorem i4_hasDerivAt_ray_log_factor (a : I4RayLetter) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun t => log (a.factor t)) (a.sign * a.kernel x) x := by
  have h := (i4_ray_letter_factor_pos a hx).ne'
  cases a with
  | harmonic a =>
    cases a
    · simpa only [I4RayLetter.factor, I4RayLetter.sign, I4RayLetter.kernel, Letter.kernel,
        one_mul] using hasDerivAt_log h
    · have hd := ((hasDerivAt_id' x).const_sub 1).log h
      simpa only [I4RayLetter.factor, I4RayLetter.sign, I4RayLetter.kernel, Letter.kernel,
        neg_div, one_div, neg_one_mul] using hd
    · have hd := ((hasDerivAt_id' x).const_add 1).log h
      simpa only [I4RayLetter.factor, I4RayLetter.sign, I4RayLetter.kernel, Letter.kernel,
        one_mul, one_div] using hd
  | quadratic =>
    have hd := (((hasDerivAt_id' x).const_add 1).add ((hasDerivAt_id' x).pow 2)).log h
    refine hd.congr_deriv ?_
    dsimp [I4RayLetter.sign, I4RayLetter.kernel]
    ring

end QED.ThreeLoopE

end
