/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterWordAlgebra
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Set (e), master I₄: iterated words on a reciprocal interval

An affine chart puts an interval between two consecutive roots on
the unit interval. The root at the initial endpoint gives the
reciprocal kernel, and all other kernels are bounded near zero.
-/

@[expose] public section

open Set Real Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.ThreeLoopE

variable {α : Type*}

/-- The location of a physical root after affine normalization. -/
noncomputable def i4ReciprocalCoordinate (r : α → ℝ) (a b e : α) : ℝ :=
  (r e - r a) / (r b - r a)

/-- The logarithmic kernel in a reciprocal interval. -/
noncomputable def i4ReciprocalKernel (r : α → ℝ) (a b e : α) (x : ℝ) : ℝ :=
  (x - i4ReciprocalCoordinate r a b e)⁻¹

/-- An iterated reciprocal word with unit tangential scale at the initial endpoint. -/
noncomputable def i4ReciprocalWord [DecidableEq α] (r : α → ℝ) (a b : α) :=
  i4OuterWord (i4ReciprocalKernel r a b) a

variable {r : α → ℝ} {a b : α}

theorem i4_reciprocal_kernel_at_start (r : α → ℝ) (a b : α) (x : ℝ) :
    i4ReciprocalKernel r a b a x = x⁻¹ := by
  simp [i4ReciprocalKernel, i4ReciprocalCoordinate]

theorem i4_reciprocal_coordinate_at_end (hr : Function.Injective r) (hab : a ≠ b) :
    i4ReciprocalCoordinate r a b b = 1 :=
  div_self (sub_ne_zero.mpr (hr.ne hab.symm))

theorem i4_reciprocal_kernel_continuous
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1) (e : α) :
    ContinuousOn (i4ReciprocalKernel r a b e) (Ioo 0 1) := by
  refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
  intro x hx
  change x - i4ReciprocalCoordinate r a b e ≠ 0
  exact sub_ne_zero.mpr (fun h => hno e (h ▸ hx))

theorem i4_reciprocal_kernel_bounded (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    (e : α) (he : e ≠ a) (c : ℝ) (hc : c < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) c, |i4ReciprocalKernel r a b e t| ≤ M := by
  let R := i4ReciprocalCoordinate r a b e
  have hR : R ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hinj.ne he))
    (sub_ne_zero.mpr (hinj.ne hab.symm))
  rcases not_and_or.mp (hno e) with hL | hR'
  · have hL' : R < 0 := lt_of_le_of_ne (le_of_not_gt hL) hR
    have hpos : 0 < -R := neg_pos.mpr hL'
    refine ⟨(-R)⁻¹, inv_nonneg.mpr hpos.le, fun t ht => ?_⟩
    change |(t - R)⁻¹| ≤ (-R)⁻¹
    have hdist : -R ≤ t - R := by linarith [ht.1]
    rw [abs_of_pos (inv_pos.mpr (hpos.trans_le hdist))]
    exact inv_anti₀ hpos hdist
  · have hR' : 1 ≤ R := le_of_not_gt hR'
    have hpos : 0 < 1 - c := sub_pos.mpr hc
    refine ⟨(1 - c)⁻¹, inv_nonneg.mpr hpos.le, fun t ht => ?_⟩
    change |(t - R)⁻¹| ≤ (1 - c)⁻¹
    have hdist : 1 - c ≤ R - t := sub_le_sub hR' ht.2
    rw [abs_inv, abs_of_neg (sub_neg.mpr (sub_pos.mp (hpos.trans_le hdist))), neg_sub]
    exact inv_anti₀ hpos hdist

section Words

variable [DecidableEq α]
variable (hinj : Function.Injective r) (hab : a ≠ b)
variable (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)

include hinj hab hno

theorem i4_reciprocal_word_hasDerivAt (d : α) (w : List α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (i4ReciprocalWord r a b (d :: w))
      (i4ReciprocalKernel r a b d x * i4ReciprocalWord r a b w x) x :=
  i4_hasDerivAt_outer_word_cons (K := i4ReciprocalKernel r a b) (z := a)
    (i4_reciprocal_kernel_at_start r a b) (i4_reciprocal_kernel_continuous hno)
    (i4_reciprocal_kernel_bounded hinj hab hno) d w hx

theorem i4_reciprocal_word_expansion (w : List α) :
    I4OuterLogExpansion (𝓝[>] 0) (i4ReciprocalWord r a b w)
      (if I4OuterWordZeros a w then C ((w.length.factorial : ℝ)⁻¹) * X ^ w.length else 0) :=
  i4_outer_word_expansion_zero (K := i4ReciprocalKernel r a b) (z := a)
    (i4_reciprocal_kernel_at_start r a b) (i4_reciprocal_kernel_continuous hno)
    (i4_reciprocal_kernel_bounded hinj hab hno) w

theorem i4_reciprocal_word_shuffle (w v : List α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4ReciprocalWord r a b w x * i4ReciprocalWord r a b v x =
      ((shuffle w v).map fun l => i4ReciprocalWord r a b l x).sum :=
  i4_outer_word_shuffle (K := i4ReciprocalKernel r a b) (z := a)
    (i4_reciprocal_kernel_at_start r a b) (i4_reciprocal_kernel_continuous hno)
    (i4_reciprocal_kernel_bounded hinj hab hno) w v hx

theorem i4_reciprocal_word_physical_hasDerivAt {p : ℝ}
    (hp : (p - r a) / (r b - r a) ∈ Ioo 0 1) (d : α) (w : List α) :
    HasDerivAt (fun t => i4ReciprocalWord r a b (d :: w) ((t - r a) / (r b - r a)))
      ((p - r d)⁻¹ * i4ReciprocalWord r a b w ((p - r a) / (r b - r a))) p := by
  have hL : r b - r a ≠ 0 := sub_ne_zero.mpr (hinj.ne hab.symm)
  have he : (p - r a) / (r b - r a) - i4ReciprocalCoordinate r a b d =
      (p - r d) / (r b - r a) := by
    rw [i4ReciprocalCoordinate, ← sub_div]
    congr 1
    ring
  have hD := (i4_reciprocal_word_hasDerivAt hinj hab hno d w hp).comp p
    (((hasDerivAt_id' p).sub_const (r a)).div_const (r b - r a))
  refine hD.congr_deriv ?_
  simp only [i4ReciprocalKernel, he, one_div, inv_div]
  calc
    _ = ((r b - r a) * (r b - r a)⁻¹) *
        ((p - r d)⁻¹ * i4ReciprocalWord r a b w ((p - r a) / (r b - r a))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hL, one_mul]

end Words

end QED.ThreeLoopE

end
