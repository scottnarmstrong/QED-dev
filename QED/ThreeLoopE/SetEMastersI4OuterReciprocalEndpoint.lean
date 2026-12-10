/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalWord
public import QED.ThreeLoopE.SetEMastersI4OuterWordTransport
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Set (e), master I₄: finite parts of reciprocal interval words

Reversing the chart gives a solution normalized at the other endpoint.
Chen transport computes the endpoint finite part at the midpoint,
with the endpoint logarithms taken in the normalized chart.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

variable {α : Type*} {r : α → ℝ} {a b : α}

theorem i4_reciprocal_coordinate_reverse (hinj : Function.Injective r) (hab : a ≠ b)
    (e : α) :
    i4ReciprocalCoordinate r b a e = 1 - i4ReciprocalCoordinate r a b e := by
  have hL : r b - r a ≠ 0 := sub_ne_zero.mpr (hinj.ne hab.symm)
  have hL' : r a - r b ≠ 0 := sub_ne_zero.mpr (hinj.ne hab)
  unfold i4ReciprocalCoordinate
  field_simp [hL, hL']
  ring

theorem i4_reciprocal_coordinate_reverse_avoids (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1) (e : α) :
    i4ReciprocalCoordinate r b a e ∉ Ioo 0 1 := by
  rw [i4_reciprocal_coordinate_reverse hinj hab]
  intro hx
  exact hno e ⟨by linarith [hx.2], by linarith [hx.1]⟩

private theorem i4_reciprocal_kernel_reverse (hinj : Function.Injective r) (hab : a ≠ b)
    (e : α) (x : ℝ) :
    i4ReciprocalKernel r b a e (1 - x) = -i4ReciprocalKernel r a b e x := by
  simp only [i4ReciprocalKernel, i4_reciprocal_coordinate_reverse hinj hab, sub_sub_sub_cancel_left,
    ← neg_sub (i4ReciprocalCoordinate r a b e) x, inv_neg, neg_neg]

theorem i4_reciprocal_reverse_word_hasDerivAt [DecidableEq α]
    (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    (e : α) (w : List α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun t => i4ReciprocalWord r b a (e :: w) (1 - t))
      (i4ReciprocalKernel r a b e x * i4ReciprocalWord r b a w (1 - x)) x := by
  have hxx : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
  have hd := (i4_reciprocal_word_hasDerivAt hinj hab.symm
    (i4_reciprocal_coordinate_reverse_avoids hinj hab hno) e w hxx).comp x
    ((hasDerivAt_id' x).const_sub 1)
  exact hd.congr_deriv (by rw [i4_reciprocal_kernel_reverse hinj hab e x, neg_mul, mul_neg_one,
    neg_neg])

/-- The reciprocal word's finite value at the far endpoint in the unit chart. -/
noncomputable def i4ReciprocalEndpointWord [DecidableEq α]
    (r : α → ℝ) (a b : α) (w : List α) : ℝ :=
  i4OuterWordTransport (i4ReciprocalWord r a b)
    (fun u x => i4ReciprocalWord r b a u (1 - x)) [] w (1 / 2)

private theorem i4_word_transport_comp_apply (F G : List α → ℝ → ℝ) (f : ℝ → ℝ)
    (v w : List α) (x : ℝ) :
    i4OuterWordTransport (fun u t => F u (f t)) (fun u t => G u (f t)) v w x =
      i4OuterWordTransport F G v w (f x) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => simp only [i4OuterWordTransport, ih]

theorem i4_reciprocal_word_right_expansion [DecidableEq α]
    (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1) (w : List α) :
    ∃ P : Polynomial ℝ, P.coeff 0 = i4ReciprocalEndpointWord r a b w ∧
      I4OuterLogExpansion (𝓝[>] 0) (fun u => i4ReciprocalWord r a b w (1 - u)) P := by
  let F := i4ReciprocalWord r a b
  let G := fun v x => i4ReciprocalWord r b a v (1 - x)
  refine i4_outer_transport_right_expansion (F := fun u t => F u (1 - t))
    (G := fun u t => G u (1 - t)) (fun _ => rfl) ?_
    (i4ReciprocalEndpointWord r a b) ?_ w
  · intro u hu
    have H := i4_reciprocal_word_expansion hinj hab.symm
      (i4_reciprocal_coordinate_reverse_avoids hinj hab hno) u
    refine ⟨if I4OuterWordZeros b u then C ((u.length.factorial : ℝ)⁻¹) * X ^ u.length
      else 0, ?_, ?_⟩
    · split
      · have hL : u.length ≠ 0 := fun h => hu (List.length_eq_zero_iff.mp h)
        simp only [mul_coeff_zero, coeff_C_zero, coeff_X_pow, ite_eq_right (Ne.symm hL), mul_zero]
      · simp
    · simpa only [G, sub_sub_cancel] using H
  · intro u
    refine i4_outer_log_expansion_congr
      (i4_outer_log_expansion_const (𝓝[>] 0) (i4ReciprocalEndpointWord r a b u)) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [i4_word_transport_comp_apply, i4ReciprocalEndpointWord]
    have hn (x : ℝ) : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
    have h₀ : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
    have h₁ : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩
    exact i4_outer_word_transport_eq (K := i4ReciprocalKernel r a b) h₀ h₁
      (fun x _ => hn x) (fun x _ => hn x)
      (fun _ hx e v => i4_reciprocal_word_hasDerivAt hinj hab hno e v hx)
      (fun _ hx e v => i4_reciprocal_reverse_word_hasDerivAt hinj hab hno e v hx) u

end QED.ThreeLoopE

end
