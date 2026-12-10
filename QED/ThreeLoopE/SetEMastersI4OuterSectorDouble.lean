/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorSingle
public import QED.ThreeLoopE.SetEMastersI4P1OuterLogEndpoint

/-!
# Set (e), master I₄: double-letter endpoint words

At weight two, a reciprocal word is the existing single-log
primitive with its initial finite part and initial log offset
removed. The formula also covers repeated roots.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

/-- Primitive obtained after integrating the normalized single-letter word. -/
noncomputable def i4OuterDoubleWordPrim (u v t : ℝ) : ℝ :=
  i4OuterLogPolePrim v u t - log v * log (t - u)

/-- One-sided expansion of the double-word primitive. -/
noncomputable def i4OuterDoubleWordPoly (u v e s : ℝ) : Polynomial ℝ :=
  i4OuterLogPolePolynomial v u e s - C (log v) * i4OuterAffineLogPolynomial u e s

private theorem i4_outer_double_word_expansion (u v e s : ℝ) (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun t => i4OuterDoubleWordPrim u v (e + s * t))
      (i4OuterDoubleWordPoly u v e s) :=
  i4_outer_log_expansion_sub (i4_outer_log_pole_endpoint v u e hs)
    (i4_outer_log_expansion_mul_const (i4_outer_affine_log_endpoint u e hs) (log v))

theorem i4_reciprocal_double_eq_primitive {r : α → ℝ} {a b : α}
    (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    (c d : α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    let u := i4ReciprocalCoordinate r a b c
    let v := i4ReciprocalCoordinate r a b d
    i4ReciprocalWord r a b [c, d] x =
      i4OuterDoubleWordPrim u v x - (i4OuterDoubleWordPoly u v 0 1).coeff 0 := by
  let u := i4ReciprocalCoordinate r a b c
  let v := i4ReciprocalCoordinate r a b d
  let P := i4OuterDoubleWordPoly u v 0 1
  let L := i4OuterDoubleWordPrim u v
  let D (t : ℝ) := i4ReciprocalKernel r a b c t * i4ReciprocalWord r a b [d] t
  change i4ReciprocalWord r a b [c, d] x = L x - P.coeff 0
  have H := i4_reciprocal_word_expansion hinj hab hno [c, d]
  have hP : I4OuterLogExpansion (𝓝[>] 0) L P := by
    simpa only [zero_add, one_mul, L, P] using i4_outer_double_word_expansion u v 0 1 one_ne_zero
  have hG := i4_outer_log_expansion_sub hP (i4_outer_log_expansion_const (𝓝[>] 0) (P.coeff 0))
  refine i4_outer_eq_of_deriv_of_constant_coeff (d := D)
    (fun _ ht => i4_reciprocal_word_hasDerivAt hinj hab hno c [d] ht)
    ?_ H hG ?_ hx
  · intro t ht
    have hu : t ≠ u := fun h => hno c (by simpa only [h, u] using ht)
    have hv : t ≠ v := fun h => hno d (by simpa only [h, v] using ht)
    have h := (i4_hasDerivAt_outer_log_pole hv hu).sub
      ((((hasDerivAt_id' t).sub_const u).log (sub_ne_zero.mpr hu)).const_mul (log v))
    refine (h.sub_const (P.coeff 0)).congr_deriv ?_
    change log (t - v) / (t - u) - log v * (1 / (t - u)) = D t
    unfold D
    rw [i4_reciprocal_single_eq_log hinj hab hno d ht]
    change _ = (t - u)⁻¹ * (log (t - v) - log v)
    ring
  · rw [coeff_sub, coeff_C_zero, sub_self]
    split <;> simp [mul_coeff_zero, coeff_X_pow]

theorem i4_reciprocal_endpoint_double_eq_poly {r : α → ℝ} {a b : α}
    (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1) (c d : α) :
    let u := i4ReciprocalCoordinate r a b c
    let v := i4ReciprocalCoordinate r a b d
    i4ReciprocalEndpointWord r a b [c, d] = (i4OuterDoubleWordPoly u v 1 (-1)).coeff 0 -
      (i4OuterDoubleWordPoly u v 0 1).coeff 0 := by
  let u := i4ReciprocalCoordinate r a b c
  let v := i4ReciprocalCoordinate r a b d
  let P := i4OuterDoubleWordPoly u v 0 1
  let R := i4OuterDoubleWordPoly u v 1 (-1)
  obtain ⟨Q, hQ, hG⟩ := i4_reciprocal_word_right_expansion hinj hab hno [c, d]
  have hR : I4OuterLogExpansion (𝓝[>] 0) (fun t => i4OuterDoubleWordPrim u v (1 - t)) R := by
    simpa only [R, neg_one_mul, sub_eq_add_neg] using
      i4_outer_double_word_expansion u v 1 (-1) (by norm_num)
  have he := i4_outer_log_expansion_sub hR
    (i4_outer_log_expansion_const (𝓝[>] 0) (P.coeff 0))
  have hz : I4OuterLogExpansion (𝓝[>] (0 : ℝ)) (fun _ => 0) (Q - (R - C (P.coeff 0))) := by
    refine i4_outer_log_expansion_congr (i4_outer_log_expansion_sub hG he) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht' : 1 - t ∈ Ioo 0 1 := ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩
    exact sub_eq_zero.mpr (i4_reciprocal_double_eq_primitive hinj hab hno c d ht')
  have H := i4_outer_finite_part_eq tendsto_log_nhdsGT_zero tendsto_const_nhds hz
  rw [coeff_sub, coeff_sub, coeff_C_zero, hQ] at H
  exact sub_eq_zero.mp H.symm

end QED.ThreeLoopE

end
