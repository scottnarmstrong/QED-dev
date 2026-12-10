/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterDilogEndpoint
public import QED.ThreeLoopE.SetEMastersI4P1OuterRay

/-!
# Set (e), master I₄: endpoint polynomial of the full linear primitive

The terms of the primitive are a finite sum of weighted elementary
and polylogarithmic expressions. Their endpoint polynomials combine by
linearity, and the finite limit is their constant coefficient.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- Select the endpoint polynomial of a weighted transcendental factor. -/
noncomputable def i4OuterAtomPolynomial (w : I4OuterWeight) (a : I4OuterAtom)
    (z e s : ℝ) : Polynomial ℝ :=
  match w, a with
  | .poly n, .unit => C (i4OuterPolyPrim n e)
  | .poly n, .log r => i4OuterLogPolyPolynomial n (r.value z) e s
  | .poly n, .logProduct r q => i4OuterLogProductPolyPolynomial n (r.value z) (q.value z) e s
  | .poly n, .dilog a => i4OuterDilogPolyPolynomial n a z e s
  | .pole p, .unit => i4OuterAffineLogPolynomial (p.value z) e s
  | .pole p, .log r => i4OuterLogPolePolynomial (r.value z) (p.value z) e s
  | .pole p, .logProduct r q =>
    i4OuterLogProductPolePolynomial (r.value z) (q.value z) (p.value z) e s
  | .pole p, .dilog a => i4OuterDilogPolePolynomial a z (p.value z) e s

private theorem i4_outer_atom_expansion (w : I4OuterWeight) (a : I4OuterAtom)
    {z : ℝ} (hz : z ∈ Ioo 0 1) (e : ℝ) {s : ℝ} (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4OuterAtomPrim w a z (e + s * u))
      (i4OuterAtomPolynomial w a z e s) := by
  cases w with
  | poly n =>
    cases a with
    | unit => exact i4_outer_poly_prim_endpoint n e s
    | log r => exact i4_outer_log_poly_endpoint (r.value z) e n hs
    | logProduct r q => exact i4_outer_log_product_poly_endpoint (r.value z) (q.value z) e n hs
    | dilog a => exact i4_outer_dilog_poly_endpoint n a hz e hs
  | pole p =>
    cases a with
    | unit => exact i4_outer_affine_log_endpoint (p.value z) e hs
    | log r => exact i4_outer_log_pole_endpoint (r.value z) (p.value z) e hs
    | logProduct r q => exact i4_outer_log_product_endpoint (r.value z) (q.value z) (p.value z) e hs
    | dilog a => exact i4_outer_dilog_pole_endpoint a hz (p.value z) e hs

/-- The endpoint polynomial of the full primitive on one sector. -/
noncomputable def i4P1OuterPrimPolynomial (j : I4OuterSector) (z e s : ℝ) : Polynomial ℝ :=
  ((i4P1OuterTerms j z).map fun (c, w, a) => C c * i4OuterAtomPolynomial w a z e s).sum

theorem i4_outer_prim_expansion (j : I4OuterSector) {z : ℝ} (hz : z ∈ Ioo 0 1)
    (e : ℝ) {s : ℝ} (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4P1OuterPrim j z (e + s * u))
      (i4P1OuterPrimPolynomial j z e s) := by
  exact i4_outer_log_expansion_sum (i4P1OuterTerms j z) _ _ fun (c, w, a) _ =>
    i4_outer_log_expansion_mul_const (i4_outer_atom_expansion w a hz e hs) c

private theorem i4_tendsto_shift_right (e : ℝ) :
    Tendsto (fun u => e + u) (𝓝[>] 0) (𝓝[>] e) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have h : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using h.const_add e
  · filter_upwards [self_mem_nhdsWithin] with u hu
    change e < e + u
    linarith [mem_Ioi.mp hu]

private theorem i4_tendsto_shift_left (e : ℝ) :
    Tendsto (fun u => e - u) (𝓝[>] 0) (𝓝[<] e) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have h : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using h.const_sub e
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact sub_lt_self e hu

theorem i4_outer_prim_right_eq (j : I4OuterSector) {z e L : ℝ} (hz : z ∈ Ioo 0 1)
    (h : Tendsto (i4P1OuterPrim j z) (𝓝[>] e) (𝓝 L)) :
    L = (i4P1OuterPrimPolynomial j z e 1).coeff 0 := by
  refine i4_outer_finite_part_eq tendsto_log_nhdsGT_zero ?_
    (i4_outer_prim_expansion j hz e one_ne_zero)
  simpa only [one_mul, Function.comp_def] using h.comp (i4_tendsto_shift_right e)

theorem i4_outer_prim_left_eq (j : I4OuterSector) {z e L : ℝ} (hz : z ∈ Ioo 0 1)
    (h : Tendsto (i4P1OuterPrim j z) (𝓝[<] e) (𝓝 L)) :
    L = (i4P1OuterPrimPolynomial j z e (-1)).coeff 0 := by
  refine i4_outer_finite_part_eq tendsto_log_nhdsGT_zero ?_
    (i4_outer_prim_expansion j hz e (by norm_num))
  simpa only [neg_one_mul, sub_eq_add_neg, Function.comp_def] using
    h.comp (i4_tendsto_shift_left e)

end QED.ThreeLoopE

end
