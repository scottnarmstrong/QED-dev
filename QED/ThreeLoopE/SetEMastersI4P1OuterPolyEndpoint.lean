/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterLogEndpoint

/-!
# Set (e), master I₄: polynomial-weight primitives at an endpoint

Polynomial coefficients can be evaluated directly at the endpoint.
Their products with affine logarithms use the logarithmic expansion
algebra, including when a coefficient vanishes at the endpoint.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

theorem i4_outer_smooth_shift_expansion {F : ℝ → ℝ} {e s : ℝ} (h : DifferentiableAt ℝ F e) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => F (e + s * u)) (C (F e)) := by
  have hd : DifferentiableAt ℝ (fun u : ℝ => e + s * u) 0 := by fun_prop
  have he : DifferentiableAt ℝ F (e + s * 0) := by simpa only [mul_zero, add_zero] using h
  have H := i4_outer_log_expansion_of_differentiable (he.comp 0 hd)
  simpa only [Function.comp_def, mul_zero, add_zero] using H

theorem i4_outer_poly_prim_endpoint (n : Bool) (e s : ℝ) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4OuterPolyPrim n (e + s * u))
      (C (i4OuterPolyPrim n e)) := by
  apply i4_outer_smooth_shift_expansion
  cases n
  · change DifferentiableAt ℝ (fun u : ℝ => u) e
    fun_prop
  · change DifferentiableAt ℝ (fun u : ℝ => u ^ 2 / 2) e
    fun_prop

/-- The endpoint polynomial of a polynomial-weight single logarithm primitive. -/
noncomputable def i4OuterLogPolyPolynomial (n : Bool) (a e s : ℝ) : Polynomial ℝ :=
  if n then
    C ((e ^ 2 - a ^ 2) / 2) * i4OuterAffineLogPolynomial a e s - C (e ^ 2 / 4 + a * e / 2)
  else C (e - a) * i4OuterAffineLogPolynomial a e s - C e

theorem i4_outer_log_poly_endpoint (a e : ℝ) (n : Bool) {s : ℝ} (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4OuterLogPolyPrim n a (e + s * u))
      (i4OuterLogPolyPolynomial n a e s) := by
  have hl := i4_outer_affine_log_endpoint a e hs
  cases n
  · have hx := i4_outer_smooth_shift_expansion (e := e) (s := s)
      (F := fun u => u) (by fun_prop)
    have h := i4_outer_smooth_shift_expansion (e := e) (s := s)
      (F := fun u => u - a) (by fun_prop)
    exact i4_outer_log_expansion_sub (i4_outer_log_expansion_mul h hl) hx
  · have h := i4_outer_smooth_shift_expansion (e := e) (s := s)
      (F := fun u => (u ^ 2 - a ^ 2) / 2) (by fun_prop)
    have h₀ := i4_outer_smooth_shift_expansion (e := e) (s := s)
      (F := fun u => u ^ 2 / 4 + a * u / 2) (by fun_prop)
    refine i4_outer_log_expansion_congr
      (i4_outer_log_expansion_sub (i4_outer_log_expansion_mul h hl) h₀) ?_
    exact Eventually.of_forall fun u => by simp only [i4OuterLogPolyPrim, ite_true]; ring

/-- The endpoint polynomial for a logarithm times a polynomial over a pole. -/
noncomputable def i4OuterLogPolyOverPolePolynomial (n : Bool) (a b e s : ℝ) : Polynomial ℝ :=
  if n then C (1 / 2) *
    (i4OuterLogPolyPolynomial true a e s + C b * i4OuterLogPolyPolynomial false a e s +
      C (b ^ 2) * i4OuterLogPolePolynomial a b e s)
  else i4OuterLogPolyPolynomial false a e s + C b * i4OuterLogPolePolynomial a b e s

theorem i4_outer_log_poly_over_pole_endpoint (a b e : ℝ) (n : Bool) {s : ℝ} (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4OuterLogPolyOverPolePrim n a b (e + s * u))
      (i4OuterLogPolyOverPolePolynomial n a b e s) := by
  have h₀ := i4_outer_log_poly_endpoint a e false hs
  have h₁ := i4_outer_log_poly_endpoint a e true hs
  have hP := i4_outer_log_pole_endpoint a b e hs
  cases n
  · exact i4_outer_log_expansion_add h₀ (i4_outer_log_expansion_mul_const hP b)
  · refine i4_outer_log_expansion_congr (i4_outer_log_expansion_mul_const
      (i4_outer_log_expansion_add (i4_outer_log_expansion_add h₁
        (i4_outer_log_expansion_mul_const h₀ b))
        (i4_outer_log_expansion_mul_const hP (b ^ 2))) (1 / 2)) ?_
    exact Eventually.of_forall fun u => by simp only [i4OuterLogPolyOverPolePrim, ite_true]; ring

/-- The endpoint polynomial of a polynomial-weight product of affine logarithms. -/
noncomputable def i4OuterLogProductPolyPolynomial (n : Bool) (a b e s : ℝ) : Polynomial ℝ :=
  C (i4OuterPolyPrim n e) * i4OuterAffineLogPolynomial a e s * i4OuterAffineLogPolynomial b e s -
    i4OuterLogPolyOverPolePolynomial n a b e s - i4OuterLogPolyOverPolePolynomial n b a e s

theorem i4_outer_log_product_poly_endpoint (a b e : ℝ) (n : Bool) {s : ℝ} (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4OuterLogProductPolyPrim n a b (e + s * u))
      (i4OuterLogProductPolyPolynomial n a b e s) :=
  i4_outer_log_expansion_sub (i4_outer_log_expansion_sub
    (i4_outer_log_expansion_mul (i4_outer_log_expansion_mul (i4_outer_poly_prim_endpoint n e s)
      (i4_outer_affine_log_endpoint a e hs)) (i4_outer_affine_log_endpoint b e hs))
    (i4_outer_log_poly_over_pole_endpoint a b e n hs))
    (i4_outer_log_poly_over_pole_endpoint b a e n hs)

/-- The endpoint polynomial of the integral of a polynomial primitive over a pole. -/
noncomputable def i4OuterPolyOverPolePolynomial (n : Bool) (b e s : ℝ) : Polynomial ℝ :=
  if n then C (1 / 2) *
    (C (e ^ 2 / 2 + b * e) + C (b ^ 2) * i4OuterAffineLogPolynomial b e s)
  else C e + C b * i4OuterAffineLogPolynomial b e s

theorem i4_outer_poly_over_pole_endpoint (b e : ℝ) (n : Bool) {s : ℝ} (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4OuterPolyOverPolePrim n b (e + s * u))
      (i4OuterPolyOverPolePolynomial n b e s) := by
  have hL := i4_outer_affine_log_endpoint b e hs
  cases n
  · exact i4_outer_log_expansion_add
      (i4_outer_smooth_shift_expansion (F := fun u => u) (by fun_prop))
      (i4_outer_log_expansion_mul_const hL b)
  · refine i4_outer_log_expansion_congr (i4_outer_log_expansion_mul_const
      (i4_outer_log_expansion_add (i4_outer_smooth_shift_expansion
        (s := s) (F := fun u => u ^ 2 / 2 + b * u) (by fun_prop))
        (i4_outer_log_expansion_mul_const hL (b ^ 2))) (1 / 2)) ?_
    exact Eventually.of_forall fun u => by simp only [i4OuterPolyOverPolePrim, ite_true]; ring

end QED.ThreeLoopE

end
