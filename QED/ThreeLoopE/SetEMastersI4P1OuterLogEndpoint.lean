/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterRatioSquareEndpoint

/-!
# Set (e), master I₄: the linear logarithmic primitives at an endpoint

Select the signed affine representatives by their one-sided signs.
The branch expansions then give the finite parts of the simple-pole
primitives of one logarithm or a product of two logarithms.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- The endpoint polynomial of an affine logarithm. -/
noncomputable def i4OuterAffineLogPolynomial (a e s : ℝ) : Polynomial ℝ :=
  i4OuterRatioLogPolynomial (-a) 1 1 0 e s

theorem i4_outer_affine_log_endpoint (a e : ℝ) {s : ℝ} (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => log (e + s * u - a))
      (i4OuterAffineLogPolynomial a e s) := by
  refine i4_outer_log_expansion_congr
    (i4_outer_ratio_log_expansion (e := e) hs (a := -a) (b := 1) (c := 1) (d := 0)
      (Or.inr one_ne_zero) (Or.inl one_ne_zero)) ?_
  exact Eventually.of_forall fun u => by simp [i4OuterAffineRatio, neg_add_eq_sub]

/-- The endpoint polynomial for one affine logarithm over a simple pole. -/
noncomputable def i4OuterLogPolePolynomial (a k e s : ℝ) : Polynomial ℝ :=
  let L := i4OuterAffineLogPolynomial k e s
  if a = k then C (1 / 2) * L ^ 2
  else C (log (k - a)) * L - i4OuterRatioDilogPolynomial (-k) 1 (a - k) 0 e s

theorem i4_outer_log_pole_endpoint (a k e : ℝ) {s : ℝ} (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4OuterLogPolePrim a k (e + s * u))
      (i4OuterLogPolePolynomial a k e s) := by
  have hL := i4_outer_affine_log_endpoint k e hs
  by_cases h : a = k
  · rw [i4OuterLogPolePolynomial, ite_eq_left h]
    refine i4_outer_log_expansion_congr
      (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_pow hL 2) (1 / 2)) ?_
    exact Eventually.of_forall fun u => by simp [i4OuterLogPolePrim, h, div_eq_mul_inv, mul_comm]
  · rw [i4OuterLogPolePolynomial, ite_eq_right h]
    have hD := i4_outer_ratio_dilog_expansion (e := e) hs (a := -k) (b := 1)
      (c := a - k) (d := 0) (Or.inr one_ne_zero) (Or.inl (sub_ne_zero.mpr h))
      (Or.inr (by norm_num))
    refine i4_outer_log_expansion_congr
      (i4_outer_log_expansion_sub (i4_outer_log_expansion_mul_const hL _) hD) ?_
    exact Eventually.of_forall fun u => by simp [i4OuterLogPolePrim, h, i4OuterAffineRatio,
      neg_add_eq_sub]

/-- The sign of an affine logarithm's argument to one side of the endpoint. -/
noncomputable def i4OuterBoundarySign (a e s : ℝ) : ℝ :=
  if 0 < i4OuterAffineLead (-a) 1 e s then 1 else -1

private theorem i4_outer_boundary_sign (a e : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ),
      i4OuterSign a (e + s * u) = i4OuterBoundarySign a e s ∧
        0 < -i4OuterBoundarySign a e s * a + i4OuterBoundarySign a e s * (e + s * u) := by
  let L := i4OuterAffineLead (-a) 1 e s
  have hR := i4_outer_ratio_sign_same (e := e) hs (a := -a) (b := 1) (c := 1) (d := 0)
    (Or.inr one_ne_zero) (Or.inl one_ne_zero)
  have he : i4OuterAffineLead 1 0 e s = 1 := by simp [i4OuterAffineLead]
  filter_upwards [hR] with u hu
  simp only [i4OuterAffineRatio, i4OuterRatioLead, he, zero_mul, add_zero, div_one, one_mul,
    neg_add_eq_sub] at hu
  change 0 < (e + s * u - a) * L at hu
  by_cases hL : 0 < L
  · have ht := (mul_pos_iff_of_pos_right hL).mp hu
    change 0 < e + s * u - a at ht
    have hS : i4OuterBoundarySign a e s = 1 := ite_eq_left hL
    rw [hS, i4OuterSign, ite_eq_left (sub_pos.mp ht)]
    exact ⟨rfl, by linarith⟩
  · have ht := (mul_pos_iff.mp hu).resolve_left (fun h => hL h.2)
    have hne : ¬ a < e + s * u := (sub_neg.mp ht.1).le.not_gt
    have hS : i4OuterBoundarySign a e s = -1 := ite_eq_right hL
    rw [hS, i4OuterSign, ite_eq_right hne]
    exact ⟨rfl, by linarith [ht.1]⟩

/-- Endpoint polynomial of the product of two affine logarithms over a pole. -/
noncomputable def i4OuterLogProductPolePolynomial (a b k e s : ℝ) : Polynomial ℝ :=
  let A := i4OuterBoundarySign a e s
  let B := i4OuterBoundarySign b e s
  C (1 / 2) * (i4OuterLogSqRatioPolynomial (-A * a) A 1 0 k e s +
    i4OuterLogSqRatioPolynomial (-B * b) B 1 0 k e s -
    i4OuterLogSqRatioPolynomial (-A * a) A (-B * b) B k e s)

theorem i4_outer_log_product_endpoint (a b k e : ℝ) {s : ℝ} (hs : s ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => i4OuterLogProductPrim a b k (e + s * u))
      (i4OuterLogProductPolePolynomial a b k e s) := by
  let A := i4OuterBoundarySign a e s
  let B := i4OuterBoundarySign b e s
  have ha := i4_outer_boundary_sign a e hs
  have hb := i4_outer_boundary_sign b e hs
  have hA : ∀ᶠ u in 𝓝[>] 0, 0 < i4OuterAffineRatio (-A * a) A 1 0 (e + s * u) := by
    filter_upwards [ha] with u hu
    simpa only [i4OuterAffineRatio, zero_mul, add_zero, div_one] using hu.2
  have hB : ∀ᶠ u in 𝓝[>] 0, 0 < i4OuterAffineRatio (-B * b) B 1 0 (e + s * u) := by
    filter_upwards [hb] with u hu
    simpa only [i4OuterAffineRatio, zero_mul, add_zero, div_one] using hu.2
  have hAB : ∀ᶠ u in 𝓝[>] 0, 0 < i4OuterAffineRatio (-A * a) A (-B * b) B (e + s * u) := by
    filter_upwards [ha, hb] with u hua hub
    exact div_pos hua.2 hub.2
  refine i4_outer_log_expansion_congr (i4_outer_log_expansion_mul_const
    (i4_outer_log_expansion_sub
      (i4_outer_log_expansion_add (i4_outer_logsq_ratio_endpoint (k := k) hs hA)
        (i4_outer_logsq_ratio_endpoint (k := k) hs hB))
      (i4_outer_logsq_ratio_endpoint (k := k) hs hAB)) (1 / 2)) ?_
  filter_upwards [ha, hb] with u hua hub
  dsimp only [i4OuterLogProductPrim]
  rw [hua.1, hub.1]
  unfold i4LogProductPolePrim
  dsimp only [A, B]
  ring

end QED.ThreeLoopE

end
