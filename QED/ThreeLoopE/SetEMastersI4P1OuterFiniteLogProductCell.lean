/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterAtomFinite
import QED.ThreeLoopE.SetEMastersI4OuterRayFactor

/-!
# Set (e), master I₄: rational branch evaluation on the mapped ray

Affine orders and signs are evaluated in the unit coordinate, using
the four positive factors of its rational alphabet.
-/

@[expose] public section

open Set Real QED.Polylog

namespace QED.ThreeLoopE

theorem i4_p1_finite_log_product_left_one_right_prod {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4OuterLogProductPoleFinite ((x) / ((1 + x))) (1) ((1) / ((1 + x))) ((x) / ((1 + x) ^
      2)) (1) = (1 / 2) * (((0 + (2) * log x + (-2) * log (1 + x)) ^ 2 * (0 + (-1) * log (1
      - x) + (-1) * log (1 + x)) + 2 * ((0 + (2) * log x + (-2) * log (1 + x)) *
      (i4RealDilog (-((x ^ 2) / ((1 - x) * (1 + x)))))) - 2 * (i4Trilog (-((x ^ 2) / ((1 -
      x) * (1 + x)))))) + ((1 / 3) * (0 + (-2) * log (1 + x) + (1) * log (1 + x + x ^ 2)) ^
      3 + (0 + (-2) * log (1 + x) + (1) * log (1 + x + x ^ 2)) ^ 2 * (0 + (-1) * log (1 + x
      + x ^ 2)) - 2 * ((0 + (-2) * log (1 + x) + (1) * log (1 + x + x ^ 2)) * (i4RealDilog
      ((x * (1 + x)) / ((1 + x + x ^ 2))))) - 2 * (i4Trilog ((x * (1 + x)) / ((1 + x + x ^
      2))))) - (((0 + (2) * log x + (-1) * log (1 + x + x ^ 2)) ^ 2 * (0 + (-1) * log (1 -
      x) + (-1) * log (1 + x + x ^ 2)) + 2 * ((0 + (2) * log x + (-1) * log (1 + x + x ^ 2))
      * (i4RealDilog (-((x ^ 3) / ((1 - x) * (1 + x + x ^ 2)))))) - 2 * (i4Trilog (-((x ^ 3)
      / ((1 - x) * (1 + x + x ^ 2)))))) - ((0 + (2) * log x + (-1) * log (1 + x + x ^ 2)) ^
      2 * (0 + (1) * log (1 + x) + (-1) * log (1 + x + x ^ 2)) + 2 * ((0 + (2) * log x +
      (-1) * log (1 + x + x ^ 2)) * (i4RealDilog ((x ^ 2) / ((1 + x + x ^ 2))))) - 2 *
      (i4Trilog ((x ^ 2) / ((1 + x + x ^ 2))))))) := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hxN : 0 < 1 + x := add_pos zero_lt_one hx0
  have hxQ : 0 < 1 + x + x ^ 2 := by positivity
  have e0 := hx0.ne'
  have e1 := hx1.ne'
  have eN := hxN.ne'
  have eQ := hxQ.ne'
  have h1 : ((-((x) / ((1 + x)))) + (1) * ((x) / ((1 + x) ^ 2)) : ℝ) = -((x ^ 2) / ((1 + x)
      ^ 2)) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h2 : -((x ^ 2) / ((1 + x) ^ 2)) ≠ 0 := by
    exact neg_ne_zero.mpr (by positivity)
  have h3 : i4OuterAffineLead (-((x) / ((1 + x)))) (1) ((x) / ((1 + x) ^ 2)) (1) = -((x ^ 2)
      / ((1 + x) ^ 2)) := by
    rw [i4OuterAffineLead, h1]
    rw [ite_eq_right h2]
  have h5 : (-((x ^ 2) / ((1 + x) ^ 2))) < 0 := by
    exact neg_lt_zero.mpr (by positivity)
  have h6 : i4OuterBoundarySign ((x) / ((1 + x))) ((x) / ((1 + x) ^ 2)) (1) = -1 := by
    simp only [i4OuterBoundarySign, h3]
    all_goals rw [ite_eq_right h5.le.not_gt]
  have h7 : ((-1) + (1) * ((x) / ((1 + x) ^ 2)) : ℝ) = -(((1 + x + x ^ 2)) / ((1 + x) ^ 2))
      := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h8 : -(((1 + x + x ^ 2)) / ((1 + x) ^ 2)) ≠ 0 := by
    exact neg_ne_zero.mpr (by positivity)
  have h9 : i4OuterAffineLead (-1) (1) ((x) / ((1 + x) ^ 2)) (1) = -(((1 + x + x ^ 2)) / ((1
      + x) ^ 2)) := by
    rw [i4OuterAffineLead, h7]
    rw [ite_eq_right h8]
  have h11 : (-(((1 + x + x ^ 2)) / ((1 + x) ^ 2))) < 0 := by
    exact neg_lt_zero.mpr (by positivity)
  have h12 : i4OuterBoundarySign (1) ((x) / ((1 + x) ^ 2)) (1) = -1 := by
    simp only [i4OuterBoundarySign, h9]
    all_goals rw [ite_eq_right h11.le.not_gt]
  have h13 : (-(-1) * ((x) / ((1 + x))) : ℝ) = (x) / ((1 + x)) := by
    try field_simp [e0, e1, eN, eQ]
  have h14 : (-(-1) * (1) : ℝ) = 1 := by
    try field_simp [e0, e1, eN, eQ]
  have h15 : ((-1) * (1) - ((x) / ((1 + x))) * (0) : ℝ) = -1 := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h16 : ((((x) / ((1 + x))) + (-1) * ((1) / ((1 + x)))) / (1) : ℝ) = -(((1 - x)) / ((1
      + x))) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h17 : (((x) / ((1 + x))) + (-1) * ((x) / ((1 + x) ^ 2)) : ℝ) = (x ^ 2) / ((1 + x) ^
      2) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h18 : (x ^ 2) / ((1 + x) ^ 2) ≠ 0 := by
    positivity
  have h19 : i4OuterAffineLead ((x) / ((1 + x))) (-1) ((x) / ((1 + x) ^ 2)) (1) = (x ^ 2) /
      ((1 + x) ^ 2) := by
    rw [i4OuterAffineLead, h17]
    rw [ite_eq_right h18]
  have h20 : i4OuterAffineOrder ((x) / ((1 + x))) (-1) ((x) / ((1 + x) ^ 2)) = 0 := by
    rw [i4OuterAffineOrder, h17]
    rw [ite_eq_right (fun h => h18 h.2)]
  have h21 : ((1) + (0) * ((x) / ((1 + x) ^ 2)) : ℝ) = 1 := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h22 : i4OuterAffineLead (1) (0) ((x) / ((1 + x) ^ 2)) (1) = 1 := by
    rw [i4OuterAffineLead, h21]
    all_goals norm_num
  have h24 : i4OuterRatioLead ((x) / ((1 + x))) (-1) (1) (0) ((x) / ((1 + x) ^ 2)) (1) = (x
      ^ 2) / ((1 + x) ^ 2) := by
    simp only [i4OuterRatioLead, h19, h22]
    all_goals field_simp [e0, e1, eN, eQ]
  have h26 : log ((x ^ 2) / ((1 + x) ^ 2)) = 0 + (2) * log x + (-2) * log (1 + x) := by
    let m : I4RayMonomial := ⟨1, 2, 0, -2, 0⟩
    have hm : m.value x = (x ^ 2) / ((1 + x) ^ 2) := by
      norm_num [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, div_eq_mul_inv]
    conv_lhs => rw [← hm, i4_ray_monomial_log m (by norm_num [m]) hx]
    norm_num [m, log_neg_eq_log, log_one]
  have h27 : i4OuterRatioLogFinite ((x) / ((1 + x))) (-1) (1) (0) ((x) / ((1 + x) ^ 2)) (1)
      = 0 + (2) * log x + (-2) * log (1 + x) := by
    simp only [i4OuterRatioLogFinite, h24, h26]
  have h28 : -(((1 - x)) / ((1 + x))) ≠ 0 := by
    exact neg_ne_zero.mpr (by positivity)
  have h31 : ((-(((1 - x)) / ((1 + x)))) * (1) : ℝ) = -(((1 - x)) / ((1 + x))) := by
    try field_simp [e0, e1, eN, eQ]
  have h32 : ((-(((1 - x)) / ((1 + x)))) * (0) : ℝ) = 0 := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h33 : (-(((1 - x)) / ((1 + x)))) < 0 := by
    exact neg_lt_zero.mpr (by positivity)
  have h34 : (-(((1 - x)) / ((1 + x))) : ℝ) < 0 ∨ i4OuterRatioLead (((x) / ((1 + x))) -
      (-(((1 - x)) / ((1 + x)))) * (1)) ((-1) - (-(((1 - x)) / ((1 + x)))) * (0)) (1) (0)
      ((x) / ((1 + x) ^ 2)) (1) < 0 := by
    exact Or.inl h33
  have h35 : ((-(((1 - x)) / ((1 + x)))) * (1) - ((x) / ((1 + x))) : ℝ) = -((1) / ((1 + x)))
      := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h36 : ((-(((1 - x)) / ((1 + x)))) * (0) - (-1) : ℝ) = 1 := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h37 : ((-((1) / ((1 + x)))) + (1) * ((x) / ((1 + x) ^ 2)) : ℝ) = -((1) / ((1 + x) ^
      2)) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h38 : -((1) / ((1 + x) ^ 2)) ≠ 0 := by
    exact neg_ne_zero.mpr (by positivity)
  have h39 : i4OuterAffineLead (-((1) / ((1 + x)))) (1) ((x) / ((1 + x) ^ 2)) (1) = -((1) /
      ((1 + x) ^ 2)) := by
    rw [i4OuterAffineLead, h37]
    rw [ite_eq_right h38]
  have h41 : ((-(((1 - x)) / ((1 + x)))) + (0) * ((x) / ((1 + x) ^ 2)) : ℝ) = -(((1 - x)) /
      ((1 + x))) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h42 : i4OuterAffineLead (-(((1 - x)) / ((1 + x)))) (0) ((x) / ((1 + x) ^ 2)) (1) =
      -(((1 - x)) / ((1 + x))) := by
    rw [i4OuterAffineLead, h41]
    rw [ite_eq_right h28]
  have h43 : i4OuterAffineOrder (-(((1 - x)) / ((1 + x)))) (0) ((x) / ((1 + x) ^ 2)) = 0 :=
      by
    rw [i4OuterAffineOrder, h41]
    rw [ite_eq_right (fun h => h28 h.2)]
  have h44 : i4OuterRatioLead (-((1) / ((1 + x)))) (1) (-(((1 - x)) / ((1 + x)))) (0) ((x) /
      ((1 + x) ^ 2)) (1) = (1) / ((1 - x) * (1 + x)) := by
    simp only [i4OuterRatioLead, h39, h42]
    all_goals field_simp [e0, e1, eN, eQ]
  have h46 : log ((1) / ((1 - x) * (1 + x))) = 0 + (-1) * log (1 - x) + (-1) * log (1 + x)
      := by
    let m : I4RayMonomial := ⟨1, 0, -1, -1, 0⟩
    have hm : m.value x = (1) / ((1 - x) * (1 + x)) := by
      norm_num [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, div_eq_mul_inv]
      all_goals try field_simp [e0, e1, eN, eQ]
    conv_lhs => rw [← hm, i4_ray_monomial_log m (by norm_num [m]) hx]
    norm_num [m, log_neg_eq_log, log_one]
  have h47 : i4OuterRatioLogFinite (-((1) / ((1 + x)))) (1) (-(((1 - x)) / ((1 + x)))) (0)
      ((x) / ((1 + x) ^ 2)) (1) = 0 + (-1) * log (1 - x) + (-1) * log (1 + x) := by
    simp only [i4OuterRatioLogFinite, h44, h46]
  have h48 : i4OuterRatioLead ((x) / ((1 + x))) (-1) (-(((1 - x)) / ((1 + x)))) (0) ((x) /
      ((1 + x) ^ 2)) (1) = -((x ^ 2) / ((1 - x) * (1 + x))) := by
    simp only [i4OuterRatioLead, h19, h42]
    all_goals field_simp [e0, e1, eN, eQ]
  have h49 : i4OuterRatioOrder ((x) / ((1 + x))) (-1) (-(((1 - x)) / ((1 + x)))) (0) ((x) /
      ((1 + x) ^ 2)) = 0 := by
    simp only [i4OuterRatioOrder, h20, h43]
    all_goals norm_num
  have h50 : i4OuterRatioDilogFinite ((x) / ((1 + x))) (-1) (-(((1 - x)) / ((1 + x)))) (0)
      ((x) / ((1 + x) ^ 2)) (1) = i4RealDilog (-((x ^ 2) / ((1 - x) * (1 + x)))) := by
    simp only [i4OuterRatioDilogFinite, h48, h49]
    rw [ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
    rw [zpow_zero, one_mul]
  have h51 : ((-((x ^ 2) / ((1 - x) * (1 + x)))) - 1 : ℝ) = -((1) / ((1 - x) * (1 + x))) :=
      by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h52 : -((1) / ((1 - x) * (1 + x))) ≠ 0 := by
    exact neg_ne_zero.mpr (by positivity)
  have h53 : (-((x ^ 2) / ((1 - x) * (1 + x)))) ≠ 1 := by
    apply sub_ne_zero.mp
    rw [h51]
    exact h52
  have h54 : i4OuterRatioTrilogFinite ((x) / ((1 + x))) (-1) (-(((1 - x)) / ((1 + x)))) (0)
      ((x) / ((1 + x) ^ 2)) (1) = i4Trilog (-((x ^ 2) / ((1 - x) * (1 + x)))) := by
    simp only [i4OuterRatioTrilogFinite, h48, h49]
    rw [ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
    rw [zpow_zero, one_mul, ite_eq_right h53]
  have h55 : i4OuterLogSqFinite ((x) / ((1 + x))) (-1) (1) (0) (-(((1 - x)) / ((1 + x))))
      ((x) / ((1 + x) ^ 2)) (1) = (0 + (2) * log x + (-2) * log (1 + x)) ^ 2 * (0 + (-1) *
      log (1 - x) + (-1) * log (1 + x)) + 2 * ((0 + (2) * log x + (-2) * log (1 + x)) *
      (i4RealDilog (-((x ^ 2) / ((1 - x) * (1 + x)))))) - 2 * (i4Trilog (-((x ^ 2) / ((1 -
      x) * (1 + x))))) := by
    simp only [i4OuterLogSqFinite, ite_eq_right h28, ite_eq_left h34]
    all_goals try rw [h35]
    all_goals try rw [h36]
    all_goals try rw [h31]
    all_goals try rw [h32]
    all_goals simp only [h27, h47, h50, h54]
  have h56 : i4OuterLogSqRatioFinite ((x) / ((1 + x))) (-1) (1) (0) ((1) / ((1 + x))) ((x) /
      ((1 + x) ^ 2)) (1) = (0 + (2) * log x + (-2) * log (1 + x)) ^ 2 * (0 + (-1) * log (1 -
      x) + (-1) * log (1 + x)) + 2 * ((0 + (2) * log x + (-2) * log (1 + x)) * (i4RealDilog
      (-((x ^ 2) / ((1 - x) * (1 + x)))))) - 2 * (i4Trilog (-((x ^ 2) / ((1 - x) * (1 +
      x))))) := by
    rw [i4OuterLogSqRatioFinite, h15]
    rw [ite_eq_right (by norm_num : (-1 : ℝ) ≠ 0)]
    rw [ite_eq_left (by norm_num : (0 : ℝ) = 0)]
    all_goals rw [h16]
    all_goals rw [h55]
  have h57 : ((-1) * (1) - (1) * (0) : ℝ) = -1 := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h58 : (((1) + (-1) * ((1) / ((1 + x)))) / (1) : ℝ) = (x) / ((1 + x)) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h59 : ((1) + (-1) * ((x) / ((1 + x) ^ 2)) : ℝ) = ((1 + x + x ^ 2)) / ((1 + x) ^ 2) :=
      by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h60 : ((1 + x + x ^ 2)) / ((1 + x) ^ 2) ≠ 0 := by
    positivity
  have h61 : i4OuterAffineLead (1) (-1) ((x) / ((1 + x) ^ 2)) (1) = ((1 + x + x ^ 2)) / ((1
      + x) ^ 2) := by
    rw [i4OuterAffineLead, h59]
    rw [ite_eq_right h60]
  have h62 : i4OuterAffineOrder (1) (-1) ((x) / ((1 + x) ^ 2)) = 0 := by
    rw [i4OuterAffineOrder, h59]
    rw [ite_eq_right (fun h => h60 h.2)]
  have h63 : i4OuterRatioLead (1) (-1) (1) (0) ((x) / ((1 + x) ^ 2)) (1) = ((1 + x + x ^ 2))
      / ((1 + x) ^ 2) := by
    simp only [i4OuterRatioLead, h61, h22]
    all_goals field_simp [e0, e1, eN, eQ]
  have h65 : log (((1 + x + x ^ 2)) / ((1 + x) ^ 2)) = 0 + (-2) * log (1 + x) + (1) * log (1
      + x + x ^ 2) := by
    let m : I4RayMonomial := ⟨1, 0, 0, -2, 1⟩
    have hm : m.value x = ((1 + x + x ^ 2)) / ((1 + x) ^ 2) := by
      norm_num [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, div_eq_mul_inv]
      all_goals try field_simp [e0, e1, eN, eQ]
    conv_lhs => rw [← hm, i4_ray_monomial_log m (by norm_num [m]) hx]
    norm_num [m, log_neg_eq_log, log_one]
  have h66 : i4OuterRatioLogFinite (1) (-1) (1) (0) ((x) / ((1 + x) ^ 2)) (1) = 0 + (-2) *
      log (1 + x) + (1) * log (1 + x + x ^ 2) := by
    simp only [i4OuterRatioLogFinite, h63, h65]
  have h67 : (x) / ((1 + x)) ≠ 0 := by
    positivity
  have h68 : ((1) - ((x) / ((1 + x))) * (1) : ℝ) = (1) / ((1 + x)) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h69 : ((-1) - ((x) / ((1 + x))) * (0) : ℝ) = -1 := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h70 : (((x) / ((1 + x))) * (1) : ℝ) = (x) / ((1 + x)) := by
    try field_simp [e0, e1, eN, eQ]
  have h71 : (((x) / ((1 + x))) * (0) : ℝ) = 0 := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h72 : (((1) / ((1 + x))) + (-1) * ((x) / ((1 + x) ^ 2)) : ℝ) = (1) / ((1 + x) ^ 2) :=
      by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h73 : (1) / ((1 + x) ^ 2) ≠ 0 := by
    positivity
  have h74 : i4OuterAffineLead ((1) / ((1 + x))) (-1) ((x) / ((1 + x) ^ 2)) (1) = (1) / ((1
      + x) ^ 2) := by
    rw [i4OuterAffineLead, h72]
    rw [ite_eq_right h73]
  have h76 : i4OuterRatioLead ((1) / ((1 + x))) (-1) (1) (0) ((x) / ((1 + x) ^ 2)) (1) = (1)
      / ((1 + x) ^ 2) := by
    simp only [i4OuterRatioLead, h74, h22]
    all_goals field_simp [e0, e1, eN, eQ]
  have h78 : i4OuterRatioLead ((1) - ((x) / ((1 + x))) * (1)) ((-1) - ((x) / ((1 + x))) *
      (0)) (1) (0) ((x) / ((1 + x) ^ 2)) (1) = (1) / ((1 + x) ^ 2) := by
    simp only [h68, h69, h76]
  have h79 : 0 < ((1) / ((1 + x) ^ 2)) := by
    positivity
  have h80 : 0 < ((x) / ((1 + x))) := by
    positivity
  have h81 : ¬(((x) / ((1 + x)) : ℝ) < 0 ∨ i4OuterRatioLead ((1) - ((x) / ((1 + x))) * (1))
      ((-1) - ((x) / ((1 + x))) * (0)) (1) (0) ((x) / ((1 + x) ^ 2)) (1) < 0) := by
    rw [h78]
    exact not_or.mpr ⟨h80.le.not_gt, h79.le.not_gt⟩
  have h82 : i4OuterRatioLead ((1) / ((1 + x))) (-1) (1) (-1) ((x) / ((1 + x) ^ 2)) (1) =
      (1) / ((1 + x + x ^ 2)) := by
    simp only [i4OuterRatioLead, h74, h61]
    all_goals field_simp [e0, e1, eN, eQ]
  have h84 : log ((1) / ((1 + x + x ^ 2))) = 0 + (-1) * log (1 + x + x ^ 2) := by
    let m : I4RayMonomial := ⟨1, 0, 0, 0, -1⟩
    have hm : m.value x = (1) / ((1 + x + x ^ 2)) := by
      norm_num [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, div_eq_mul_inv]
    conv_lhs => rw [← hm, i4_ray_monomial_log m (by norm_num [m]) hx]
    norm_num [m, log_neg_eq_log, log_one]
  have h85 : i4OuterRatioLogFinite ((1) / ((1 + x))) (-1) (1) (-1) ((x) / ((1 + x) ^ 2)) (1)
      = 0 + (-1) * log (1 + x + x ^ 2) := by
    simp only [i4OuterRatioLogFinite, h82, h84]
  have h86 : (((x) / ((1 + x))) + (0) * ((x) / ((1 + x) ^ 2)) : ℝ) = (x) / ((1 + x)) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h87 : i4OuterAffineLead ((x) / ((1 + x))) (0) ((x) / ((1 + x) ^ 2)) (1) = (x) / ((1 +
      x)) := by
    rw [i4OuterAffineLead, h86]
    rw [ite_eq_right h67]
  have h88 : i4OuterAffineOrder ((x) / ((1 + x))) (0) ((x) / ((1 + x) ^ 2)) = 0 := by
    rw [i4OuterAffineOrder, h86]
    rw [ite_eq_right (fun h => h67 h.2)]
  have h89 : i4OuterRatioLead ((x) / ((1 + x))) (0) (1) (-1) ((x) / ((1 + x) ^ 2)) (1) = (x
      * (1 + x)) / ((1 + x + x ^ 2)) := by
    simp only [i4OuterRatioLead, h87, h61]
    all_goals field_simp [e0, e1, eN, eQ]
  have h90 : i4OuterRatioOrder ((x) / ((1 + x))) (0) (1) (-1) ((x) / ((1 + x) ^ 2)) = 0 :=
      by
    simp only [i4OuterRatioOrder, h88, h62]
    all_goals norm_num
  have h91 : i4OuterRatioDilogFinite ((x) / ((1 + x))) (0) (1) (-1) ((x) / ((1 + x) ^ 2))
      (1) = i4RealDilog ((x * (1 + x)) / ((1 + x + x ^ 2))) := by
    simp only [i4OuterRatioDilogFinite, h89, h90]
    rw [ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
    rw [zpow_zero, one_mul]
  have h92 : (((x * (1 + x)) / ((1 + x + x ^ 2))) - 1 : ℝ) = -((1) / ((1 + x + x ^ 2))) :=
      by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h93 : -((1) / ((1 + x + x ^ 2))) ≠ 0 := by
    exact neg_ne_zero.mpr (by positivity)
  have h94 : ((x * (1 + x)) / ((1 + x + x ^ 2))) ≠ 1 := by
    apply sub_ne_zero.mp
    rw [h92]
    exact h93
  have h95 : i4OuterRatioTrilogFinite ((x) / ((1 + x))) (0) (1) (-1) ((x) / ((1 + x) ^ 2))
      (1) = i4Trilog ((x * (1 + x)) / ((1 + x + x ^ 2))) := by
    simp only [i4OuterRatioTrilogFinite, h89, h90]
    rw [ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
    rw [zpow_zero, one_mul, ite_eq_right h94]
  have h96 : i4OuterLogSqFinite (1) (-1) (1) (0) ((x) / ((1 + x))) ((x) / ((1 + x) ^ 2)) (1)
      = (1 / 3) * (0 + (-2) * log (1 + x) + (1) * log (1 + x + x ^ 2)) ^ 3 + (0 + (-2) * log
      (1 + x) + (1) * log (1 + x + x ^ 2)) ^ 2 * (0 + (-1) * log (1 + x + x ^ 2)) - 2 * ((0
      + (-2) * log (1 + x) + (1) * log (1 + x + x ^ 2)) * (i4RealDilog ((x * (1 + x)) / ((1
      + x + x ^ 2))))) - 2 * (i4Trilog ((x * (1 + x)) / ((1 + x + x ^ 2)))) := by
    simp only [i4OuterLogSqFinite, ite_eq_right h67, ite_eq_right h81]
    all_goals try rw [h68]
    all_goals try rw [h69]
    all_goals try rw [h70]
    all_goals try rw [h71]
    all_goals simp only [h66, h85, h91, h95]
  have h97 : i4OuterLogSqRatioFinite (1) (-1) (1) (0) ((1) / ((1 + x))) ((x) / ((1 + x) ^
      2)) (1) = (1 / 3) * (0 + (-2) * log (1 + x) + (1) * log (1 + x + x ^ 2)) ^ 3 + (0 +
      (-2) * log (1 + x) + (1) * log (1 + x + x ^ 2)) ^ 2 * (0 + (-1) * log (1 + x + x ^ 2))
      - 2 * ((0 + (-2) * log (1 + x) + (1) * log (1 + x + x ^ 2)) * (i4RealDilog ((x * (1 +
      x)) / ((1 + x + x ^ 2))))) - 2 * (i4Trilog ((x * (1 + x)) / ((1 + x + x ^ 2)))) := by
    rw [i4OuterLogSqRatioFinite, h57]
    rw [ite_eq_right (by norm_num : (-1 : ℝ) ≠ 0)]
    rw [ite_eq_left (by norm_num : (0 : ℝ) = 0)]
    all_goals rw [h58]
    all_goals rw [h96]
  have h98 : ((-1) * (1) - ((x) / ((1 + x))) * (-1) : ℝ) = -((1) / ((1 + x))) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h99 : -((1) / ((1 + x))) ≠ 0 := by
    exact neg_ne_zero.mpr (by positivity)
  have h100 : ((-1) / (-1) : ℝ) = 1 := by
    try field_simp [e0, e1, eN, eQ]
  have h101 : i4OuterRatioLead ((x) / ((1 + x))) (-1) (1) (-1) ((x) / ((1 + x) ^ 2)) (1) =
      (x ^ 2) / ((1 + x + x ^ 2)) := by
    simp only [i4OuterRatioLead, h19, h61]
    all_goals field_simp [e0, e1, eN, eQ]
  have h102 : i4OuterRatioOrder ((x) / ((1 + x))) (-1) (1) (-1) ((x) / ((1 + x) ^ 2)) = 0 :=
      by
    simp only [i4OuterRatioOrder, h20, h62]
    all_goals norm_num
  have h103 : log ((x ^ 2) / ((1 + x + x ^ 2))) = 0 + (2) * log x + (-1) * log (1 + x + x ^
      2) := by
    let m : I4RayMonomial := ⟨1, 2, 0, 0, -1⟩
    have hm : m.value x = (x ^ 2) / ((1 + x + x ^ 2)) := by
      norm_num [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, div_eq_mul_inv]
    conv_lhs => rw [← hm, i4_ray_monomial_log m (by norm_num [m]) hx]
    norm_num [m, log_neg_eq_log, log_one]
  have h104 : i4OuterRatioLogFinite ((x) / ((1 + x))) (-1) (1) (-1) ((x) / ((1 + x) ^ 2))
      (1) = 0 + (2) * log x + (-1) * log (1 + x + x ^ 2) := by
    simp only [i4OuterRatioLogFinite, h101, h103]
  have h105 : (1 : ℝ) ≠ 0 := by
    norm_num
  have h106 : (((x) / ((1 + x))) - (1) * (1) : ℝ) = -((1) / ((1 + x))) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h107 : ((-1) - (1) * (-1) : ℝ) = 0 := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h108 : ((1) * (1) : ℝ) = 1 := by
    try field_simp [e0, e1, eN, eQ]
  have h109 : ((1) * (-1) : ℝ) = -1 := by
    try field_simp [e0, e1, eN, eQ]
  have h110 : ((-((1) / ((1 + x)))) + (0) * ((x) / ((1 + x) ^ 2)) : ℝ) = -((1) / ((1 + x)))
      := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h111 : i4OuterAffineLead (-((1) / ((1 + x)))) (0) ((x) / ((1 + x) ^ 2)) (1) = -((1) /
      ((1 + x))) := by
    rw [i4OuterAffineLead, h110]
    rw [ite_eq_right h99]
  have h113 : i4OuterRatioLead (-((1) / ((1 + x)))) (0) (1) (-1) ((x) / ((1 + x) ^ 2)) (1) =
      -(((1 + x)) / ((1 + x + x ^ 2))) := by
    simp only [i4OuterRatioLead, h111, h61]
    all_goals field_simp [e0, e1, eN, eQ]
  have h115 : i4OuterRatioLead (((x) / ((1 + x))) - (1) * (1)) ((-1) - (1) * (-1)) (1) (-1)
      ((x) / ((1 + x) ^ 2)) (1) = -(((1 + x)) / ((1 + x + x ^ 2))) := by
    simp only [h106, h107, h113]
  have h116 : (-(((1 + x)) / ((1 + x + x ^ 2)))) < 0 := by
    exact neg_lt_zero.mpr (by positivity)
  have h117 : (1 : ℝ) < 0 ∨ i4OuterRatioLead (((x) / ((1 + x))) - (1) * (1)) ((-1) - (1) *
      (-1)) (1) (-1) ((x) / ((1 + x) ^ 2)) (1) < 0 := by
    apply Or.inr
    rw [h115]
    exact h116
  have h118 : ((1) * (1) - ((x) / ((1 + x))) : ℝ) = (1) / ((1 + x)) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h119 : ((1) * (-1) - (-1) : ℝ) = 0 := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h120 : (((1) / ((1 + x))) + (0) * ((x) / ((1 + x) ^ 2)) : ℝ) = (1) / ((1 + x)) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h121 : (1) / ((1 + x)) ≠ 0 := by
    positivity
  have h122 : i4OuterAffineLead ((1) / ((1 + x))) (0) ((x) / ((1 + x) ^ 2)) (1) = (1) / ((1
      + x)) := by
    rw [i4OuterAffineLead, h120]
    rw [ite_eq_right h121]
  have h124 : i4OuterRatioLead ((1) / ((1 + x))) (0) (1) (-1) ((x) / ((1 + x) ^ 2)) (1) =
      ((1 + x)) / ((1 + x + x ^ 2)) := by
    simp only [i4OuterRatioLead, h122, h61]
    all_goals field_simp [e0, e1, eN, eQ]
  have h126 : log (((1 + x)) / ((1 + x + x ^ 2))) = 0 + (1) * log (1 + x) + (-1) * log (1 +
      x + x ^ 2) := by
    let m : I4RayMonomial := ⟨1, 0, 0, 1, -1⟩
    have hm : m.value x = ((1 + x)) / ((1 + x + x ^ 2)) := by
      norm_num [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, div_eq_mul_inv]
    conv_lhs => rw [← hm, i4_ray_monomial_log m (by norm_num [m]) hx]
    norm_num [m, log_neg_eq_log, log_one]
  have h127 : i4OuterRatioLogFinite ((1) / ((1 + x))) (0) (1) (-1) ((x) / ((1 + x) ^ 2)) (1)
      = 0 + (1) * log (1 + x) + (-1) * log (1 + x + x ^ 2) := by
    simp only [i4OuterRatioLogFinite, h124, h126]
  have h128 : i4OuterRatioDilogFinite ((x) / ((1 + x))) (-1) (1) (-1) ((x) / ((1 + x) ^ 2))
      (1) = i4RealDilog ((x ^ 2) / ((1 + x + x ^ 2))) := by
    simp only [i4OuterRatioDilogFinite, h101, h102]
    rw [ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
    rw [zpow_zero, one_mul]
  have h129 : (((x ^ 2) / ((1 + x + x ^ 2))) - 1 : ℝ) = -(((1 + x)) / ((1 + x + x ^ 2))) :=
      by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h130 : -(((1 + x)) / ((1 + x + x ^ 2))) ≠ 0 := by
    exact neg_ne_zero.mpr (by positivity)
  have h131 : ((x ^ 2) / ((1 + x + x ^ 2))) ≠ 1 := by
    apply sub_ne_zero.mp
    rw [h129]
    exact h130
  have h132 : i4OuterRatioTrilogFinite ((x) / ((1 + x))) (-1) (1) (-1) ((x) / ((1 + x) ^ 2))
      (1) = i4Trilog ((x ^ 2) / ((1 + x + x ^ 2))) := by
    simp only [i4OuterRatioTrilogFinite, h101, h102]
    rw [ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
    rw [zpow_zero, one_mul, ite_eq_right h131]
  have h133 : i4OuterLogSqFinite ((x) / ((1 + x))) (-1) (1) (-1) (1) ((x) / ((1 + x) ^ 2))
      (1) = (0 + (2) * log x + (-1) * log (1 + x + x ^ 2)) ^ 2 * (0 + (1) * log (1 + x) +
      (-1) * log (1 + x + x ^ 2)) + 2 * ((0 + (2) * log x + (-1) * log (1 + x + x ^ 2)) *
      (i4RealDilog ((x ^ 2) / ((1 + x + x ^ 2))))) - 2 * (i4Trilog ((x ^ 2) / ((1 + x + x ^
      2)))) := by
    simp only [i4OuterLogSqFinite, ite_eq_right h105, ite_eq_left h117]
    all_goals try rw [h118]
    all_goals try rw [h119]
    all_goals try rw [h108]
    all_goals try rw [h109]
    all_goals simp only [h104, h127, h128, h132]
  have h134 : ((1) + (-1) * ((1) / ((1 + x))) : ℝ) = (x) / ((1 + x)) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h135 : ((((x) / ((1 + x))) + (-1) * ((1) / ((1 + x)))) / ((x) / ((1 + x))) : ℝ) =
      -(((1 - x)) / (x)) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h136 : -(((1 - x)) / (x)) ≠ 0 := by
    exact neg_ne_zero.mpr (by positivity)
  have h139 : ((-(((1 - x)) / (x))) * (1) : ℝ) = -(((1 - x)) / (x)) := by
    try field_simp [e0, e1, eN, eQ]
  have h140 : ((-(((1 - x)) / (x))) * (-1) : ℝ) = ((1 - x)) / (x) := by
    try field_simp [e0, e1, eN, eQ]
  have h141 : (-(((1 - x)) / (x))) < 0 := by
    exact neg_lt_zero.mpr (by positivity)
  have h142 : (-(((1 - x)) / (x)) : ℝ) < 0 ∨ i4OuterRatioLead (((x) / ((1 + x))) - (-(((1 -
      x)) / (x))) * (1)) ((-1) - (-(((1 - x)) / (x))) * (-1)) (1) (-1) ((x) / ((1 + x) ^ 2))
      (1) < 0 := by
    exact Or.inl h141
  have h143 : ((-(((1 - x)) / (x))) * (1) - ((x) / ((1 + x))) : ℝ) = -((1) / (x * (1 + x)))
      := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h144 : ((-(((1 - x)) / (x))) * (-1) - (-1) : ℝ) = (1) / (x) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h145 : ((-((1) / (x * (1 + x)))) + ((1) / (x)) * ((x) / ((1 + x) ^ 2)) : ℝ) = -((1) /
      (x * (1 + x) ^ 2)) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h146 : -((1) / (x * (1 + x) ^ 2)) ≠ 0 := by
    exact neg_ne_zero.mpr (by positivity)
  have h147 : i4OuterAffineLead (-((1) / (x * (1 + x)))) ((1) / (x)) ((x) / ((1 + x) ^ 2))
      (1) = -((1) / (x * (1 + x) ^ 2)) := by
    rw [i4OuterAffineLead, h145]
    rw [ite_eq_right h146]
  have h150 : ((-(((1 - x)) / (x))) + (((1 - x)) / (x)) * ((x) / ((1 + x) ^ 2)) : ℝ) = -(((1
      - x) * (1 + x + x ^ 2)) / (x * (1 + x) ^ 2)) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h151 : -(((1 - x) * (1 + x + x ^ 2)) / (x * (1 + x) ^ 2)) ≠ 0 := by
    exact neg_ne_zero.mpr (by positivity)
  have h152 : i4OuterAffineLead (-(((1 - x)) / (x))) (((1 - x)) / (x)) ((x) / ((1 + x) ^ 2))
      (1) = -(((1 - x) * (1 + x + x ^ 2)) / (x * (1 + x) ^ 2)) := by
    rw [i4OuterAffineLead, h150]
    rw [ite_eq_right h151]
  have h154 : i4OuterAffineOrder (-(((1 - x)) / (x))) (((1 - x)) / (x)) ((x) / ((1 + x) ^
      2)) = 0 := by
    rw [i4OuterAffineOrder, h150]
    rw [ite_eq_right (fun h => h151 h.2)]
  have h155 : i4OuterRatioLead (-((1) / (x * (1 + x)))) ((1) / (x)) (-(((1 - x)) / (x)))
      (((1 - x)) / (x)) ((x) / ((1 + x) ^ 2)) (1) = (1) / ((1 - x) * (1 + x + x ^ 2)) := by
    simp only [i4OuterRatioLead, h147, h152]
    all_goals field_simp [e0, e1, eN, eQ]
  have h157 : log ((1) / ((1 - x) * (1 + x + x ^ 2))) = 0 + (-1) * log (1 - x) + (-1) * log
      (1 + x + x ^ 2) := by
    let m : I4RayMonomial := ⟨1, 0, -1, 0, -1⟩
    have hm : m.value x = (1) / ((1 - x) * (1 + x + x ^ 2)) := by
      norm_num [m, I4RayMonomial.value, I4RayMonomial.unit, zpow_neg, div_eq_mul_inv]
      all_goals try field_simp [e0, e1, eN, eQ]
    conv_lhs => rw [← hm, i4_ray_monomial_log m (by norm_num [m]) hx]
    norm_num [m, log_neg_eq_log, log_one]
  have h158 : i4OuterRatioLogFinite (-((1) / (x * (1 + x)))) ((1) / (x)) (-(((1 - x)) /
      (x))) (((1 - x)) / (x)) ((x) / ((1 + x) ^ 2)) (1) = 0 + (-1) * log (1 - x) + (-1) *
      log (1 + x + x ^ 2) := by
    simp only [i4OuterRatioLogFinite, h155, h157]
  have h159 : i4OuterRatioLead ((x) / ((1 + x))) (-1) (-(((1 - x)) / (x))) (((1 - x)) / (x))
      ((x) / ((1 + x) ^ 2)) (1) = -((x ^ 3) / ((1 - x) * (1 + x + x ^ 2))) := by
    simp only [i4OuterRatioLead, h19, h152]
    all_goals field_simp [e0, e1, eN, eQ]
  have h160 : i4OuterRatioOrder ((x) / ((1 + x))) (-1) (-(((1 - x)) / (x))) (((1 - x)) /
      (x)) ((x) / ((1 + x) ^ 2)) = 0 := by
    simp only [i4OuterRatioOrder, h20, h154]
    all_goals norm_num
  have h161 : i4OuterRatioDilogFinite ((x) / ((1 + x))) (-1) (-(((1 - x)) / (x))) (((1 - x))
      / (x)) ((x) / ((1 + x) ^ 2)) (1) = i4RealDilog (-((x ^ 3) / ((1 - x) * (1 + x + x ^
      2)))) := by
    simp only [i4OuterRatioDilogFinite, h159, h160]
    rw [ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
    rw [zpow_zero, one_mul]
  have h162 : ((-((x ^ 3) / ((1 - x) * (1 + x + x ^ 2)))) - 1 : ℝ) = -((1) / ((1 - x) * (1 +
      x + x ^ 2))) := by
    try field_simp [e0, e1, eN, eQ]
    all_goals ring
  have h163 : -((1) / ((1 - x) * (1 + x + x ^ 2))) ≠ 0 := by
    exact neg_ne_zero.mpr (by positivity)
  have h164 : (-((x ^ 3) / ((1 - x) * (1 + x + x ^ 2)))) ≠ 1 := by
    apply sub_ne_zero.mp
    rw [h162]
    exact h163
  have h165 : i4OuterRatioTrilogFinite ((x) / ((1 + x))) (-1) (-(((1 - x)) / (x))) (((1 -
      x)) / (x)) ((x) / ((1 + x) ^ 2)) (1) = i4Trilog (-((x ^ 3) / ((1 - x) * (1 + x + x ^
      2)))) := by
    simp only [i4OuterRatioTrilogFinite, h159, h160]
    rw [ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
    rw [zpow_zero, one_mul, ite_eq_right h164]
  have h166 : i4OuterLogSqFinite ((x) / ((1 + x))) (-1) (1) (-1) (-(((1 - x)) / (x))) ((x) /
      ((1 + x) ^ 2)) (1) = (0 + (2) * log x + (-1) * log (1 + x + x ^ 2)) ^ 2 * (0 + (-1) *
      log (1 - x) + (-1) * log (1 + x + x ^ 2)) + 2 * ((0 + (2) * log x + (-1) * log (1 + x
      + x ^ 2)) * (i4RealDilog (-((x ^ 3) / ((1 - x) * (1 + x + x ^ 2)))))) - 2 * (i4Trilog
      (-((x ^ 3) / ((1 - x) * (1 + x + x ^ 2))))) := by
    simp only [i4OuterLogSqFinite, ite_eq_right h136, ite_eq_left h142]
    all_goals try rw [h143]
    all_goals try rw [h144]
    all_goals try rw [h139]
    all_goals try rw [h140]
    all_goals simp only [h104, h158, h161, h165]
  have h167 : i4OuterLogSqRatioFinite ((x) / ((1 + x))) (-1) (1) (-1) ((1) / ((1 + x))) ((x)
      / ((1 + x) ^ 2)) (1) = ((0 + (2) * log x + (-1) * log (1 + x + x ^ 2)) ^ 2 * (0 + (-1)
      * log (1 - x) + (-1) * log (1 + x + x ^ 2)) + 2 * ((0 + (2) * log x + (-1) * log (1 +
      x + x ^ 2)) * (i4RealDilog (-((x ^ 3) / ((1 - x) * (1 + x + x ^ 2)))))) - 2 *
      (i4Trilog (-((x ^ 3) / ((1 - x) * (1 + x + x ^ 2)))))) - ((0 + (2) * log x + (-1) *
      log (1 + x + x ^ 2)) ^ 2 * (0 + (1) * log (1 + x) + (-1) * log (1 + x + x ^ 2)) + 2 *
      ((0 + (2) * log x + (-1) * log (1 + x + x ^ 2)) * (i4RealDilog ((x ^ 2) / ((1 + x + x
      ^ 2))))) - 2 * (i4Trilog ((x ^ 2) / ((1 + x + x ^ 2))))) := by
    rw [i4OuterLogSqRatioFinite, h98]
    rw [ite_eq_right h99]
    rw [ite_eq_right (by norm_num : ¬(-1 : ℝ) = 0)]
    all_goals rw [h134]
    rw [ite_eq_right h67]
    all_goals try rw [h135]
    all_goals try rw [h100]
    all_goals try rw [h133]
    all_goals try rw [h166]
  have h168 : i4OuterLogProductPoleFinite ((x) / ((1 + x))) (1) ((1) / ((1 + x))) ((x) / ((1
      + x) ^ 2)) (1) = (1 / 2) * (((0 + (2) * log x + (-2) * log (1 + x)) ^ 2 * (0 + (-1) *
      log (1 - x) + (-1) * log (1 + x)) + 2 * ((0 + (2) * log x + (-2) * log (1 + x)) *
      (i4RealDilog (-((x ^ 2) / ((1 - x) * (1 + x)))))) - 2 * (i4Trilog (-((x ^ 2) / ((1 -
      x) * (1 + x)))))) + ((1 / 3) * (0 + (-2) * log (1 + x) + (1) * log (1 + x + x ^ 2)) ^
      3 + (0 + (-2) * log (1 + x) + (1) * log (1 + x + x ^ 2)) ^ 2 * (0 + (-1) * log (1 + x
      + x ^ 2)) - 2 * ((0 + (-2) * log (1 + x) + (1) * log (1 + x + x ^ 2)) * (i4RealDilog
      ((x * (1 + x)) / ((1 + x + x ^ 2))))) - 2 * (i4Trilog ((x * (1 + x)) / ((1 + x + x ^
      2))))) - (((0 + (2) * log x + (-1) * log (1 + x + x ^ 2)) ^ 2 * (0 + (-1) * log (1 -
      x) + (-1) * log (1 + x + x ^ 2)) + 2 * ((0 + (2) * log x + (-1) * log (1 + x + x ^ 2))
      * (i4RealDilog (-((x ^ 3) / ((1 - x) * (1 + x + x ^ 2)))))) - 2 * (i4Trilog (-((x ^ 3)
      / ((1 - x) * (1 + x + x ^ 2)))))) - ((0 + (2) * log x + (-1) * log (1 + x + x ^ 2)) ^
      2 * (0 + (1) * log (1 + x) + (-1) * log (1 + x + x ^ 2)) + 2 * ((0 + (2) * log x +
      (-1) * log (1 + x + x ^ 2)) * (i4RealDilog ((x ^ 2) / ((1 + x + x ^ 2))))) - 2 *
      (i4Trilog ((x ^ 2) / ((1 + x + x ^ 2))))))) := by
    simp only [i4OuterLogProductPoleFinite, h6, h12, h13, h14, h56, h97, h167]
  exact h168

end QED.ThreeLoopE

end
