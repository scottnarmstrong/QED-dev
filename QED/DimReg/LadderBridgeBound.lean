/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeRadialGate
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A separated bound for the subtracted radial ladder

After the change to `u = bx/Y²` of
`QED/DimReg/LadderBridgeSubtractions.lean`, the four terms of the
difference have separate power bounds. For the first term the
radial gate gives `1 ≤ (u/r)^(1/2)` on its support. The second and
third terms use the (1/4)-power gain of
`QED/DimReg/LadderBridgeRadialGate.lean`. The last term uses the
same (1/4)-power with the lower radial cutoff.
-/

public section

namespace QED.DimReg.LadderBridge

open Complex Set

/-- A product of endpoint powers for the two bounded coordinates. -/
@[expose] noncomputable def ladderEdgeDom (Y x : ℝ) : ℝ :=
  (x ^ (-4 / 5 : ℝ) * (1 - x) ^ (-4 / 5 : ℝ)) *
    (Y ^ (-4 / 5 : ℝ) * (1 - Y) ^ (-4 / 5 : ℝ))

/-- The two radial powers, respectively at zero and infinity. -/
@[expose] noncomputable def ladderAxisDom (u : ℝ) : ℝ :=
  if u ≤ 1 then u ^ (-1 / 3 : ℝ) else u ^ (-6 / 5 : ℝ)

/-- The three-variable power bound on the subtracted ladder. -/
@[expose] noncomputable def ladderRadialDom (Y x u : ℝ) : ℝ :=
  ladderEdgeDom Y x * ladderAxisDom u

private theorem ladderEdgeDom_le {Y x A B C D : ℝ} (hY : Y ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) (hA : -4 / 5 ≤ A) (hB : -4 / 5 ≤ B)
    (hC : -4 / 5 ≤ C) (hD : -4 / 5 ≤ D) :
    (x ^ A * (1 - x) ^ B) * (Y ^ C * (1 - Y) ^ D) ≤ ladderEdgeDom Y x := by
  have hx0 := hx.1
  have hY0 := hY.1
  have hx1 := hx.2
  have hY1 := hY.2
  unfold ladderEdgeDom
  have hAx := Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le hA
  have hBx := Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1 - x) (by linarith) hB
  have hCy := Real.rpow_le_rpow_of_exponent_ge hY0 hY1.le hC
  have hDy := Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1 - Y) (by linarith) hD
  exact mul_le_mul (mul_le_mul hAx hBx (by positivity) (by positivity))
    (mul_le_mul hCy hDy (by positivity) (by positivity)) (by positivity) (by positivity)

private theorem ladderAxisDom_le {u A B : ℝ} (hu : 0 < u) (hA : -1 / 3 ≤ A)
    (hB : B ≤ 0) (hAB : A + B ≤ -6 / 5) : u ^ A * (1 + u) ^ B ≤ ladderAxisDom u := by
  by_cases h : u ≤ 1
  · rw [ladderAxisDom, ite_eq_left h]
    calc
      _ ≤ u ^ A * 1 := by
        have hh : (1 + u) ^ B ≤ 1 := by
          simpa only [Real.one_rpow] using
            Real.rpow_le_rpow_of_nonpos one_pos (by linarith : 1 ≤ 1 + u) hB
        exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ u ^ (-1 / 3 : ℝ) := by
        rw [mul_one]
        exact Real.rpow_le_rpow_of_exponent_ge hu h hA
  · rw [ladderAxisDom, ite_eq_right h]
    calc
      _ ≤ u ^ A * u ^ B := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hu (by linarith : u ≤ 1 + u) hB) (by positivity)
      _ = u ^ (A + B) := (Real.rpow_add hu _ _).symm
      _ ≤ u ^ (-6 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hAB

private noncomputable def ladderOuterQuotient (d : ℂ) (Y x : ℝ) : ℂ :=
  let X : ℂ := x
  let V : ℂ := Y
  ladderEpsilon d *
    (X ^ 2 * V ^ 2 / 2 - 3 * X ^ 2 / 2 - X * V ^ 2 + 3 * X * V + 2 * X + V ^ 2 / 2 - 3 * V) -
    X ^ 2 * V ^ 2 / 2 + X ^ 2 * V / 2 + X * V ^ 2 - 5 * X * V / 2 + X - V ^ 2 / 2 + 2 * V - 1

private theorem ladderNoPair_sub_outer (d : ℂ) (Y x : ℝ) :
    ladderNumeratorNoPair d (Y + (1 - Y) * x) x - ladderOuterSoftCoeff d Y x =
      (x : ℂ) * ladderOuterQuotient d Y x := by
  simp only [ladderNumeratorNoPair, ladderOuterSoftCoeff, ladderOuterQuotient]
  push_cast
  ring

private noncomputable def ladderSoftQuotient (d : ℂ) (Y x : ℝ) : ℂ :=
  -(1 - (Y : ℂ) + ladderEpsilon d * Y) * (1 - (x : ℂ)) ^ 3

private theorem ladderOuterSoftCoeff_factor (d : ℂ) (Y x : ℝ) :
    ladderOuterSoftCoeff d Y x = (Y : ℂ) * ladderSoftQuotient d Y x := by
  simp only [ladderOuterSoftCoeff, ladderSoftQuotient]
  ring

private theorem ladderPolynomialBounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℂ}, ‖ladderEpsilon d‖ ≤ 1 / 100 →
      ∀ {Y x : ℝ}, Y ∈ Ioo 0 1 → x ∈ Ioo 0 1 →
        ‖ladderOuterQuotient d Y x‖ ≤ C ∧
        ‖ladderSoftQuotient d Y x‖ ≤ C ∧
        ‖ladderUVPoly d x‖ ≤ C ∧ ‖ladderInverseRadialPoly d Y x‖ ≤ C := by
  let S := Metric.closedBall (4 : ℂ) (1 / 50) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have h1 : Continuous (fun p : ℂ × ℝ × ℝ => ladderOuterQuotient p.1 p.2.1 p.2.2) := by
    unfold ladderOuterQuotient ladderEpsilon
    dsimp only
    fun_prop
  have h2 : Continuous (fun p : ℂ × ℝ × ℝ => ladderSoftQuotient p.1 p.2.1 p.2.2) := by
    unfold ladderSoftQuotient ladderEpsilon
    fun_prop
  have h3 : Continuous (fun p : ℂ × ℝ × ℝ => ladderUVPoly p.1 p.2.2) := by
    unfold ladderUVPoly ladderEpsilon
    fun_prop
  have h4 : Continuous (fun p : ℂ × ℝ × ℝ => ladderInverseRadialPoly p.1 p.2.1 p.2.2) := by
    unfold ladderInverseRadialPoly ladderEpsilon
    dsimp only
    fun_prop
  obtain ⟨C1, hC1⟩ := hc.exists_bound_of_continuousOn h1.continuousOn
  obtain ⟨C2, hC2⟩ := hc.exists_bound_of_continuousOn h2.continuousOn
  obtain ⟨C3, hC3⟩ := hc.exists_bound_of_continuousOn h3.continuousOn
  obtain ⟨C4, hC4⟩ := hc.exists_bound_of_continuousOn h4.continuousOn
  refine ⟨|C1| + |C2| + |C3| + |C4| + 1, by positivity, ?_⟩
  intro d hd Y x hY hx
  have hmem : (d, Y, x) ∈ S := by
    refine ⟨?_, Ioo_subset_Icc_self hY, Ioo_subset_Icc_self hx⟩
    rw [Metric.mem_closedBall, dist_eq_norm, show d - 4 = -2 * ladderEpsilon d by
      unfold ladderEpsilon; ring, norm_mul]
    norm_num
    linarith
  refine ⟨(hC1 _ hmem).trans ?_, (hC2 _ hmem).trans ?_, (hC3 _ hmem).trans ?_,
    (hC4 _ hmem).trans ?_⟩
  all_goals linarith [le_abs_self C1, le_abs_self C2, le_abs_self C3, le_abs_self C4,
    abs_nonneg C1, abs_nonneg C2, abs_nonneg C3, abs_nonneg C4]


private theorem ladderGammaBound (j : ℕ) (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d l : ℂ}, ‖ladderEpsilon d‖ ≤ 1 / 100 →
      ‖l‖ ≤ 1 / 1000 → ‖Gamma (j + 2 * ladderEpsilon d + 6 * l)‖ ≤ C := by
  let S := Metric.closedBall (j : ℂ) (1 / 10)
  have hc : ContinuousOn Gamma S := by
    intro z hz
    have hr : 0 < z.re := by
      have hh := abs_re_le_norm (z - j)
      have hd : ‖z - j‖ ≤ 1 / 10 := by
        simpa [S, Metric.mem_closedBall, dist_eq_norm] using hz
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      simp only [sub_re, natCast_re] at hh
      linarith [neg_abs_le (z.re - j)]
    apply (continuousAt_Gamma _ ?_).continuousWithinAt
    intro m hm
    have hr' := congrArg re hm
    simp only [neg_re, natCast_re] at hr'
    linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨C,hC⟩ := (isCompact_closedBall (j : ℂ) (1 / 10)).exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, fun {d l} hd hl => (hC _ ?_).trans (by linarith [le_abs_self C])⟩
  rw [Metric.mem_closedBall, dist_eq_norm, show (j : ℂ) + 2 * ladderEpsilon d + 6 * l - j =
    2 * ladderEpsilon d + 6 * l by ring]
  have hh := norm_add_le (2 * ladderEpsilon d) (6 * l)
  simp only [norm_mul, norm_ofNat] at hh
  linarith

private theorem ladderRadialGate_gain {l : ℂ} (hl : ‖l‖ ≤ 1 / 1000)
    {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    ‖ladderRadialGate l r u‖ ≤ u ^ (1 / 2 : ℝ) / r ^ (1 / 2 : ℝ) := by
  rw [← Real.div_rpow hu.le hr.le]
  by_cases h : r < u
  · exact (norm_ladderRadialGate_le hl hr hu).trans
      (Real.one_le_rpow ((one_le_div hr).mpr h.le) (by norm_num))
  · simp only [ladderRadialGate, ite_eq_right h, norm_zero]
    positivity

private theorem ladderRadialGate_inv_gain {l : ℂ} (hl : ‖l‖ ≤ 1 / 1000)
    {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    ‖ladderRadialGate l r u‖ / u ≤ r ^ (-3 / 4 : ℝ) * u ^ (-1 / 4 : ℝ) := by
  by_cases h : r < u
  · calc
      _ ≤ 1 / u := div_le_div_of_nonneg_right (norm_ladderRadialGate_le hl hr hu) hu.le
      _ = u ^ (-3 / 4 : ℝ) * u ^ (-1 / 4 : ℝ) := by
        rw [← Real.rpow_add hu, show (-3 / 4 : ℝ) + -1 / 4 = -1 by norm_num,
          Real.rpow_neg_one, one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr h.le (by norm_num)) (by positivity)
  · simp only [ladderRadialGate, ite_eq_right h, norm_zero, zero_div]
    positivity

private theorem ladderPowerFactors {Y x u A B C D E H a c z t : ℝ}
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hu : 0 < u) :
    ((x ^ A * (1 - x) ^ B) * (Y ^ C * (1 - Y) ^ D)) *
          (u ^ E * (1 + u) ^ H) * (x ^ a * Y ^ c * (1 - Y) ^ z * u ^ t) =
      ((x ^ (A + a) * (1 - x) ^ B) * (Y ^ (C + c) * (1 - Y) ^ (D + z))) *
        (u ^ (E + t) * (1 + u) ^ H) := by
  rw [Real.rpow_add hx.1, Real.rpow_add hY.1, Real.rpow_add (sub_pos.mpr hY.2),
    Real.rpow_add hu]
  ring

private theorem ladderPowerFactors_le {Y x u A B C D E H a c z t : ℝ}
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hu : 0 < u)
    (hA : -4 / 5 ≤ A + a) (hB : -4 / 5 ≤ B)
    (hC : -4 / 5 ≤ C + c) (hD : -4 / 5 ≤ D + z)
    (hE : -1 / 3 ≤ E + t) (hH : H ≤ 0) (hEH : E + t + H ≤ -6 / 5) :
    ((x ^ A * (1 - x) ^ B) * (Y ^ C * (1 - Y) ^ D)) *
        (u ^ E * (1 + u) ^ H) * (x ^ a * Y ^ c * (1 - Y) ^ z * u ^ t) ≤
      ladderRadialDom Y x u := by
  rw [ladderPowerFactors hY hx hu, ladderRadialDom]
  have hx0 := hx.1
  have hy0 := hY.1
  have hx1 := sub_pos.mpr hx.2
  have hy1 := sub_pos.mpr hY.2
  exact mul_le_mul (ladderEdgeDom_le hY hx hA hB hC hD)
    (ladderAxisDom_le hu hE hH hEH) (by positivity) (by unfold ladderEdgeDom; positivity)

/-- All four terms of the subtracted line integrand have an integrable power bound. -/
theorem exists_ladderRadialDom :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d l : ℂ}, ‖ladderEpsilon d‖ ≤ 1 / 100 →
      ‖l‖ ≤ 1 / 1000 → ∀ {Y x u : ℝ}, Y ∈ Ioo 0 1 → x ∈ Ioo 0 1 → 0 < u →
      ‖ladderRadialRemainder d l Y x u‖ ≤ C * ladderRadialDom Y x u := by
  obtain ⟨C,hC,hpoly⟩ := ladderPolynomialBounds
  obtain ⟨G1,hG1,hgamma1⟩ := ladderGammaBound 1 (by decide)
  obtain ⟨G2,hG2,hgamma2⟩ := ladderGammaBound 2 (by decide)
  refine ⟨9 * C * G2 + 5 * C * G1, by positivity, ?_⟩
  intro d l hd hl Y x u hY hx hu
  have hy := hY.1
  have hx0 := hx.1
  have hY1 : 0 < 1 - Y := sub_pos.mpr hY.2
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  let r := x * (1 - Y) / Y
  have hr : 0 < r := by dsimp [r]; positivity
  let k := ladderRadialGate l r u
  let n := ladderNumeratorNoPair d (Y + (1 - Y) * x) x
  let t := ladderOuterSoftCoeff d Y x
  let p := ladderUVPoly d x
  let q := ladderInverseRadialPoly d Y x
  let ρ := (ladderEpsilon d).re
  let η := l.re
  have hρa : |ρ| ≤ 1 / 100 := (abs_re_le_norm _).trans hd
  have hηa : |η| ≤ 1 / 1000 := (abs_re_le_norm _).trans hl
  obtain ⟨hρl,hρh⟩ := abs_le.mp hρa
  obtain ⟨hηl,hηh⟩ := abs_le.mp hηa
  obtain ⟨hn,ht,hp,hq⟩ := hpoly hd hY hx
  have hnx : ‖n - t‖ ≤ C * x := by
    change ‖ladderNumeratorNoPair d (Y + (1 - Y) * x) x -
      ladderOuterSoftCoeff d Y x‖ ≤ _
    rw [ladderNoPair_sub_outer, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hx0, mul_comm C]
    exact mul_le_mul_of_nonneg_left hn hx0.le
  have htY : ‖t‖ ≤ C * Y := by
    change ‖ladderOuterSoftCoeff d Y x‖ ≤ _
    rw [ladderOuterSoftCoeff_factor, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos hy, mul_comm C]
    exact mul_le_mul_of_nonneg_left ht hy.le
  have hk : ‖k‖ ≤ u ^ (1 / 2 : ℝ) / r ^ (1 / 2 : ℝ) := ladderRadialGate_gain hl hr hu
  have hk1 : ‖k - 1‖ ≤ 8 * (r / u) ^ (1 / 4 : ℝ) :=
    norm_ladderRadialGate_sub_one hl hr hu
  have hki : ‖k‖ / u ≤ r ^ (-3 / 4 : ℝ) * u ^ (-1 / 4 : ℝ) :=
    ladderRadialGate_inv_gain hl hr hu
  let F0 := x ^ (-1 / 2 : ℝ) * Y ^ (-1 / 2 : ℝ) * (1 - Y) ^ (-1 / 2 : ℝ) *
    u ^ (1 / 2 : ℝ)
  let F1 := x ^ (-3 / 4 : ℝ) * Y ^ (-1 / 4 : ℝ) * (1 - Y) ^ (1 / 4 : ℝ) *
    u ^ (-1 / 4 : ℝ)
  let F2 := x ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) * (1 - Y) ^ (1 / 4 : ℝ) *
    u ^ (-1 / 4 : ℝ)
  let F3 := x ^ (1 / 4 : ℝ) * Y ^ (-1 / 4 : ℝ) * (1 - Y) ^ (-3 / 4 : ℝ) *
    u ^ (-1 / 4 : ℝ)
  have eq0 : u ^ (1 / 2 : ℝ) / r ^ (1 / 2 : ℝ) * (C * x) / (x * Y) = C * F0 := by
    unfold F0
    have hhy : Y ^ (-1 / 2 : ℝ) = Y ^ (1 / 2 : ℝ) / Y := by
      rw [← Real.rpow_sub_one hy.ne']
      norm_num
    rw [hhy]
    simp only [r, Real.div_rpow (mul_nonneg hx0.le hY1.le) hy.le,
      Real.mul_rpow hx0.le hY1.le, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
      Real.rpow_neg hx0.le, Real.rpow_neg hY1.le]
    field_simp
  have eq1 : (8 * (r / u) ^ (1 / 4 : ℝ)) * (C * Y) / (x * Y) = 8 * C * F1 := by
    unfold F1
    rw [show (-3 / 4 : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub_one hx0.ne']
    simp only [r, Real.div_rpow (div_nonneg (mul_nonneg hx0.le hY1.le) hy.le) hu.le,
      Real.div_rpow (mul_nonneg hx0.le hY1.le) hy.le, Real.mul_rpow hx0.le hY1.le,
      show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hy.le, Real.rpow_neg hu.le]
    field_simp
  have eq2 : Y / 2 * (8 * (r / u) ^ (1 / 4 : ℝ) * C) = 4 * C * F2 := by
    unfold F2
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.rpow_sub hy, Real.rpow_one]
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, Real.rpow_neg hu.le]
    simp only [r, Real.div_rpow (div_nonneg (mul_nonneg hx0.le hY1.le) hy.le) hu.le,
      Real.div_rpow (mul_nonneg hx0.le hY1.le) hy.le, Real.mul_rpow hx0.le hY1.le]
    field_simp
    ring
  have eq3 : Y / 2 * (r ^ (-3 / 4 : ℝ) * u ^ (-1 / 4 : ℝ) * (x * C / Y ^ 2)) =
      C / 2 * F3 := by
    unfold F3
    rw [show (-1 / 4 : ℝ) = 3 / 4 - 1 by norm_num,
      Real.rpow_sub_one hu.ne', Real.rpow_sub_one hy.ne',
      show (1 / 4 : ℝ) = 1 - 3 / 4 by norm_num, Real.rpow_sub hx0, Real.rpow_one]
    simp only [r, show (-3 / 4 : ℝ) = -(3 / 4) by ring,
      Real.rpow_neg (div_nonneg (mul_nonneg hx0.le hY1.le) hy.le),
      Real.div_rpow (mul_nonneg hx0.le hY1.le) hy.le, Real.mul_rpow hx0.le hY1.le,
      Real.rpow_neg hY1.le]
    field_simp
  let E := (x ^ (-2 * ρ + 8 * η) * (1 - x) ^ (3 * η)) *
    (Y ^ (-2 * ρ - η) * (1 - Y) ^ (6 * η))
  let J := fun j : ℝ => u ^ ρ * (1 + u) ^ (-j - 2 * ρ - 6 * η)
  have f0 : E * J 2 * F0 ≤ ladderRadialDom Y x u := by
    apply ladderPowerFactors_le hY hx hu <;> linarith
  have f1 : E * J 2 * F1 ≤ ladderRadialDom Y x u := by
    apply ladderPowerFactors_le hY hx hu <;> linarith
  have f2 : E * J 1 * F2 ≤ ladderRadialDom Y x u := by
    apply ladderPowerFactors_le hY hx hu <;> linarith
  have f3 : E * J 1 * F3 ≤ ladderRadialDom Y x u := by
    apply ladderPowerFactors_le hY hx hu <;> linarith
  have hb0 : ‖k * (n - t) + (k - 1) * t‖ / (x * Y) ≤ C * F0 + 8 * C * F1 := by
    rw [← eq0, ← eq1, ← add_div]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul hk hnx (norm_nonneg _) (by positivity))
      (mul_le_mul hk1 htY (norm_nonneg _) (by positivity))
  have hb1 : Y / 2 * ‖(k - 1) * p + k * (x : ℂ) * q / ((Y : ℂ) ^ 2 * u)‖ ≤
      4 * C * F2 + C / 2 * F3 := by
    rw [← eq2, ← eq3, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    simp only [norm_mul, norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hx0,
      abs_of_pos hy, abs_of_pos hu]
    apply add_le_add (mul_le_mul hk1 hp (norm_nonneg _) (by positivity))
    rw [show ‖k‖ * x * ‖q‖ / (Y ^ 2 * u) = (‖k‖ / u) * (x * ‖q‖ / Y ^ 2) by ring]
    exact mul_le_mul hki (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq hx0.le)
      (sq_nonneg _)) (by positivity) (by positivity)
  have hΓ1 : ‖Gamma (1 + 2 * ladderEpsilon d + 6 * l)‖ ≤ G1 := by
    exact_mod_cast hgamma1 hd hl
  have hΓ2 : ‖Gamma (2 + 2 * ladderEpsilon d + 6 * l)‖ ≤ G2 := by
    exact_mod_cast hgamma2 hd hl
  have hu1 : 0 < 1 + u := by positivity
  have hexp (j : ℕ) :
      ‖(1 + (u : ℂ)) ^ (-(j : ℂ) - 2 * ladderEpsilon d - 6 * l)‖ =
        (1 + u) ^ (-(j : ℝ) - 2 * ρ - 6 * η) := by
    rw [← ofReal_one, ← ofReal_add, norm_cpow_eq_rpow_re_of_pos hu1]
    simp only [sub_re, mul_re, neg_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re, ρ, η]
  have hexp1 := hexp 1
  have hexp2 := hexp 2
  simp only [Nat.cast_one] at hexp1
  simp only [Nat.cast_ofNat] at hexp2
  have hnorm : ‖ladderRadialRemainder d l Y x u‖ ≤
      E * (J 2 * ‖Gamma (2 + 2 * ladderEpsilon d + 6 * l)‖ *
          (‖k * (n - t) + (k - 1) * t‖ / (x * Y)) +
        J 1 * ‖Gamma (1 + 2 * ladderEpsilon d + 6 * l)‖ *
          (Y / 2 * ‖(k - 1) * p + k * (x : ℂ) * q / ((Y : ℂ) ^ 2 * u)‖)) := by
    unfold ladderRadialRemainder
    dsimp only
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans_eq ?_
    simp only [norm_mul, norm_div, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos hx0,
      abs_of_pos hy,
      norm_cpow_eq_rpow_re_of_pos hx0, norm_cpow_eq_rpow_re_of_pos hy,
      norm_cpow_eq_rpow_re_of_pos hY1, norm_cpow_eq_rpow_re_of_pos hx1,
      norm_cpow_eq_rpow_re_of_pos hu, add_re, sub_re, mul_re, re_ofNat, im_ofNat, neg_re,
      neg_im, zero_mul, sub_zero, E, J, ρ, η]
    rw [hexp2, hexp1]
    simp only [k, r, n, t, p, q, ρ, η, neg_mul]
    ring
  have hh0 : 0 ≤ ‖k * (n - t) + (k - 1) * t‖ / (x * Y) := by positivity
  have hh1 : 0 ≤ Y / 2 * ‖(k - 1) * p + k * (x : ℂ) * q / ((Y : ℂ) ^ 2 * u)‖ :=
    by positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hJ (j : ℝ) : 0 ≤ J j := by unfold J; positivity
  have hsum := hnorm.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hΓ2 (hJ 2)) hb0 hh0 (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hΓ1 (hJ 1)) hb1 hh1 (by positivity))) hE)
  have hA := mul_le_mul_of_nonneg_left f0 (show 0 ≤ C * G2 by positivity)
  have hB := mul_le_mul_of_nonneg_left f1 (show 0 ≤ 8 * C * G2 by positivity)
  have hD := mul_le_mul_of_nonneg_left f2 (show 0 ≤ 4 * C * G1 by positivity)
  have hF := mul_le_mul_of_nonneg_left f3 (show 0 ≤ C / 2 * G1 by positivity)
  have hNon : 0 ≤ ladderRadialDom Y x u := by
    unfold ladderRadialDom ladderAxisDom ladderEdgeDom
    split <;> positivity
  apply hsum.trans
  linarith only [hA, hB, hD, hF, mul_nonneg (show 0 ≤ C / 2 * G1 by positivity) hNon]

end QED.DimReg.LadderBridge
