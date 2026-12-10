/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterMappedGapFactors

/-!
# Set (e), master I₄: rational monomials for ratios of mapped gaps

Taking a ratio subtracts the four exponents and divides the
leading coefficients. When both gaps are nonzero the leading
coefficient is still one of the two unit signs.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- Ratio of two ray monomials. -/
noncomputable def I4RayMonomial.divBy (m n : I4RayMonomial) : I4RayMonomial :=
  ⟨m.coefficient / n.coefficient, m.order - n.order, m.oneOrder - n.oneOrder,
    m.negOneOrder - n.negOneOrder, m.quadraticOrder - n.quadraticOrder⟩

theorem i4_ray_monomial_div_by_value (m n : I4RayMonomial) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (m.divBy n).value x = m.value x / n.value x := by
  have hn := (add_pos zero_lt_one hx.1).ne'
  have hq : (1 + x + x ^ 2 : ℝ) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (add_pos zero_lt_one hx.1) (sq_nonneg x)).ne'
  simp only [I4RayMonomial.divBy, I4RayMonomial.value, I4RayMonomial.unit,
    zpow_sub₀ hx.1.ne', zpow_sub₀ (sub_pos.mpr hx.2).ne', zpow_sub₀ hn, zpow_sub₀ hq,
    div_eq_mul_inv, mul_inv]
  ring

theorem i4_outer_mapped_gap_ratio_value {x : ℝ} (hx : x ∈ Ioo 0 1)
    (a b c d : I4OuterRoot) :
    ((a.mappedGap b).divBy (c.mappedGap d)).value x =
      (a.value (i4OuterHalfMap x) - b.value (i4OuterHalfMap x)) /
        (c.value (i4OuterHalfMap x) - d.value (i4OuterHalfMap x)) := by
  rw [i4_ray_monomial_div_by_value _ _ hx, i4_outer_mapped_gap_factor_value hx,
    i4_outer_mapped_gap_factor_value hx]

theorem i4_outer_mapped_gap_ratio_coefficient {a b c d : I4OuterRoot} (hab : a ≠ b)
    (hcd : c ≠ d) :
    (((a.mappedGap b).divBy (c.mappedGap d)).coefficient = -1) ∨
      (((a.mappedGap b).divBy (c.mappedGap d)).coefficient = 1) := by
  rcases i4_outer_mapped_gap_coefficient a b hab with h₁ | h₁ <;>
    rcases i4_outer_mapped_gap_coefficient c d hcd with h₂ | h₂ <;>
    norm_num [I4RayMonomial.divBy, h₁, h₂]

end QED.ThreeLoopE

end
