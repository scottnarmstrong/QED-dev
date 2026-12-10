/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalPhysical

/-!
# Set (e), master I₄: initial constants of a physical factor

In the normalized chart, the order is the sum of exponents of the
starting root. The unit factors at zero are the physical root
differences with the interval width for each starting-root factor.
-/

@[expose] public section

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α] {r : α → ℝ} {a b : α}

omit [DecidableEq α] in
private theorem i4_reciprocal_coordinate_eq_zero (hinj : Function.Injective r)
    (hL : r b - r a ≠ 0) (e : α) : i4ReciprocalCoordinate r a b e = 0 ↔ e = a := by
  rw [i4ReciprocalCoordinate, div_eq_zero_iff, or_iff_left hL, sub_eq_zero]
  exact ⟨fun h => hinj h, congrArg r⟩

theorem i4_reciprocal_initial_order (hinj : Function.Injective r) (hL : r b - r a ≠ 0)
    (u : List (ℤ × α)) :
    i4OuterLocalOrder (i4ReciprocalFactors r a b u) 0 =
      (u.map fun q => if q.2 = a then q.1 else 0).sum := by
  simp only [i4OuterLocalOrder, i4ReciprocalFactors, List.map_map, Function.comp_def,
    i4_reciprocal_coordinate_eq_zero hinj hL]

theorem i4_reciprocal_initial_unit (hinj : Function.Injective r) (hL : r b - r a ≠ 0)
    (C : ℝ) (u : List (ℤ × α)) :
    i4OuterLocalUnit (i4ReciprocalChartLead r a b C u) (i4ReciprocalFactors r a b u) 0 1 0 =
      C * (u.map fun q => (if q.2 = a then r b - r a else r a - r q.2) ^ q.1).prod := by
  have he (e : α) :
      (r b - r a) * i4OuterLocalAffine (i4ReciprocalCoordinate r a b e) 0 1 0 =
        if e = a then r b - r a else r a - r e := by
    have H := i4_reciprocal_coordinate_eq_zero hinj hL e
    by_cases h : e = a
    · have h' := H.mpr h
      rw [i4OuterLocalAffine, ite_eq_left h', ite_eq_left h, mul_one]
    · have h' := mt H.mp h
      simp only [i4OuterLocalAffine, ite_eq_right h, ite_eq_right h', mul_zero, add_zero,
        zero_sub, mul_neg]
      rw [i4ReciprocalCoordinate, ← mul_div_assoc, mul_div_cancel_left₀ _ hL, neg_sub]
  simp only [i4OuterLocalUnit, i4ReciprocalChartLead, i4ReciprocalFactors, List.map_map,
    Function.comp_def, mul_assoc]
  congr 1
  rw [← List.prod_map_mul]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [← mul_zpow, he]

end QED.ThreeLoopE

end
