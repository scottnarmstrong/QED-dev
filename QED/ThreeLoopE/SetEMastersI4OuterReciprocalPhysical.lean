/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalPolylog
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Set (e), master I₄: physical factors in a reciprocal chart

An affine factor in the physical variable is the chart width times
the corresponding unit factor. This transports factorizations of
arguments and complements to the normalized GPL formulas.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

variable {α : Type*} {r : α → ℝ} {a b : α}

/-- A factored expression in the physical coordinate. -/
noncomputable def i4ReciprocalPhysicalFactor (r : α → ℝ) (C : ℝ)
    (u : List (ℤ × α)) (p : ℝ) : ℝ :=
  i4OuterFactor C (u.map fun q => (q.1, r q.2)) p

/-- Multiply the leading coefficient by the width powers of the factors. -/
noncomputable def i4ReciprocalChartLead (r : α → ℝ) (a b : α) (C : ℝ)
    (u : List (ℤ × α)) : ℝ :=
  C * (u.map fun q => (r b - r a) ^ q.1).prod

theorem i4_reciprocal_chart_lead_ne (hL : r b - r a ≠ 0) {C : ℝ} (hC : C ≠ 0)
    (u : List (ℤ × α)) : i4ReciprocalChartLead r a b C u ≠ 0 := by
  apply mul_ne_zero hC
  induction u with
  | nil => exact one_ne_zero
  | cons q u ih => exact mul_ne_zero (zpow_ne_zero _ hL) ih

theorem i4_reciprocal_physical_factor_chart (hL : r b - r a ≠ 0)
    (C : ℝ) (u : List (ℤ × α)) (x : ℝ) :
    i4ReciprocalPhysicalFactor r C u (r a + (r b - r a) * x) =
      i4OuterFactor (i4ReciprocalChartLead r a b C u) (i4ReciprocalFactors r a b u) x := by
  have he (e : α) :
      r a + (r b - r a) * x - r e = (r b - r a) * (x - i4ReciprocalCoordinate r a b e) := by
    unfold i4ReciprocalCoordinate
    field_simp [hL]
    ring
  simp only [i4ReciprocalPhysicalFactor, i4OuterFactor, List.map_map, Function.comp_def,
    he, mul_zpow, List.prod_map_mul, i4ReciprocalChartLead, i4ReciprocalFactors, mul_assoc]

theorem i4_reciprocal_chart_mem {x : ℝ} (hab : r a < r b) (hx : x ∈ Ioo 0 1) :
    r a + (r b - r a) * x ∈ Ioo (r a) (r b) := by
  have hL := sub_pos.mpr hab
  exact ⟨lt_add_of_pos_right _ (mul_pos hL hx.1),
    by linarith [mul_lt_mul_of_pos_left hx.2 hL]⟩

theorem i4_reciprocal_physical_complement_chart (hab : r a < r b) (C D : ℝ)
    (u v : List (ℤ × α))
    (hcomp : ∀ p ∈ Ioo (r a) (r b),
      1 - i4ReciprocalPhysicalFactor r C u p = i4ReciprocalPhysicalFactor r D v p)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    1 - i4OuterFactor (i4ReciprocalChartLead r a b C u) (i4ReciprocalFactors r a b u) x =
      i4OuterFactor (i4ReciprocalChartLead r a b D v) (i4ReciprocalFactors r a b v) x := by
  rw [← i4_reciprocal_physical_factor_chart (sub_pos.mpr hab).ne',
    ← i4_reciprocal_physical_factor_chart (sub_pos.mpr hab).ne']
  exact hcomp _ (i4_reciprocal_chart_mem hab hx)

end QED.ThreeLoopE

end
