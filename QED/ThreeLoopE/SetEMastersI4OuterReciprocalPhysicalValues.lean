/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalPhysical

/-!
# Set (e), master I₄: word sums for physical factored arguments

The logarithm, dilogarithm, and trilogarithm in the physical
argument become finite word sums in the unit chart.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α] {r : α → ℝ} {a b : α}

theorem i4_reciprocal_physical_log_eq (hinj : Function.Injective r) (hab : r a < r b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    {C : ℝ} (hC : C ≠ 0) (u : List (ℤ × α)) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    log (i4ReciprocalPhysicalFactor r C u (r a + (r b - r a) * x)) =
      (i4ReciprocalLogSum r a b (i4ReciprocalChartLead r a b C u) u).value r a b x := by
  have hL := (sub_pos.mpr hab).ne'
  rw [i4_reciprocal_physical_factor_chart hL]
  exact i4_reciprocal_log_sum_eq hinj (fun h => hab.ne (congrArg r h)) hno
    (i4_reciprocal_chart_lead_ne hL hC u) u hx

theorem i4_reciprocal_physical_dilog_eq (hinj : Function.Injective r) (hab : r a < r b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    {C D : ℝ} (hC : C ≠ 0) (hD : D ≠ 0) (u v : List (ℤ × α))
    (hcomp : ∀ p ∈ Ioo (r a) (r b),
      1 - i4ReciprocalPhysicalFactor r C u p = i4ReciprocalPhysicalFactor r D v p)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4RealDilog (i4ReciprocalPhysicalFactor r C u (r a + (r b - r a) * x)) =
      (i4ReciprocalDilogSum r a b (i4ReciprocalChartLead r a b C u)
        (i4ReciprocalChartLead r a b D v) u v).value r a b x := by
  have hL := (sub_pos.mpr hab).ne'
  rw [i4_reciprocal_physical_factor_chart hL]
  exact i4_reciprocal_dilog_sum_eq hinj (fun h => hab.ne (congrArg r h)) hno
    (i4_reciprocal_chart_lead_ne hL hC u) (i4_reciprocal_chart_lead_ne hL hD v) u v
    (fun _ ht => i4_reciprocal_physical_complement_chart hab C D u v hcomp ht) hx

theorem i4_reciprocal_physical_trilog_eq (hinj : Function.Injective r) (hab : r a < r b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    {C D : ℝ} (hC : C ≠ 0) (hD : D ≠ 0) (u v : List (ℤ × α))
    (hcomp : ∀ p ∈ Ioo (r a) (r b),
      1 - i4ReciprocalPhysicalFactor r C u p = i4ReciprocalPhysicalFactor r D v p)
    (hpos : ∀ p ∈ Ioo (r a) (r b), 0 < i4ReciprocalPhysicalFactor r D v p)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4Trilog (i4ReciprocalPhysicalFactor r C u (r a + (r b - r a) * x)) =
      (i4ReciprocalTrilogSum r a b (i4ReciprocalChartLead r a b C u)
        (i4ReciprocalChartLead r a b D v) u v).value r a b x := by
  have hL := (sub_pos.mpr hab).ne'
  rw [i4_reciprocal_physical_factor_chart hL]
  refine i4_reciprocal_trilog_sum_eq hinj (fun h => hab.ne (congrArg r h)) hno
    (i4_reciprocal_chart_lead_ne hL hC u) (i4_reciprocal_chart_lead_ne hL hD v) u v
    (fun _ ht => i4_reciprocal_physical_complement_chart hab C D u v hcomp ht) ?_ hx
  intro t ht
  have H := hpos _ (i4_reciprocal_chart_mem hab ht)
  rw [i4_reciprocal_physical_factor_chart hL,
    ← i4_reciprocal_physical_complement_chart hab C D u v hcomp ht] at H
  exact sub_pos.mp H

end QED.ThreeLoopE

end
