/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorFTC
import QED.ThreeLoopE.SetEMastersI4OuterReciprocalFactor

/-!
# Set (e), master I₄: the single-letter endpoint words

A single reciprocal word is the log of its root difference with
the initial log constant removed. At the final endpoint the
forward and reverse values cancel their common cut contribution.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

theorem i4_reciprocal_single_eq_log {r : α → ℝ} {a b : α}
    (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    (e : α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4ReciprocalWord r a b [e] x =
      log (x - i4ReciprocalCoordinate r a b e) - log (i4ReciprocalCoordinate r a b e) := by
  let q := i4ReciprocalCoordinate r a b e
  have H := i4_reciprocal_log_sum_eq hinj hab hno (c := 1) one_ne_zero [(1, e)] hx
  have h : log (i4OuterLocalAffine q 0 1 0) = log q := by
    by_cases hq : q = 0
    · simp [i4OuterLocalAffine, hq]
    · simp [i4OuterLocalAffine, hq, log_neg_eq_log]
  simp only [i4OuterFactor, i4ReciprocalFactors, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, zpow_one, mul_one, one_mul, i4ReciprocalLogSum, i4ReciprocalWithInitial,
    i4OuterLocalUnit, i4ReciprocalFactorWeights, i4ReciprocalPrefixSum, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, I4ReciprocalSum.prepend, Int.cast_one,
    I4ReciprocalSum.value, List.sum_cons, List.sum_nil, add_zero] at H
  change log (x - q) =
    log (i4OuterLocalAffine q 0 1 0) * i4ReciprocalWord r a b [] x +
      i4ReciprocalWord r a b [e] x at H
  rw [h] at H
  change log (x - q) = log q * 1 + i4ReciprocalWord r a b [e] x at H
  linarith

theorem i4_reciprocal_endpoint_single_eq_log {r : α → ℝ} {a b : α}
    (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1) (e : α) :
    i4ReciprocalEndpointWord r a b [e] =
      log (1 - i4ReciprocalCoordinate r a b e) - log (i4ReciprocalCoordinate r a b e) := by
  have hh : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hr : 1 - (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  change 1 * i4ReciprocalWord r a b [e] (1 / 2) -
    i4ReciprocalWord r b a [e] (1 - 1 / 2) * 1 = _
  rw [one_mul, mul_one]
  rw [i4_reciprocal_single_eq_log hinj hab hno e hh,
    i4_reciprocal_single_eq_log hinj hab.symm
      (i4_reciprocal_coordinate_reverse_avoids hinj hab hno) e hr,
    i4_reciprocal_coordinate_reverse hinj hab]
  have H : 1 - 1 / 2 - (1 - i4ReciprocalCoordinate r a b e) =
      -(1 / 2 - i4ReciprocalCoordinate r a b e) := by ring
  rw [H, log_neg_eq_log]
  ring

theorem i4_outer_sector_gpl_single_eq_log (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) (e : I4OuterRoot) :
    i4OuterSectorGPL j [e] z = log (1 - j.chart z e) - log (j.chart z e) := by
  have hab : j.start ≠ j.finish :=
    fun h => (i4_outer_sector_start_lt_finish j hz).ne (congrArg (I4OuterRoot.value z) h)
  rw [i4_outer_sector_gpl_eq_reciprocal j hz,
    i4_reciprocal_endpoint_single_eq_log (i4_outer_half_root_injective hz) hab
      (i4_outer_sector_chart_avoids j hz)]
  rfl

end QED.ThreeLoopE

end
