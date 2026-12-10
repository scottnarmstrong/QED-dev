/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorFTC
public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalWeightedDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Set (e), master I₄: sector primitives with polynomial coefficients

A polynomial coefficient is differentiable at both chart endpoints.
Its ordinary derivative and the reciprocal word derivative produce
the two contributions to the sector density.
-/

@[expose] public section

open Set Real MeasureTheory Polynomial

namespace QED.ThreeLoopE

/-- Apply the affine substitution to the polynomial coefficients and their derivatives. -/
noncomputable def i4OuterSectorPolyCoeffs (j : I4ReciprocalSector) (z : ℝ)
    (u : List (Polynomial ℝ × List I4OuterRoot)) :
    List (((ℝ → ℝ) × (ℝ → ℝ)) × List I4OuterRoot) :=
  let a := j.start.value z
  let L := j.finish.value z - a
  u.map fun q =>
    ((fun t => q.1.eval (a + L * t), fun t => L * q.1.derivative.eval (a + L * t)), q.2)

/-- The density of the sector primitive after the affine substitution. -/
noncomputable def i4OuterSectorPolyDensity (j : I4ReciprocalSector) (z : ℝ)
    (u : List (Polynomial ℝ × List I4OuterRoot)) (t : ℝ) : ℝ :=
  let r := I4OuterRoot.value z
  (i4ReciprocalWeightedDerivative r j.start j.finish t (i4OuterSectorPolyCoeffs j z u)).value
    r j.start j.finish t

private theorem i4_hasDerivAt_sector_poly_coeff (P : Polynomial ℝ) (a L t : ℝ) :
    HasDerivAt (fun x => P.eval (a + L * x)) (L * P.derivative.eval (a + L * t)) t := by
  have H := (hasDerivAt_id' t).const_mul L |>.const_add a
  simpa only [Function.comp_def, mul_one, mul_comm] using (P.hasDerivAt (a + L * t)).comp t H

theorem i4_outer_sector_poly_integral (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) (u : List (Polynomial ℝ × List I4OuterRoot))
    {f : ℝ → ℝ} (hi : IntervalIntegrable f volume (j.start.value z) (j.finish.value z))
    (hD : ∀ t ∈ Ioo (0 : ℝ) 1, i4OuterSectorPolyDensity j z u t =
      (j.finish.value z - j.start.value z) *
        f (j.start.value z + (j.finish.value z - j.start.value z) * t)) :
    (∫ p in (j.start.value z)..(j.finish.value z), f p) =
      (u.map fun q => q.1.eval (j.finish.value z) * i4OuterSectorGPL j q.2 z).sum -
        (u.map fun q => if q.2 = [] then q.1.eval (j.start.value z) else 0).sum := by
  let v := i4OuterSectorPolyCoeffs j z u
  let V := v.map fun q => (q.1.1, q.2)
  have hc : ∀ t : ℝ, ∀ q ∈ v, HasDerivAt q.1.1 (q.1.2 t) t := by
    intro t q hq
    obtain ⟨⟨P, w⟩, _, rfl⟩ := List.mem_map.mp hq
    exact i4_hasDerivAt_sector_poly_coeff P (j.start.value z)
      (j.finish.value z - j.start.value z) t
  have hd (t : ℝ) : ∀ q ∈ V, DifferentiableAt ℝ q.1 t := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact (hc t p hp).differentiableAt
  have hab : j.start ≠ j.finish := fun h =>
    (i4_outer_sector_start_lt_finish j hz).ne (congrArg (I4OuterRoot.value z) h)
  have H := i4_outer_sector_weighted_integral j hz V (hd 0) (hd 1) hi (fun t ht =>
    (i4_hasDerivAt_reciprocal_weighted_value (i4_outer_half_root_injective hz) hab
      (i4_outer_sector_chart_avoids j hz) v ht (hc t)).congr_deriv (hD t ht))
  simpa only [V, v, i4OuterSectorPolyCoeffs, i4ReciprocalWeightedLeft, List.map_map,
    Function.comp_def, mul_one, add_sub_cancel, mul_zero, add_zero] using H

end QED.ThreeLoopE

end
