/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorPolyPrimitive

/-!
# Set (e), master I₄: primitives of the words of the sector density

A term of the sector density is a coefficient times `1`, `p` or a simple
pole in `p`, times a reciprocal word. Integration by parts along the word
gives a primitive with polynomial coefficients. The integration constants
are chosen to cancel the pole of each letter, so no new poles arise.
-/

@[expose] public section

open Set Real MeasureTheory Polynomial

namespace QED.ThreeLoopE

/-- Dependence of a density term on the outer variable. -/
inductive I4P2RayPart
  | one | lin | pole (e : I4OuterRoot)
  deriving DecidableEq

/-- Value of the dependence on the outer variable. -/
noncomputable def I4P2RayPart.value (z p : ℝ) : I4P2RayPart → ℝ
  | .one => 1
  | .lin => p
  | .pole e => (p - e.value z)⁻¹

/-- Primitive of `(a + b * p)` times a word. -/
noncomputable def i4P2RayLinPrim (z : ℝ) : ℝ → ℝ → List I4OuterRoot →
    List (Polynomial ℝ × List I4OuterRoot)
  | a, b, [] => [(C a * X + C (b / 2) * X ^ 2, [])]
  | a, b, e :: w =>
    ((X - C (e.value z)) * (C a + C (b / 2) * (X + C (e.value z))), e :: w) ::
      i4P2RayLinPrim z (-(a + b / 2 * e.value z)) (-(b / 2)) w

/-- Primitive of a coefficient times an outer part times a word. -/
noncomputable def i4P2RayPartPrim (z c : ℝ) (w : List I4OuterRoot) :
    I4P2RayPart → List (Polynomial ℝ × List I4OuterRoot)
  | .one => i4P2RayLinPrim z c 0 w
  | .lin => i4P2RayLinPrim z 0 c w
  | .pole e => [(C c, e :: w)]

/-- Terms of a sector density: outer part, coefficient, reciprocal word. -/
abbrev I4P2RayTerms := List (I4P2RayPart × ℝ × List I4OuterRoot)

/-- Value of a sector density at the chart point `t`. -/
noncomputable def I4P2RayTerms.value (j : I4ReciprocalSector) (z t : ℝ) (D : I4P2RayTerms) : ℝ :=
  (D.map fun q => q.2.1 *
    q.1.value z (j.start.value z + (j.finish.value z - j.start.value z) * t) *
      i4ReciprocalWord (I4OuterRoot.value z) j.start j.finish q.2.2 t).sum

/-- Primitive of a sector density. -/
noncomputable def I4P2RayTerms.prim (z : ℝ) (D : I4P2RayTerms) :
    List (Polynomial ℝ × List I4OuterRoot) :=
  D.flatMap fun q => i4P2RayPartPrim z q.2.1 q.2.2 q.1

/-- Integral of a word over its sector. -/
noncomputable def i4P2RayOneEnd (j : I4ReciprocalSector) (z : ℝ) : List I4OuterRoot → ℝ
  | [] => j.finish.value z - j.start.value z
  | e :: w => (j.finish.value z - e.value z) * i4OuterSectorGPL j (e :: w) z - i4P2RayOneEnd j z w

/-- Integral of the outer variable times a word over its sector. -/
noncomputable def i4P2RayLinEnd (j : I4ReciprocalSector) (z : ℝ) : List I4OuterRoot → ℝ
  | [] => (j.finish.value z ^ 2 - j.start.value z ^ 2) / 2
  | e :: w => ((j.finish.value z ^ 2 - e.value z ^ 2) * i4OuterSectorGPL j (e :: w) z -
      e.value z * i4P2RayOneEnd j z w - i4P2RayLinEnd j z w) / 2

/-- Integral of an outer part times a word over its sector. -/
noncomputable def I4P2RayPart.integral (j : I4ReciprocalSector) (z : ℝ) (w : List I4OuterRoot) :
    I4P2RayPart → ℝ
  | .one => i4P2RayOneEnd j z w
  | .lin => i4P2RayLinEnd j z w
  | .pole e => i4OuterSectorGPL j (e :: w) z

variable (j : I4ReciprocalSector) (z : ℝ)

private theorem i4_p2_ray_density_cons (q : Polynomial ℝ × List I4OuterRoot)
    (U : List (Polynomial ℝ × List I4OuterRoot)) (t : ℝ) :
    i4OuterSectorPolyDensity j z (q :: U) t =
      i4OuterSectorPolyDensity j z [q] t + i4OuterSectorPolyDensity j z U t := by
  simp only [i4OuterSectorPolyDensity, i4ReciprocalWeightedDerivative, i4OuterSectorPolyCoeffs,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    I4ReciprocalSum.value, List.map_append, List.sum_append]

private theorem i4_p2_ray_density_append (U V : List (Polynomial ℝ × List I4OuterRoot)) (t : ℝ) :
    i4OuterSectorPolyDensity j z (U ++ V) t =
      i4OuterSectorPolyDensity j z U t + i4OuterSectorPolyDensity j z V t := by
  simp only [i4OuterSectorPolyDensity, i4ReciprocalWeightedDerivative, i4OuterSectorPolyCoeffs,
    List.flatMap_append, I4ReciprocalSum.value, List.map_append, List.sum_append]

private theorem i4_p2_ray_density_nil (P : Polynomial ℝ) (t : ℝ) :
    i4OuterSectorPolyDensity j z [(P, [])] t = (j.finish.value z - j.start.value z) *
      P.derivative.eval (j.start.value z + (j.finish.value z - j.start.value z) * t) := by
  simp [i4OuterSectorPolyDensity, i4ReciprocalWeightedDerivative, i4OuterSectorPolyCoeffs,
    I4ReciprocalSum.value, i4ReciprocalWord, i4OuterWord]

variable {z}

private theorem i4_p2_ray_chart_mem (hz : z ∈ Ioo 0 (1 / 2)) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (e : I4OuterRoot) :
    j.start.value z + (j.finish.value z - j.start.value z) * t - e.value z ≠ 0 := by
  have hL := i4_outer_sector_start_lt_finish j hz
  intro h
  apply i4_outer_sector_root_avoids j hz e
  constructor <;> nlinarith [ht.1, ht.2]

private theorem i4_p2_ray_kernel (hz : z ∈ Ioo 0 (1 / 2)) (e : I4OuterRoot) (t : ℝ) :
    i4ReciprocalKernel (I4OuterRoot.value z) j.start j.finish e t =
      (j.finish.value z - j.start.value z) *
        (j.start.value z + (j.finish.value z - j.start.value z) * t - e.value z)⁻¹ := by
  have hL := (sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)).ne'
  have h : t - i4ReciprocalCoordinate (I4OuterRoot.value z) j.start j.finish e =
      (j.start.value z + (j.finish.value z - j.start.value z) * t - e.value z) /
        (j.finish.value z - j.start.value z) := by
    unfold i4ReciprocalCoordinate
    field_simp
    ring
  rw [i4ReciprocalKernel, h, inv_div, div_eq_mul_inv]

private theorem i4_p2_ray_density_word (hz : z ∈ Ioo 0 (1 / 2)) (P : Polynomial ℝ)
    (e : I4OuterRoot) (w : List I4OuterRoot) (t : ℝ) :
    let p := j.start.value z + (j.finish.value z - j.start.value z) * t
    let W := fun v => i4ReciprocalWord (I4OuterRoot.value z) j.start j.finish v t
    i4OuterSectorPolyDensity j z [(P, e :: w)] t = (j.finish.value z - j.start.value z) *
      (P.derivative.eval p * W (e :: w) + P.eval p * (p - e.value z)⁻¹ * W w) := by
  simp only [i4OuterSectorPolyDensity, i4ReciprocalWeightedDerivative, i4OuterSectorPolyCoeffs,
    I4ReciprocalSum.value, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.sum_cons, List.sum_nil, add_zero, i4_p2_ray_kernel j hz]
  ring

private theorem i4_p2_ray_lin_density (hz : z ∈ Ioo 0 (1 / 2)) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (a b : ℝ) (w : List I4OuterRoot) :
    let p := j.start.value z + (j.finish.value z - j.start.value z) * t
    i4OuterSectorPolyDensity j z (i4P2RayLinPrim z a b w) t =
      (j.finish.value z - j.start.value z) * ((a + b * p) *
        i4ReciprocalWord (I4OuterRoot.value z) j.start j.finish w t) := by
  induction w generalizing a b with
  | nil =>
    simp only [i4P2RayLinPrim, i4_p2_ray_density_nil, i4ReciprocalWord, i4OuterWord]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
      eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero, eval_one, Nat.cast_ofNat]
    norm_num
    ring_nf
    simp
  | cons e w ih =>
    have hp := i4_p2_ray_chart_mem j hz ht e
    simp only [i4P2RayLinPrim]
    rw [i4_p2_ray_density_cons, i4_p2_ray_density_word j hz, ih]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero, eval_one]
    field_simp
    ring

/-- The primitive has the given density along the chart. -/
theorem i4_p2_ray_prim_density (hz : z ∈ Ioo 0 (1 / 2)) (D : I4P2RayTerms) {t : ℝ}
    (ht : t ∈ Ioo 0 1) : i4OuterSectorPolyDensity j z (D.prim z) t =
      (j.finish.value z - j.start.value z) * D.value j z t := by
  induction D with
  | nil =>
    simp [I4P2RayTerms.prim, I4P2RayTerms.value, i4OuterSectorPolyDensity,
      i4ReciprocalWeightedDerivative, i4OuterSectorPolyCoeffs, I4ReciprocalSum.value]
  | cons q D ih =>
    obtain ⟨k, c, w⟩ := q
    change i4OuterSectorPolyDensity j z (i4P2RayPartPrim z c w k ++ I4P2RayTerms.prim z D) t = _
    rw [i4_p2_ray_density_append, ih]
    simp only [I4P2RayTerms.value, List.map_cons, List.sum_cons, mul_add]
    congr 1
    cases k with
    | one =>
      rw [i4P2RayPartPrim, i4_p2_ray_lin_density j hz ht]
      simp [I4P2RayPart.value]
    | lin =>
      rw [i4P2RayPartPrim, i4_p2_ray_lin_density j hz ht]
      simp [I4P2RayPart.value]
    | pole e =>
      rw [i4P2RayPartPrim, i4_p2_ray_density_word j hz]
      simp [I4P2RayPart.value]

private noncomputable def i4P2RayEnd (j : I4ReciprocalSector) (z : ℝ)
    (U : List (Polynomial ℝ × List I4OuterRoot)) : ℝ :=
  (U.map fun q => q.1.eval (j.finish.value z) * i4OuterSectorGPL j q.2 z).sum -
    (U.map fun q => if q.2 = [] then q.1.eval (j.start.value z) else 0).sum

private theorem i4_p2_ray_end_cons (P : Polynomial ℝ) (w : List I4OuterRoot)
    (U : List (Polynomial ℝ × List I4OuterRoot)) :
    i4P2RayEnd j z ((P, w) :: U) = P.eval (j.finish.value z) * i4OuterSectorGPL j w z -
      (if w = [] then P.eval (j.start.value z) else 0) + i4P2RayEnd j z U := by
  simp only [i4P2RayEnd, List.map_cons, List.sum_cons]
  ring

private theorem i4_p2_ray_lin_end (a b : ℝ) (w : List I4OuterRoot) :
    i4P2RayEnd j z (i4P2RayLinPrim z a b w) =
      a * i4P2RayOneEnd j z w + b * i4P2RayLinEnd j z w := by
  have h : i4P2RayEnd j z [] = 0 := by simp [i4P2RayEnd]
  induction w generalizing a b with
  | nil =>
    have h₁ : i4OuterSectorGPL j [] z = 1 := by
      simp [i4OuterSectorGPL, i4OuterMovingEndpoint, i4OuterWordTransport, i4OuterMovingWord,
        i4OuterWord]
    simp only [i4P2RayLinPrim, i4_p2_ray_end_cons, h, h₁, ite_true, i4P2RayOneEnd, i4P2RayLinEnd,
      eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  | cons e w ih =>
    simp only [i4P2RayLinPrim, i4_p2_ray_end_cons, ih, reduceCtorEq, ite_false, i4P2RayOneEnd,
      i4P2RayLinEnd, eval_add, eval_sub, eval_mul, eval_C, eval_X]
    ring

private theorem i4_p2_ray_prim_end (D : I4P2RayTerms) :
    i4P2RayEnd j z (D.prim z) = (D.map fun q => q.2.1 * q.1.integral j z q.2.2).sum := by
  induction D with
  | nil => simp [i4P2RayEnd, I4P2RayTerms.prim]
  | cons q D ih =>
    obtain ⟨k, c, w⟩ := q
    have ha (U V : List (Polynomial ℝ × List I4OuterRoot)) :
        i4P2RayEnd j z (U ++ V) = i4P2RayEnd j z U + i4P2RayEnd j z V := by
      simp only [i4P2RayEnd, List.map_append, List.sum_append]
      ring
    change i4P2RayEnd j z (i4P2RayPartPrim z c w k ++ I4P2RayTerms.prim z D) = _
    rw [ha, ih, List.map_cons, List.sum_cons]
    congr 1
    cases k with
    | one => simp [i4P2RayPartPrim, i4_p2_ray_lin_end, I4P2RayPart.integral]
    | lin => simp [i4P2RayPartPrim, i4_p2_ray_lin_end, I4P2RayPart.integral]
    | pole e =>
      rw [i4P2RayPartPrim, i4_p2_ray_end_cons]
      simp [i4P2RayEnd, I4P2RayPart.integral]

/-- **Integral of a sector density.** A density given by words integrates over its sector to
the combination of regularized endpoint words. -/
theorem i4_p2_ray_terms_integral (hz : z ∈ Ioo 0 (1 / 2)) (D : I4P2RayTerms) {f : ℝ → ℝ}
    (hi : IntervalIntegrable f volume (j.start.value z) (j.finish.value z))
    (hD : ∀ t ∈ Ioo (0 : ℝ) 1, D.value j z t =
      f (j.start.value z + (j.finish.value z - j.start.value z) * t)) :
    (∫ p in (j.start.value z)..(j.finish.value z), f p) =
      (D.map fun q => q.2.1 * q.1.integral j z q.2.2).sum :=
  (i4_outer_sector_poly_integral j hz (D.prim z) hi fun t ht => by
    rw [i4_p2_ray_prim_density j hz D ht, hD t ht]).trans (i4_p2_ray_prim_end j D)

end QED.ThreeLoopE

end
