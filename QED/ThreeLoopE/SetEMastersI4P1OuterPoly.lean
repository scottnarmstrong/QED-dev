/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterPrimitive

/-!
# Set (e), master I₄: polynomial terms in the reciprocal-coordinate primitives

The partial fractions of the linear coefficient have a polynomial part of
degree at most one. Integrating a logarithm product or dilogarithm against
that part uses integration by parts with a linear or quadratic primitive.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- The constant or linear monomial. -/
noncomputable def i4OuterPolyWeight (linear : Bool) (t : ℝ) : ℝ :=
  if linear then t else 1

/-- The primitive of the constant or linear monomial. -/
noncomputable def i4OuterPolyPrim (linear : Bool) (t : ℝ) : ℝ :=
  if linear then t ^ 2 / 2 else t

private theorem i4_deriv_outer_poly (linear : Bool) (t : ℝ) :
    HasDerivAt (i4OuterPolyPrim linear) (i4OuterPolyWeight linear t) t := by
  cases linear
  · exact hasDerivAt_id' t
  · have h := ((hasDerivAt_id' t).pow 2).div_const 2
    exact h.congr_deriv (by norm_num [i4OuterPolyWeight])

/-- An affine logarithm integrated against a constant or linear monomial. -/
noncomputable def i4OuterLogPolyPrim (linear : Bool) (a t : ℝ) : ℝ :=
  if linear then (t ^ 2 - a ^ 2) / 2 * log (t - a) - t ^ 2 / 4 - a * t / 2
  else (t - a) * log (t - a) - t

theorem i4_hasDerivAt_outer_log_poly {a t : ℝ} (linear : Bool) (ha : t ≠ a) :
    HasDerivAt (i4OuterLogPolyPrim linear a) (i4OuterPolyWeight linear t * log (t - a)) t := by
  have ha0 := sub_ne_zero.mpr ha
  have hL := ((hasDerivAt_id' t).sub_const a).log ha0
  cases linear
  · have h := (((hasDerivAt_id' t).sub_const a).mul hL).sub (hasDerivAt_id' t)
    refine h.congr_deriv ?_
    change 1 * log (t - a) + (t - a) * (1 / (t - a)) - 1 = 1 * log (t - a)
    field_simp
    ring
  · have h₂ := (hasDerivAt_id' t).pow 2
    have h := ((((h₂.sub_const (a ^ 2)).div_const 2).mul hL).sub
      (h₂.div_const 4)).sub (((hasDerivAt_id' t).const_mul a).div_const 2)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    change 2 * t / 2 * log (t - a) + ((t ^ 2 - a ^ 2) / 2) * (1 / (t - a)) -
      (2 * t) / 4 - a / 2 = t * log (t - a)
    field_simp
    ring

/-- A logarithm integrated against the primitive of a monomial divided by a pole. -/
noncomputable def i4OuterLogPolyOverPolePrim (linear : Bool) (a b t : ℝ) : ℝ :=
  if linear then
    (i4OuterLogPolyPrim true a t + b * i4OuterLogPolyPrim false a t +
      b ^ 2 * i4OuterLogPolePrim a b t) / 2
  else i4OuterLogPolyPrim false a t + b * i4OuterLogPolePrim a b t

private theorem i4_deriv_outer_log_poly_over_pole {a b t : ℝ} (linear : Bool)
    (ha : t ≠ a) (hb : t ≠ b) :
    HasDerivAt (i4OuterLogPolyOverPolePrim linear a b)
      (i4OuterPolyPrim linear t * (log (t - a) / (t - b))) t := by
  have h0 := i4_hasDerivAt_outer_log_poly false ha
  have h1 := i4_hasDerivAt_outer_log_poly true ha
  have h := i4_hasDerivAt_outer_log_pole ha hb
  have hb0 := sub_ne_zero.mpr hb
  cases linear
  · refine (h0.add (h.const_mul b)).congr_deriv ?_
    change 1 * log (t - a) + b * (log (t - a) / (t - b)) = t * (log (t - a) / (t - b))
    field_simp
    ring
  · refine (((h1.add (h0.const_mul b)).add (h.const_mul (b ^ 2))).div_const 2).congr_deriv ?_
    change (t * log (t - a) + b * (1 * log (t - a)) + b ^ 2 * (log (t - a) / (t - b))) / 2 =
      (t ^ 2 / 2) * (log (t - a) / (t - b))
    field_simp
    ring

/-- A product of affine logarithms integrated against a constant or linear monomial. -/
noncomputable def i4OuterLogProductPolyPrim (linear : Bool) (a b t : ℝ) : ℝ :=
  i4OuterPolyPrim linear t * log (t - a) * log (t - b) -
    i4OuterLogPolyOverPolePrim linear a b t - i4OuterLogPolyOverPolePrim linear b a t

theorem i4_hasDerivAt_outer_log_product_poly {a b t : ℝ} (linear : Bool)
    (ha : t ≠ a) (hb : t ≠ b) :
    HasDerivAt (i4OuterLogProductPolyPrim linear a b)
      (i4OuterPolyWeight linear t * log (t - a) * log (t - b)) t := by
  have h₁ := ((hasDerivAt_id' t).sub_const a).log (sub_ne_zero.mpr ha)
  have h₂ := ((hasDerivAt_id' t).sub_const b).log (sub_ne_zero.mpr hb)
  have h := (((i4_deriv_outer_poly linear t).mul h₁).mul h₂).sub
    (i4_deriv_outer_log_poly_over_pole linear ha hb) |>.sub
    (i4_deriv_outer_log_poly_over_pole linear hb ha)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

/-- The polynomial primitive divided by a simple pole, integrated once more. -/
noncomputable def i4OuterPolyOverPolePrim (linear : Bool) (e t : ℝ) : ℝ :=
  if linear then (t ^ 2 / 2 + e * t + e ^ 2 * log (t - e)) / 2
  else t + e * log (t - e)

private theorem i4_deriv_outer_poly_over_pole {e t : ℝ} (linear : Bool) (he : t ≠ e) :
    HasDerivAt (i4OuterPolyOverPolePrim linear e) (i4OuterPolyPrim linear t / (t - e)) t := by
  have h₀ := hasDerivAt_id' t
  have he0 := sub_ne_zero.mpr he
  have hL := (h₀.sub_const e).log he0
  cases linear
  · refine (h₀.add (hL.const_mul e)).congr_deriv ?_
    change 1 + e * (1 / (t - e)) = t / (t - e)
    field_simp
    ring
  · have h := (((h₀.pow 2).div_const 2).add (h₀.const_mul e)).add (hL.const_mul (e ^ 2))
    refine (h.div_const 2).congr_deriv ?_
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one]
    change (2 * t / 2 + e + e ^ 2 * (1 / (t - e))) / 2 = (t ^ 2 / 2) / (t - e)
    field_simp
    ring

/-- Integrate a complement-log factor times the polynomial primitive over a pole. -/
noncomputable def i4OuterLogSumPolyPrim (linear : Bool) (C : ℝ)
    (v : List (ℝ × ℝ)) (e t : ℝ) : ℝ :=
  C * i4OuterPolyOverPolePrim linear e t +
    (v.map fun b => b.1 * i4OuterLogPolyOverPolePrim linear b.2 e t).sum

private theorem i4_deriv_outer_log_sum_poly {linear : Bool} {C e t : ℝ} {v : List (ℝ × ℝ)}
    (he : t ≠ e) (hv : ∀ b ∈ v, t ≠ b.2) :
    HasDerivAt (i4OuterLogSumPolyPrim linear C v e)
      (i4OuterPolyPrim linear t * i4OuterLogSum C v t / (t - e)) t := by
  induction v with
  | nil =>
    have h := (i4_deriv_outer_poly_over_pole linear he).const_mul C
    have e₀ : i4OuterLogSumPolyPrim linear C [] e = fun x =>
        C * i4OuterPolyOverPolePrim linear e x := by
      funext s
      simp [i4OuterLogSumPolyPrim]
    rw [e₀]
    refine h.congr_deriv ?_
    simp only [i4OuterLogSum, List.map_nil, List.sum_nil, add_zero]
    ring
  | cons b v ih =>
    have h₁ := ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    have h₂ := (i4_deriv_outer_log_poly_over_pole linear (hv b (by simp)) he).const_mul b.1
    refine ((h₁.add h₂).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    · simp only [i4OuterLogSum, List.map_cons, List.sum_cons]
      ring
    · simp only [i4OuterLogSumPolyPrim, Pi.add_apply, List.map_cons, List.sum_cons]
      ring

/-- Sum of the polynomial correction primitives over all poles of the dilogarithm argument. -/
noncomputable def i4OuterDilogPolyCorr (linear : Bool) (C : ℝ)
    (u v : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (u.map fun q => q.1 * i4OuterLogSumPolyPrim linear C v q.2 t).sum

private theorem i4_deriv_outer_dilog_poly_corr {linear : Bool} {C t : ℝ}
    {u v : List (ℝ × ℝ)} (hu : ∀ b ∈ u, t ≠ b.2) (hv : ∀ b ∈ v, t ≠ b.2) :
    HasDerivAt (i4OuterDilogPolyCorr linear C u v)
      (i4OuterPolyPrim linear t * i4OuterLogSum C v t * i4OuterPoleSum u t) t := by
  induction u with
  | nil =>
    have e : i4OuterDilogPolyCorr linear C [] v = fun _ => 0 := by
      funext s
      simp [i4OuterDilogPolyCorr]
    simpa only [e, i4OuterPoleSum, List.map_nil, List.sum_nil, mul_zero] using
      hasDerivAt_const t (0 : ℝ)
  | cons a u ih =>
    have h₁ := ih (fun q hq => hu q (List.mem_cons_of_mem _ hq))
    have hh := i4_deriv_outer_log_sum_poly (linear := linear) (C := C) (hu a (by simp)) hv
    have h₂ := hh.const_mul a.1
    refine ((h₁.add h₂).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    · simp only [i4OuterPoleSum, List.map_cons, List.sum_cons]
      ring
    · simp only [i4OuterDilogPolyCorr, Pi.add_apply, List.map_cons, List.sum_cons]
      ring

/-- A dilogarithm integrated against a constant or linear monomial. -/
noncomputable def i4OuterDilogPolyPrim (linear : Bool) (R : ℝ → ℝ) (C : ℝ)
    (u v : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  i4OuterPolyPrim linear t * i4RealDilog (R t) + i4OuterDilogPolyCorr linear C u v t

theorem i4_hasDerivAt_outer_dilog_poly {linear : Bool} {R : ℝ → ℝ} {C t : ℝ}
    {u v : List (ℝ × ℝ)} (hR : HasDerivAt R (R t * i4OuterPoleSum u t) t)
    (h0 : R t ≠ 0) (h1 : R t ≠ 1) (hu : ∀ q ∈ u, t ≠ q.2) (hv : ∀ q ∈ v, t ≠ q.2)
    (hL : log (1 - R t) = i4OuterLogSum C v t) :
    HasDerivAt (i4OuterDilogPolyPrim linear R C u v)
      (i4OuterPolyWeight linear t * i4RealDilog (R t)) t := by
  have h := (i4_hasDerivAt_real_dilog h1 h0).comp t hR
  have h₂ := i4_deriv_outer_dilog_poly_corr (linear := linear) (C := C) hu hv
  refine (((i4_deriv_outer_poly linear t).mul h).add h₂).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [hL, ← mul_assoc (-_ / _) (R t), div_mul_cancel₀ _ h0]
  ring

end QED.ThreeLoopE

end
