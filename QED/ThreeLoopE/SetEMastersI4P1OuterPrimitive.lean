/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterCore
public import QED.ThreeLoopE.SetEMastersI4P2ScaleRatioSq

/-!
# Set (e), master I₄: primitives for the reciprocal coordinate

Signs of affine factors are fixed locally off their zeros. This lets the
scale-logarithm product primitive handle all reciprocal-coordinate sectors.
For a rational dilogarithm argument, its logarithmic derivative and the
logarithm of its complement give the primitive by integration by parts.
-/

@[expose] public section

open Set Real Filter Topology

namespace QED.ThreeLoopE

/-- A signed affine representative of the absolute logarithm. -/
noncomputable def i4OuterSign (a t : ℝ) : ℝ := if a < t then 1 else -1

/-- A primitive of a product of two absolute affine logarithms over a simple pole. -/
noncomputable def i4OuterLogProductPrim (a b e t : ℝ) : ℝ :=
  let ka := i4OuterSign a t
  let kb := i4OuterSign b t
  i4LogProductPolePrim (-ka * a) ka (-kb * b) kb e t

private theorem i4_outer_sign_eventually_eq {a t : ℝ} (h : t ≠ a) :
    ∀ᶠ u in 𝓝 t, i4OuterSign a u = i4OuterSign a t := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [Iio_mem_nhds h] with u hu
    simp [i4OuterSign, not_lt.mpr h.le, not_lt.mpr (mem_Iio.mp hu).le]
  · filter_upwards [Ioi_mem_nhds h] with u hu
    simp [i4OuterSign, h, mem_Ioi.mp hu]

private theorem i4_outer_positive_log {a t : ℝ} (h : t ≠ a) :
    let k := i4OuterSign a t
    0 < -k * a + k * t ∧ log (-k * a + k * t) = log (t - a) := by
  have he (k : ℝ) : -k * a + k * t = k * (t - a) := by ring
  dsimp only
  rw [he]
  rcases lt_or_gt_of_ne h with h | h
  · simp only [i4OuterSign, ite_eq_right (not_lt.mpr h.le), neg_one_mul, log_neg_eq_log, and_true]
    exact neg_pos.mpr (sub_neg.mpr h)
  · simp only [i4OuterSign, ite_eq_left h, one_mul, and_true]
    exact sub_pos.mpr h

theorem i4_hasDerivAt_outer_log_product {a b e t : ℝ}
    (ha : t ≠ a) (hb : t ≠ b) (he : t ≠ e) :
    HasDerivAt (i4OuterLogProductPrim a b e) (log (t - a) * log (t - b) / (t - e)) t := by
  obtain ⟨hA, eA⟩ := i4_outer_positive_log ha
  obtain ⟨hB, eB⟩ := i4_outer_positive_log hb
  have hd := i4_hasDerivAt_log_product_pole hA hB he
  rw [eA, eB] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [i4_outer_sign_eventually_eq ha, i4_outer_sign_eventually_eq hb] with u h₁ h₂
  unfold i4OuterLogProductPrim
  rw [h₁, h₂]

/-- The sum of the logarithmic derivatives of a list of affine factors. -/
noncomputable def i4OuterPoleSum (u : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (u.map fun q => q.1 / (t - q.2)).sum

/-- The logarithm of a constant times a product of powers of affine factors. -/
noncomputable def i4OuterLogSum (C : ℝ) (u : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  C + (u.map fun q => q.1 * log (t - q.2)).sum

/-- The single-logarithm primitive, valid for either sign of each affine factor. -/
noncomputable def i4OuterLogPolePrim (a e t : ℝ) : ℝ :=
  if a = e then log (t - e) ^ 2 / 2
  else log (e - a) * log (t - e) - i4RealDilog ((t - e) / (a - e))

theorem i4_hasDerivAt_outer_log_pole {a e t : ℝ} (ha : t ≠ a) (he : t ≠ e) :
    HasDerivAt (i4OuterLogPolePrim a e) (log (t - a) / (t - e)) t := by
  have he0 := sub_ne_zero.mpr he
  have ha0 := sub_ne_zero.mpr ha
  have hL := ((hasDerivAt_id' t).sub_const e).log he0
  by_cases hae : a = e
  · subst a
    refine (((hL.pow 2).div_const 2).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    · norm_num
      ring
    · simp [i4OuterLogPolePrim]
  · have hae0 := sub_ne_zero.mpr hae
    have hea0 := sub_ne_zero.mpr (Ne.symm hae)
    let R : ℝ → ℝ := fun s => (s - e) / (a - e)
    have hR : HasDerivAt R (1 / (a - e)) t := ((hasDerivAt_id' t).sub_const e).div_const _
    have hR0 : R t ≠ 0 := div_ne_zero he0 hae0
    have hRsub : 1 - R t = (t - a) / (e - a) := by
      unfold R
      field_simp
      ring
    have hR1 : R t ≠ 1 :=
      (sub_ne_zero.mp (hRsub ▸ div_ne_zero ha0 hea0)).symm
    have h := (hL.const_mul (log (e - a))).sub ((i4_hasDerivAt_real_dilog hR1 hR0).comp t hR)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · rw [hRsub, log_div ha0 hea0]
      dsimp only [R]
      field_simp
      ring
    · simp [i4OuterLogPolePrim, hae, R, Function.comp_def]

/-- A primitive of the complement-log factor times the logarithm of the outer pole. -/
noncomputable def i4OuterLogTimesPrim (C : ℝ) (v : List (ℝ × ℝ)) (e d t : ℝ) : ℝ :=
  C * i4OuterLogPolePrim e d t +
    (v.map fun b => b.1 * i4OuterLogProductPrim e b.2 d t).sum

private theorem i4_outer_log_times_prim {C e d t : ℝ} {v : List (ℝ × ℝ)}
    (he : t ≠ e) (hd : t ≠ d) (hv : ∀ q ∈ v, t ≠ q.2) :
    HasDerivAt (i4OuterLogTimesPrim C v e d)
      (log (t - e) * i4OuterLogSum C v t / (t - d)) t := by
  induction v with
  | nil =>
    have h := (i4_hasDerivAt_outer_log_pole he hd).const_mul C
    have e : i4OuterLogTimesPrim C [] e d = fun s => C * i4OuterLogPolePrim e d s := by
      funext s
      simp [i4OuterLogTimesPrim]
    rw [e]
    refine h.congr_deriv ?_
    simp only [i4OuterLogSum, List.map_nil, List.sum_nil, add_zero]
    ring
  | cons b v ih =>
    have h₁ := ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    have h₂ := (i4_hasDerivAt_outer_log_product he (hv b (by simp)) hd).const_mul b.1
    refine ((h₁.add h₂).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · simp only [i4OuterLogSum, List.map_cons, List.sum_cons]
      ring
    · simp only [i4OuterLogTimesPrim, List.map_cons, List.sum_cons, Pi.add_apply]
      ring

/-- The sum of primitives arising from all poles of the logarithmic derivative. -/
noncomputable def i4OuterDilogCorrection (C : ℝ) (u v : List (ℝ × ℝ)) (e t : ℝ) : ℝ :=
  (u.map fun d => d.1 * i4OuterLogTimesPrim C v e d.2 t).sum

private theorem i4_outer_dilog_correction_deriv {C e t : ℝ} {u v : List (ℝ × ℝ)}
    (he : t ≠ e) (hu : ∀ q ∈ u, t ≠ q.2) (hv : ∀ q ∈ v, t ≠ q.2) :
    HasDerivAt (i4OuterDilogCorrection C u v e)
      (log (t - e) * i4OuterLogSum C v t * i4OuterPoleSum u t) t := by
  induction u with
  | nil =>
    have e : i4OuterDilogCorrection C [] v e = fun _ => 0 := by
      funext s
      simp [i4OuterDilogCorrection]
    simpa only [e, i4OuterPoleSum, List.map_nil, List.sum_nil, mul_zero] using
      hasDerivAt_const t (0 : ℝ)
  | cons a u ih =>
    have h₁ := ih (fun q hq => hu q (List.mem_cons_of_mem _ hq))
    have h₂ := (i4_outer_log_times_prim (C := C) he (hu a (by simp)) hv).const_mul a.1
    refine ((h₁.add h₂).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · simp only [i4OuterPoleSum, List.map_cons, List.sum_cons]
      ring
    · simp only [i4OuterDilogCorrection, List.map_cons, List.sum_cons, Pi.add_apply]
      ring

/-- A primitive of the real dilogarithm of a factored argument over a simple pole. -/
noncomputable def i4OuterDilogPrim (R : ℝ → ℝ) (C : ℝ)
    (u v : List (ℝ × ℝ)) (e t : ℝ) : ℝ :=
  log (t - e) * i4RealDilog (R t) + i4OuterDilogCorrection C u v e t

theorem i4_hasDerivAt_outer_dilog_pole {R : ℝ → ℝ} {C e t : ℝ} {u v : List (ℝ × ℝ)}
    (hR : HasDerivAt R (R t * i4OuterPoleSum u t) t)
    (h0 : R t ≠ 0) (h1 : R t ≠ 1) (he : t ≠ e)
    (hu : ∀ q ∈ u, t ≠ q.2) (hv : ∀ q ∈ v, t ≠ q.2)
    (hL : log (1 - R t) = i4OuterLogSum C v t) :
    HasDerivAt (i4OuterDilogPrim R C u v e) (i4RealDilog (R t) / (t - e)) t := by
  have hd := (i4_hasDerivAt_real_dilog h1 h0).comp t hR
  have hlog := ((hasDerivAt_id' t).sub_const e).log (sub_ne_zero.mpr he)
  have hc := i4_outer_dilog_correction_deriv he hu hv (C := C)
  refine ((hlog.mul hd).add hc).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [hL, ← mul_assoc (-_ / _) (R t), div_mul_cancel₀ _ h0]
  ring

end QED.ThreeLoopE

end
