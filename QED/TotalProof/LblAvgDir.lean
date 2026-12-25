/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblAvgDisc
public import QED.TotalProof.LblMaster
import QED.TotalProof.LblAvgFeynman

/-!
# The direction averages of the electron denominators

For lengths `Q₁, Q₂ > 0`, cosine `t` with `|t| < 1` and mass `m > 0`, let `u`, `v` be the components
of the two momenta along the axis (`axisU`, `axisV`, functions on the unit disc) and
`D₁ = Q₁² + 2 i m u`, `D₂ = Q₂² - 2 i m v`. The average over the direction of the axis is `dirAvg`.

Three averages need an integration:

* `dirAvg_inv_den₁`: `⟨1/D₁⟩ = (σ₁ - 1)/(2 m²)`, and `dirAvg_inv_den₂`;
* `dirAvg_axisV_div_den₁`: `⟨v/D₁⟩ = (w/Q₁²) ⟨u/D₁⟩` with `w = Q₁ Q₂ t`, and
  `dirAvg_axisU_div_den₂`;
* `dirAvg_inv_den_mul`: `⟨1/(D₁ D₂)⟩ = X/m²` with `X = angleTerm`.

All averages of `uᵃ vᵇ/(D₁ D₂)` with `a + b ≤ 2` follow by algebra.
-/

@[expose] public section

open MeasureTheory Set Complex

namespace QED.TotalProof.Lbl

/-- The component of the first momentum along the axis. -/
def axisU (Q₁ : ℝ) (p : ℝ × ℝ) : ℝ := Q₁ * p.1

/-- The component of the second momentum along the axis. -/
noncomputable def axisV (Q₂ t : ℝ) (p : ℝ × ℝ) : ℝ := Q₂ * (t * p.1 + √(1 - t ^ 2) * p.2)

/-- The electron denominator `D₁ = Q₁² + 2 i m u`. -/
noncomputable def den₁ (Q₁ m : ℝ) (p : ℝ × ℝ) : ℂ := (Q₁ : ℂ) ^ 2 + 2 * I * m * axisU Q₁ p

/-- The electron denominator `D₂ = Q₂² - 2 i m v`. -/
noncomputable def den₂ (Q₂ t m : ℝ) (p : ℝ × ℝ) : ℂ := (Q₂ : ℂ) ^ 2 - 2 * I * m * axisV Q₂ t p

/-- The value `(σ - 1)/(2 m²)` of the average of one inverse denominator. -/
noncomputable def avgOne (Q m : ℝ) : ℝ := (root Q m - 1) / (2 * m ^ 2)

/-- The value `X/m²` of the average of the product of the inverse denominators. -/
noncomputable def avgTwo (Q₁ Q₂ t m : ℝ) : ℝ := angleTerm Q₁ Q₂ t m / m ^ 2

/-- The last two entries of `pairRef` are the components along the axis. -/
theorem pairRef_eq (Q₁ Q₂ t : ℝ) (p : ℝ × ℝ) :
    pairRef (Q₁, Q₂, t) p = (Q₁ ^ 2, Q₂ ^ 2, Q₁ * Q₂ * t, axisU Q₁ p, axisV Q₂ t p) := rfl

/-- The reduction `integral_pairInv` with the normalized average, weight `8 π³ √(1-t²) Q₁³ Q₂³`. -/
theorem integral_pairInv_dirAvg {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ} (hG : StronglyMeasurable G)
    (hint : Integrable (fun k => G (pairInv k))) :
    ∫ k, G (pairInv k) = ∫ q in domain,
      ((8 * Real.pi ^ 3 * weight q.1 q.2.1 q.2.2 : ℝ) : ℂ) *
        dirAvg (fun p => G (pairRef q p)) := by
  rw [integral_pairInv hG hint]
  congr 1
  funext q
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [dirAvg, Complex.real_smul]
  push_cast
  field_simp

@[fun_prop] theorem continuous_axisU (Q₁ : ℝ) : Continuous (axisU Q₁) := by unfold axisU; fun_prop

@[fun_prop] theorem continuous_axisV (Q₂ t : ℝ) : Continuous (axisV Q₂ t) := by
  unfold axisV; fun_prop

@[fun_prop] theorem continuous_den₁ (Q₁ m : ℝ) : Continuous (den₁ Q₁ m) := by
  unfold den₁; fun_prop

@[fun_prop] theorem continuous_den₂ (Q₂ t m : ℝ) : Continuous (den₂ Q₂ t m) := by
  unfold den₂; fun_prop

theorem den₁_re (Q₁ m : ℝ) (p : ℝ × ℝ) : (den₁ Q₁ m p).re = Q₁ ^ 2 := by
  simp [den₁, ← ofReal_pow]

theorem den₂_re (Q₂ t m : ℝ) (p : ℝ × ℝ) : (den₂ Q₂ t m p).re = Q₂ ^ 2 := by
  simp [den₂, ← ofReal_pow]

variable {Q₁ Q₂ t m : ℝ}

theorem den₁_ne_zero (h1 : 0 < Q₁) (m : ℝ) (p : ℝ × ℝ) : den₁ Q₁ m p ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [den₁_re, zero_re] at this
  exact (pow_pos h1 2).ne' this

theorem den₂_ne_zero (h2 : 0 < Q₂) (t m : ℝ) (p : ℝ × ℝ) : den₂ Q₂ t m p ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [den₂_re, zero_re] at this
  exact (pow_pos h2 2).ne' this

/-! ### The averages that need an integration -/

private theorem continuous_cmul (c : ℂ) {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    Continuous fun p => c * f p := by fun_prop

private theorem one_sub_sq_pos (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - t ^ 2 := by
  nlinarith [ht.1, ht.2]

private theorem avgOne_eq {Q : ℝ} (hQ : 0 < Q) (hm : 0 < m) {c : ℝ}
    (hc : c = 4 * m ^ 2 * Q ^ 2) : 2 / (Q ^ 2 + √((Q ^ 2) ^ 2 + c)) = avgOne Q m := by
  have hr : 0 < root Q m := zero_lt_one.trans (one_lt_root hQ hm)
  have h2 : Q ^ 2 * root Q m ^ 2 = Q ^ 2 + 4 * m ^ 2 := by rw [← mul_pow, sq_root hQ]
  have h : √((Q ^ 2) ^ 2 + c) = Q ^ 2 * root Q m := by
    rw [Real.sqrt_eq_iff_eq_sq (by rw [hc]; positivity) (by positivity), hc]
    linear_combination (-(Q ^ 2)) * h2
  rw [h, avgOne, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -h2

/-- `⟨1/D₁⟩ = (σ₁ - 1)/(2 m²)`. -/
theorem dirAvg_inv_den₁ (h1 : 0 < Q₁) (hm : 0 < m) :
    dirAvg (fun p => 1 / den₁ Q₁ m p) = (avgOne Q₁ m : ℂ) := by
  have h := dirAvg_inv (A := Q₁ ^ 2) (α := 2 * m * Q₁) (β := 0) (by positivity) (by positivity)
  rw [avgOne_eq h1 hm (by ring)] at h
  rw [← h]
  congr 1
  funext p
  rw [den₁, axisU]
  congr 1
  push_cast
  ring

/-- `⟨1/D₂⟩ = (σ₂ - 1)/(2 m²)`. -/
theorem dirAvg_inv_den₂ (h2 : 0 < Q₂) (ht : t ∈ Ioo (-1 : ℝ) 1) (hm : 0 < m) :
    dirAvg (fun p => 1 / den₂ Q₂ t m p) = (avgOne Q₂ m : ℂ) := by
  have hs := Real.sq_sqrt (one_sub_sq_pos ht).le
  have e : (-(2 * m * Q₂ * t)) ^ 2 + (-(2 * m * Q₂ * √(1 - t ^ 2))) ^ 2 = 4 * m ^ 2 * Q₂ ^ 2 := by
    linear_combination 4 * m ^ 2 * Q₂ ^ 2 * hs
  have h := dirAvg_inv (A := Q₂ ^ 2) (α := -(2 * m * Q₂ * t))
    (β := -(2 * m * Q₂ * √(1 - t ^ 2))) (by positivity) (by rw [e]; positivity)
  rw [avgOne_eq h2 hm e] at h
  rw [← h]
  congr 1
  funext p
  rw [den₂, axisV]
  congr 1
  push_cast
  ring

/-- The average of an odd function of the second component. -/
private theorem dirAvg_snd_mul (f : ℝ → ℂ) : dirAvg (fun p => (p.2 : ℂ) * f p.1) = 0 := by
  have h := dirAvg_reflect (fun p => (p.2 : ℂ) * f p.1) (t := 1) (s := 0) (by norm_num)
  have h' : dirAvg (fun p => (-1 : ℂ) * ((p.2 : ℂ) * f p.1)) =
      dirAvg (fun p => (p.2 : ℂ) * f p.1) := by
    rw [← h]
    congr 1
    funext p
    simp
  rw [dirAvg_const_mul] at h'
  linear_combination (-1 / 2 : ℂ) * h'

/-- `⟨v/D₁⟩ = (w/Q₁²) ⟨u/D₁⟩` with `w = Q₁ Q₂ t`. -/
theorem dirAvg_axisV_div_den₁ (h1 : 0 < Q₁) (Q₂ t m : ℝ) :
    dirAvg (fun p => (axisV Q₂ t p : ℂ) / den₁ Q₁ m p) =
      ((Q₁ * Q₂ * t / Q₁ ^ 2 : ℝ) : ℂ) * dirAvg (fun p => (axisU Q₁ p : ℂ) / den₁ Q₁ m p) := by
  have hq : (Q₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
  have e (p : ℝ × ℝ) : (axisV Q₂ t p : ℂ) / den₁ Q₁ m p =
      ((Q₁ * Q₂ * t / Q₁ ^ 2 : ℝ) : ℂ) * ((axisU Q₁ p : ℂ) / den₁ Q₁ m p) +
        ((Q₂ * √(1 - t ^ 2) : ℝ) : ℂ) * ((p.2 : ℂ) * (1 / den₁ Q₁ m (p.1, 0))) := by
    have hd : den₁ Q₁ m (p.1, 0) = den₁ Q₁ m p := rfl
    have := den₁_ne_zero h1 m p
    rw [hd, axisV, axisU]
    push_cast
    field_simp
  have c1 : Continuous fun p => (axisU Q₁ p : ℂ) / den₁ Q₁ m p :=
    Continuous.div (by fun_prop) (by fun_prop) (den₁_ne_zero h1 m)
  have c2 : Continuous fun p : ℝ × ℝ => (p.2 : ℂ) * (1 / den₁ Q₁ m (p.1, 0)) :=
    Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
      fun p => den₁_ne_zero h1 m _)
  simp only [e]
  rw [dirAvg_add (continuous_cmul _ c1) (continuous_cmul _ c2), dirAvg_const_mul,
    dirAvg_const_mul, dirAvg_snd_mul (fun x => 1 / den₁ Q₁ m (x, 0)), mul_zero, add_zero]

/-- `⟨u/D₂⟩ = (w/Q₂²) ⟨v/D₂⟩` with `w = Q₁ Q₂ t`. -/
theorem dirAvg_axisU_div_den₂ (h2 : 0 < Q₂) (ht : t ∈ Ioo (-1 : ℝ) 1) (Q₁ m : ℝ) :
    dirAvg (fun p => (axisU Q₁ p : ℂ) / den₂ Q₂ t m p) =
      ((Q₁ * Q₂ * t / Q₂ ^ 2 : ℝ) : ℂ) * dirAvg (fun p => (axisV Q₂ t p : ℂ) / den₂ Q₂ t m p) := by
  have hs := Real.sq_sqrt (one_sub_sq_pos ht).le
  have hts : t ^ 2 + √(1 - t ^ 2) ^ 2 = 1 := by linarith
  -- the reflection exchanges the first axis and the direction of the second momentum
  have r1 (p : ℝ × ℝ) : axisU Q₁ (t * p.1 + √(1 - t ^ 2) * p.2, √(1 - t ^ 2) * p.1 - t * p.2) =
      axisV Q₁ t p := rfl
  have r2 (p : ℝ × ℝ) : axisV Q₂ t (t * p.1 + √(1 - t ^ 2) * p.2, √(1 - t ^ 2) * p.1 - t * p.2) =
      axisU Q₂ p := by
    simp only [axisU, axisV]
    linear_combination Q₂ * p.1 * hts
  have r3 (p : ℝ × ℝ) : den₂ Q₂ t m
      (t * p.1 + √(1 - t ^ 2) * p.2, √(1 - t ^ 2) * p.1 - t * p.2) = den₁ Q₂ (-m) p := by
    rw [den₂, r2, den₁]
    push_cast
    ring
  rw [← dirAvg_reflect (fun p => (axisU Q₁ p : ℂ) / den₂ Q₂ t m p) hts,
    ← dirAvg_reflect (fun p => (axisV Q₂ t p : ℂ) / den₂ Q₂ t m p) hts]
  simp only [r1, r2, r3]
  rw [dirAvg_axisV_div_den₁ h2 Q₁ t (-m), mul_comm Q₂ Q₁]

/-- The average of the squared Feynman denominator. -/
private theorem dirAvg_feynman (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t ∈ Ioo (-1 : ℝ) 1) (hm : 0 < m)
    {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    dirAvg (fun p => 1 / ((l : ℂ) * den₁ Q₁ m p + (1 - l) * den₂ Q₂ t m p) ^ 2) =
      ((2 * (1 / (√(feynR Q₁ Q₂ t m l) * (feynA Q₁ Q₂ l + √(feynR Q₁ Q₂ t m l)))) : ℝ) : ℂ) := by
  have ht' := one_sub_sq_pos ht
  have hs := Real.sq_sqrt ht'.le
  have e : (2 * m * (l * Q₁ - (1 - l) * Q₂ * t)) ^ 2 +
      (-(2 * m * (1 - l) * Q₂ * √(1 - t ^ 2))) ^ 2 =
        4 * m ^ 2 * (l ^ 2 * Q₁ ^ 2 - 2 * l * (1 - l) * (Q₁ * Q₂ * t) + (1 - l) ^ 2 * Q₂ ^ 2) := by
    linear_combination 4 * m ^ 2 * (1 - l) ^ 2 * Q₂ ^ 2 * hs
  have hpos : 0 < l ^ 2 * Q₁ ^ 2 - 2 * l * (1 - l) * (Q₁ * Q₂ * t) + (1 - l) ^ 2 * Q₂ ^ 2 := by
    have e' : l ^ 2 * Q₁ ^ 2 - 2 * l * (1 - l) * (Q₁ * Q₂ * t) + (1 - l) ^ 2 * Q₂ ^ 2 =
        (l * Q₁ * t - (1 - l) * Q₂) ^ 2 + (l * Q₁) ^ 2 * (1 - t ^ 2) := by ring
    rw [e']
    rcases hl.1.eq_or_lt with h | h
    · rw [← h]; simpa using pow_pos h2 2
    · positivity
  have h := dirAvg_inv_sq (A := feynA Q₁ Q₂ l) (α := 2 * m * (l * Q₁ - (1 - l) * Q₂ * t))
    (β := -(2 * m * (1 - l) * Q₂ * √(1 - t ^ 2))) (feynA_pos h1 h2 hl) (by rw [e]; positivity)
  rw [e] at h
  rw [mul_one_div]
  refine Eq.trans ?_ h
  congr 1
  funext p
  rw [den₁, den₂, axisU, axisV, feynA]
  congr 2
  push_cast
  ring

/-- `⟨1/(D₁ D₂)⟩ = X/m²`. -/
theorem dirAvg_inv_den_mul (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t ∈ Ioo (-1 : ℝ) 1) (hm : 0 < m) :
    dirAvg (fun p => 1 / (den₁ Q₁ m p * den₂ Q₂ t m p)) = (avgTwo Q₁ Q₂ t m : ℂ) := by
  let F : ℝ × ℝ → ℝ → ℂ := fun p l =>
    1 / ((l : ℂ) * den₁ Q₁ m p + (1 - l) * den₂ Q₂ t m p) ^ 2
  have hre (p : ℝ × ℝ) : 0 < (den₁ Q₁ m p).re := by rw [den₁_re]; positivity
  have hre' (p : ℝ × ℝ) : 0 < (den₂ Q₂ t m p).re := by rw [den₂_re]; positivity
  have hF (p : ℝ × ℝ) : 1 / (den₁ Q₁ m p * den₂ Q₂ t m p) = ∫ l in Ioc (0 : ℝ) 1, F p l := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_feynman (hre p) (hre' p)]
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict disc).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hc : ContinuousOn (Function.uncurry F)
        ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) := by
      refine continuousOn_const.div (Continuous.continuousOn (by fun_prop)) fun q hq => ?_
      exact pow_ne_zero 2 (feynman_ne_zero (hre q.1) (hre' q.1) hq.2)
    refine (hc.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod
      isCompact_Icc)).mono_set (prod_mono (fun p hp => ?_) Ioc_subset_Icc_self)
    have h : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
    exact ⟨abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg p.2])),
      abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg p.1]))⟩
  have hsw : dirAvg (fun p => 1 / (den₁ Q₁ m p * den₂ Q₂ t m p)) =
      ∫ l in Ioc (0 : ℝ) 1, dirAvg (fun p => F p l) := by
    simp only [dirAvg, hF]
    rw [integral_integral_swap hint, integral_const_mul]
  have hval : ∫ l in Ioc (0 : ℝ) 1, dirAvg (fun p => F p l) = ∫ l in Ioc (0 : ℝ) 1,
      ((2 * (1 / (√(feynR Q₁ Q₂ t m l) * (feynA Q₁ Q₂ l + √(feynR Q₁ Q₂ t m l)))) : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioc fun l hl =>
      dirAvg_feynman h1 h2 ht hm (Ioc_subset_Icc_self hl)
  rw [hsw, hval, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, integral_feynR h1 h2 ht hm, avgTwo]
  congr 1
  field_simp

/-! ### Consequences -/

/-- `i m ⟨u/D₁⟩ = (1 - Q₁² A)/2`, `A = ⟨1/D₁⟩`. -/
theorem dirAvg_axisU_div_den₁ (h1 : 0 < Q₁) (hm : 0 < m) :
    I * m * dirAvg (fun p => (axisU Q₁ p : ℂ) / den₁ Q₁ m p) =
      (((1 - Q₁ ^ 2 * avgOne Q₁ m) / 2 : ℝ) : ℂ) := by
  have c : Continuous fun p => 1 / den₁ Q₁ m p :=
    Continuous.div (by fun_prop) (by fun_prop) (den₁_ne_zero h1 m)
  have e (p : ℝ × ℝ) : I * m * ((axisU Q₁ p : ℂ) / den₁ Q₁ m p) =
      1 / 2 * (1 - (Q₁ : ℂ) ^ 2 * (1 / den₁ Q₁ m p)) := by
    have h := den₁_ne_zero h1 m p
    field_simp
    rw [den₁]
    ring
  rw [← dirAvg_const_mul]
  simp only [e]
  rw [dirAvg_const_mul, dirAvg_sub continuous_const (continuous_cmul _ c), dirAvg_const_mul,
    dirAvg_one, dirAvg_inv_den₁ h1 hm]
  push_cast
  ring

/-- `i m ⟨v/D₂⟩ = -(1 - Q₂² B)/2`, `B = ⟨1/D₂⟩`. -/
theorem dirAvg_axisV_div_den₂ (h2 : 0 < Q₂) (ht : t ∈ Ioo (-1 : ℝ) 1) (hm : 0 < m) :
    I * m * dirAvg (fun p => (axisV Q₂ t p : ℂ) / den₂ Q₂ t m p) =
      ((-(1 - Q₂ ^ 2 * avgOne Q₂ m) / 2 : ℝ) : ℂ) := by
  have c : Continuous fun p => 1 / den₂ Q₂ t m p :=
    Continuous.div (by fun_prop) (by fun_prop) (den₂_ne_zero h2 t m)
  have e (p : ℝ × ℝ) : I * m * ((axisV Q₂ t p : ℂ) / den₂ Q₂ t m p) =
      -1 / 2 * (1 - (Q₂ : ℂ) ^ 2 * (1 / den₂ Q₂ t m p)) := by
    have h := den₂_ne_zero h2 t m p
    field_simp
    rw [den₂]
    ring
  rw [← dirAvg_const_mul]
  simp only [e]
  rw [dirAvg_const_mul, dirAvg_sub continuous_const (continuous_cmul _ c), dirAvg_const_mul,
    dirAvg_one, dirAvg_inv_den₂ h2 ht hm]
  push_cast
  ring

/-- `i m ⟨v/D₁⟩ = (w/Q₁²) (1 - Q₁² A)/2`. -/
theorem dirAvg_axisV_div_den₁' (h1 : 0 < Q₁) (hm : 0 < m) (Q₂ t : ℝ) :
    I * m * dirAvg (fun p => (axisV Q₂ t p : ℂ) / den₁ Q₁ m p) =
      ((Q₁ * Q₂ * t / Q₁ ^ 2 * ((1 - Q₁ ^ 2 * avgOne Q₁ m) / 2) : ℝ) : ℂ) := by
  rw [dirAvg_axisV_div_den₁ h1, mul_left_comm, dirAvg_axisU_div_den₁ h1 hm, ← ofReal_mul]

/-- `i m ⟨u/D₂⟩ = -(w/Q₂²) (1 - Q₂² B)/2`. -/
theorem dirAvg_axisU_div_den₂' (h2 : 0 < Q₂) (ht : t ∈ Ioo (-1 : ℝ) 1) (hm : 0 < m) (Q₁ : ℝ) :
    I * m * dirAvg (fun p => (axisU Q₁ p : ℂ) / den₂ Q₂ t m p) =
      ((-(Q₁ * Q₂ * t / Q₂ ^ 2) * ((1 - Q₂ ^ 2 * avgOne Q₂ m) / 2) : ℝ) : ℂ) := by
  rw [dirAvg_axisU_div_den₂ h2 ht, mul_left_comm, dirAvg_axisV_div_den₂ h2 ht hm, ← ofReal_mul]
  congr 1
  ring

section Product

variable (h1 : 0 < Q₁) (h2 : 0 < Q₂)
include h1 h2

private theorem continuous_div_den_mul (t m : ℝ) {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    Continuous fun p => f p / (den₁ Q₁ m p * den₂ Q₂ t m p) :=
  hf.div (by fun_prop) fun p => mul_ne_zero (den₁_ne_zero h1 m p) (den₂_ne_zero h2 t m p)

/-- A factor `u` in the numerator: `2 i m u = D₁ - Q₁²`. -/
theorem dirAvg_mul_axisU (t m : ℝ) {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    I * m * dirAvg (fun p => axisU Q₁ p * f p / (den₁ Q₁ m p * den₂ Q₂ t m p)) =
      1 / 2 * (dirAvg (fun p => f p / den₂ Q₂ t m p) -
        (Q₁ : ℂ) ^ 2 * dirAvg (fun p => f p / (den₁ Q₁ m p * den₂ Q₂ t m p))) := by
  have c1 : Continuous fun p => f p / den₂ Q₂ t m p := hf.div (by fun_prop) (den₂_ne_zero h2 t m)
  rw [← dirAvg_const_mul, ← dirAvg_const_mul ((Q₁ : ℂ) ^ 2),
    ← dirAvg_sub c1 (continuous_cmul _ (continuous_div_den_mul h1 h2 t m hf)),
    ← dirAvg_const_mul]
  congr 1
  funext p
  have a := den₁_ne_zero h1 m p
  have b := den₂_ne_zero h2 t m p
  have e : 2 * (I * m * axisU Q₁ p) = den₁ Q₁ m p - (Q₁ : ℂ) ^ 2 := by rw [den₁]; ring
  field_simp
  linear_combination f p * e

/-- A factor `v` in the numerator: `2 i m v = Q₂² - D₂`. -/
theorem dirAvg_mul_axisV (t m : ℝ) {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    I * m * dirAvg (fun p => axisV Q₂ t p * f p / (den₁ Q₁ m p * den₂ Q₂ t m p)) =
      1 / 2 * ((Q₂ : ℂ) ^ 2 * dirAvg (fun p => f p / (den₁ Q₁ m p * den₂ Q₂ t m p)) -
        dirAvg (fun p => f p / den₁ Q₁ m p)) := by
  have c1 : Continuous fun p => f p / den₁ Q₁ m p := hf.div (by fun_prop) (den₁_ne_zero h1 m)
  rw [← dirAvg_const_mul, ← dirAvg_const_mul ((Q₂ : ℂ) ^ 2),
    ← dirAvg_sub (continuous_cmul _ (continuous_div_den_mul h1 h2 t m hf)) c1,
    ← dirAvg_const_mul]
  congr 1
  funext p
  have a := den₁_ne_zero h1 m p
  have b := den₂_ne_zero h2 t m p
  have e : 2 * (I * m * axisV Q₂ t p) = (Q₂ : ℂ) ^ 2 - den₂ Q₂ t m p := by rw [den₂]; ring
  field_simp
  linear_combination f p * e

variable (ht : t ∈ Ioo (-1 : ℝ) 1) (hm : 0 < m)
include ht hm

/-- `i m ⟨u/(D₁ D₂)⟩ = (B - Q₁² C)/2`. -/
theorem dirAvg_axisU_div_den_mul :
    I * m * dirAvg (fun p => (axisU Q₁ p : ℂ) / (den₁ Q₁ m p * den₂ Q₂ t m p)) =
      (((avgOne Q₂ m - Q₁ ^ 2 * avgTwo Q₁ Q₂ t m) / 2 : ℝ) : ℂ) := by
  have h := dirAvg_mul_axisU h1 h2 t m (f := fun _ => 1) continuous_const
  simp only [mul_one] at h
  rw [h, dirAvg_inv_den₂ h2 ht hm, dirAvg_inv_den_mul h1 h2 ht hm]
  push_cast
  ring

/-- `i m ⟨v/(D₁ D₂)⟩ = (Q₂² C - A)/2`. -/
theorem dirAvg_axisV_div_den_mul :
    I * m * dirAvg (fun p => (axisV Q₂ t p : ℂ) / (den₁ Q₁ m p * den₂ Q₂ t m p)) =
      (((Q₂ ^ 2 * avgTwo Q₁ Q₂ t m - avgOne Q₁ m) / 2 : ℝ) : ℂ) := by
  have h := dirAvg_mul_axisV h1 h2 t m (f := fun _ => 1) continuous_const
  simp only [mul_one] at h
  rw [h, dirAvg_inv_den₁ h1 hm, dirAvg_inv_den_mul h1 h2 ht hm]
  push_cast
  ring

/-- `-m² ⟨u²/(D₁ D₂)⟩ = (i m ⟨u/D₂⟩ - Q₁² i m ⟨u/(D₁ D₂)⟩)/2`, evaluated. -/
theorem dirAvg_axisU_sq_div_den_mul :
    -(m : ℂ) ^ 2 * dirAvg (fun p => (axisU Q₁ p : ℂ) ^ 2 / (den₁ Q₁ m p * den₂ Q₂ t m p)) =
      (((-(Q₁ * Q₂ * t / Q₂ ^ 2) * ((1 - Q₂ ^ 2 * avgOne Q₂ m) / 2) -
        Q₁ ^ 2 * ((avgOne Q₂ m - Q₁ ^ 2 * avgTwo Q₁ Q₂ t m) / 2)) / 2 : ℝ) : ℂ) := by
  have h := dirAvg_mul_axisU h1 h2 t m (f := fun p => (axisU Q₁ p : ℂ)) (by fun_prop)
  have a := dirAvg_axisU_div_den₂' h2 ht hm Q₁
  have b := dirAvg_axisU_div_den_mul h1 h2 ht hm
  rw [ofReal_div, ofReal_sub, ofReal_mul (Q₁ ^ 2), ← a, ← b]
  simp only [← sq] at h
  push_cast
  linear_combination (I * m) * h -
    (m : ℂ) ^ 2 * dirAvg (fun p => (axisU Q₁ p : ℂ) ^ 2 / (den₁ Q₁ m p * den₂ Q₂ t m p)) * I_sq

/-- `-m² ⟨v²/(D₁ D₂)⟩ = (Q₂² i m ⟨v/(D₁ D₂)⟩ - i m ⟨v/D₁⟩)/2`, evaluated. -/
theorem dirAvg_axisV_sq_div_den_mul :
    -(m : ℂ) ^ 2 * dirAvg (fun p => (axisV Q₂ t p : ℂ) ^ 2 / (den₁ Q₁ m p * den₂ Q₂ t m p)) =
      (((Q₂ ^ 2 * ((Q₂ ^ 2 * avgTwo Q₁ Q₂ t m - avgOne Q₁ m) / 2) -
        Q₁ * Q₂ * t / Q₁ ^ 2 * ((1 - Q₁ ^ 2 * avgOne Q₁ m) / 2)) / 2 : ℝ) : ℂ) := by
  have h := dirAvg_mul_axisV h1 h2 t m (f := fun p => (axisV Q₂ t p : ℂ)) (by fun_prop)
  have a := dirAvg_axisV_div_den₁' h1 hm Q₂ t
  have b := dirAvg_axisV_div_den_mul h1 h2 ht hm
  rw [ofReal_div, ofReal_sub, ofReal_mul (Q₂ ^ 2), ← a, ← b]
  simp only [← sq] at h
  push_cast
  linear_combination (I * m) * h -
    (m : ℂ) ^ 2 * dirAvg (fun p => (axisV Q₂ t p : ℂ) ^ 2 / (den₁ Q₁ m p * den₂ Q₂ t m p)) * I_sq

/-- `4 m² ⟨u v/(D₁ D₂)⟩ = 1 - Q₁² A - Q₂² B + Q₁² Q₂² C`. -/
theorem dirAvg_axisU_mul_axisV_div_den_mul :
    4 * (m : ℂ) ^ 2 * dirAvg (fun p =>
      (axisU Q₁ p : ℂ) * axisV Q₂ t p / (den₁ Q₁ m p * den₂ Q₂ t m p)) =
        ((1 - Q₁ ^ 2 * avgOne Q₁ m - Q₂ ^ 2 * avgOne Q₂ m +
          Q₁ ^ 2 * Q₂ ^ 2 * avgTwo Q₁ Q₂ t m : ℝ) : ℂ) := by
  have h := dirAvg_mul_axisU h1 h2 t m (f := fun p => (axisV Q₂ t p : ℂ)) (by fun_prop)
  have a := dirAvg_axisV_div_den₂ h2 ht hm
  have b := dirAvg_axisV_div_den_mul h1 h2 ht hm
  push_cast at a b ⊢
  linear_combination (-4 * I * m) * h - 2 * a + 2 * (Q₁ : ℂ) ^ 2 * b +
    4 * (m : ℂ) ^ 2 * dirAvg (fun p =>
      (axisU Q₁ p : ℂ) * axisV Q₂ t p / (den₁ Q₁ m p * den₂ Q₂ t m p)) * I_sq

end Product

end QED.TotalProof.Lbl

end
