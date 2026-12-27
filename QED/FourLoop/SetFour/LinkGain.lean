/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Statement.KsPhoton
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The photon functions of the renormalized vacuum polarization at complex momenta

All functions depend on one complex number `s`, the square of the photon momentum, and on the
prescription `ε`.

* `photC`: the regulated propagator.
* `transC`, `restC`: the coefficients of `s g - k k` and of `-i ε g` in the renormalized one-loop
  vacuum polarization. They are superpositions of simple poles over the unit square (`hump`).
* `gainC`: the factor by which the vacuum polarization multiplies the metric part of the photon.
* `weightC`: three propagators at `ε = 0`, one of them with the vacuum polarization, summed over the
  three photons.
* `transC_zero`: at `ε = 0` and `s ≥ 0` the function `transC` is `onePol`.
-/

@[expose] public section

open MeasureTheory Set Real
open QED.ChainPilot QED.ChainPilot.KS
open QED.WickModel (Params vacuumPolarizationLoop)
open QED.OrderNine QED.Graded

namespace QED.FourLoop.Link

/-- `m² + t (M² - m²) + x (1 - x) s - i ε` at `z = (x, t)`. -/
noncomputable def sideDen (X : Params) (M ε : ℝ) (s : ℂ) (z : ℝ × ℝ) : ℂ :=
  ((X.m ^ 2 + z.2 * (M ^ 2 - X.m ^ 2) : ℝ) : ℂ) + ((z.1 * (1 - z.1) : ℝ) : ℂ) * s -
    (ε : ℂ) * Complex.I

/-- The difference of the logarithms of the masses `M` and `X.m`, integrated over the Feynman
parameter with the weight `w`, as a superposition of simple poles. -/
noncomputable def hump (X : Params) (M : ℝ) (w : ℝ → ℝ) (ε : ℝ) (s : ℂ) : ℂ :=
  ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ((w z.1 * (M ^ 2 - X.m ^ 2) : ℝ) : ℂ) *
    (sideDen X M ε s z)⁻¹

/-- The coefficient of the transverse tensor in the renormalized vacuum polarization. -/
noncomputable def transC (X : Params) (D : Ct) (ε : ℝ) (s : ℂ) : ℂ :=
  ((X.e ^ 2 / (2 * π ^ 2) : ℝ) : ℂ) * ((X.c₁ : ℂ) * hump X X.M₁ (fun x => x * (1 - x)) ε s +
    (X.c₂ : ℂ) * hump X X.M₂ (fun x => x * (1 - x)) ε s) - ((X.e ^ 2 * D.d₃ 0 : ℝ) : ℂ)

/-- The coefficient of `-i ε` times the metric in the renormalized vacuum polarization. -/
noncomputable def restC (X : Params) (ε : ℝ) (s : ℂ) : ℂ :=
  ((X.e ^ 2 / (4 * π ^ 2) : ℝ) : ℂ) * ((X.c₁ : ℂ) * hump X X.M₁ (fun _ => 1) ε s +
    (X.c₂ : ℂ) * hump X X.M₂ (fun _ => 1) ε s)

/-- The regulated photon propagator. -/
noncomputable def photC (X : Params) (ε : ℝ) (s : ℂ) : ℂ :=
  (s + (X.mγ : ℂ) ^ 2 - (ε : ℂ) * Complex.I)⁻¹ - (s + (X.Λ : ℂ) ^ 2 - (ε : ℂ) * Complex.I)⁻¹

/-- The factor of the metric part of the renormalized photon. -/
noncomputable def gainC (X : Params) (D : Ct) (ε : ℝ) (s : ℂ) : ℂ :=
  photC X ε s * (s * transC X D ε s - (ε : ℂ) * Complex.I * restC X ε s)

/-- The three propagators at `ε = 0`, with the vacuum polarization in one of them. -/
noncomputable def weightC (X : Params) (D : Ct) (s₀ s₁ s₂ : ℂ) : ℂ :=
  photC X 0 s₀ * photC X 0 s₁ * photC X 0 s₂ * (gainC X D 0 s₀ + gainC X D 0 s₁ + gainC X D 0 s₂)

private theorem integral_square {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f z =
      ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f (x, t) := by
  have hi : IntegrableOn f (Icc 0 1 ×ˢ Icc 0 1) (volume.prod volume) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_prod f hi

private theorem log_step {A d : ℝ} (hA : 0 < A) (hd : 0 < A + d) :
    d * ∫ t in (0 : ℝ)..1, (A + t * d)⁻¹ = log (A + d) - log A := by
  have pos : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < A + t * d := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    nlinarith [ht.1, ht.2, mul_nonneg ht.1 hd.le, mul_nonneg (sub_nonneg.2 ht.2) hA.le,
      mul_pos hA hd]
  have hc : ContinuousOn (fun t => d * (A + t * d)⁻¹) (uIcc 0 1) :=
    ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun t ht => (pos t ht).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t => log (A + t * d)) (f' := fun t => d * (A + t * d)⁻¹) (fun t ht => by
      have h1 : HasDerivAt (fun t => A + t * d) d t := by
        simpa using ((hasDerivAt_id t).mul_const d).const_add A
      exact (h1.log (pos t ht).ne').congr_deriv (div_eq_mul_inv _ _)) hc.intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, h]
  simp only [one_mul, zero_mul, add_zero]

private theorem hump_real {X : Params} (hm : 0 < X.m) {M : ℝ} (hM : X.m < M) {s : ℝ}
    (hs : 0 ≤ s) : hump X M (fun x => x * (1 - x)) 0 s =
      ((∫ x in (0 : ℝ)..1, x * (1 - x) * (log (M ^ 2 + x * (1 - x) * s) -
        log (X.m ^ 2 + x * (1 - x) * s)) : ℝ) : ℂ) := by
  have hd0 : 0 < M ^ 2 - X.m ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hM hm.le two_ne_zero)
  have hA (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < X.m ^ 2 + x * (1 - x) * s := by
    have := mul_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2)) hs
    have := pow_pos hm 2
    linarith
  have e1 : hump X M (fun x => x * (1 - x)) 0 s = ((∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      z.1 * (1 - z.1) * ((M ^ 2 - X.m ^ 2) *
        (X.m ^ 2 + z.1 * (1 - z.1) * s + z.2 * (M ^ 2 - X.m ^ 2))⁻¹) : ℝ) :
        ℂ) := by
    refine Eq.trans ?_ integral_complex_ofReal
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [sideDen, Complex.ofReal_zero, zero_mul, sub_zero]
    push_cast
    ring
  rw [e1, integral_square]
  · refine congrArg _ (intervalIntegral.integral_congr fun x hx => ?_)
    rw [uIcc_of_le zero_le_one] at hx
    have h1 := hA x hx
    simp only [intervalIntegral.integral_const_mul]
    rw [log_step h1 (by linarith), show X.m ^ 2 + x * (1 - x) * s + (M ^ 2 - X.m ^ 2) =
      M ^ 2 + x * (1 - x) * s by ring]
  · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.inv₀ (by fun_prop) fun z hz => ?_))
    exact (add_pos_of_pos_of_nonneg (hA z.1 hz.1) (mul_nonneg hz.2.1 hd0.le)).ne'

/-- **At `ε = 0` and Euclidean momenta** the coefficient is the renormalized one-loop vacuum
polarization. -/
theorem transC_zero {P : Params} {D : Ct} (h : Physical P) (hd : lower P D) {s : ℝ}
    (hs : 0 ≤ s) : transC P D 0 s = (onePol P s : ℂ) := by
  have hm := pow_pos h.hm 2
  have h1 := h.one_eq hd hs
  rw [← Complex.ofReal_neg, ← Complex.ofReal_add] at h1
  rw [transC, hump_real h.hm h.h₁ hs, hump_real h.hm h.h₂ hs]
  norm_cast
  rw [← Complex.ofReal_injective h1]
  change _ - P.e ^ 2 * D.d₃ 0 = -(P.e ^ 2 * D.d₃ 0) + vacuumPolarizationLoop P s
  rw [sub_eq_neg_add]
  refine congrArg _ ?_
  have hl (M : ℝ) (hM : P.m ≤ M) (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) :
      M ^ 2 + x * (1 - x) * s ≠ 0 := by
    rw [uIcc_of_le zero_le_one] at hx
    have := mul_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2)) hs
    have := pow_le_pow_left₀ h.hm.le hM 2
    exact (by linarith : 0 < M ^ 2 + x * (1 - x) * s).ne'
  have hi (M : ℝ) (hM : P.m ≤ M) : IntervalIntegrable (fun x => x * (1 - x) *
      (log (M ^ 2 + x * (1 - x) * s) - log (P.m ^ 2 + x * (1 - x) * s))) volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop) (ContinuousOn.sub
      (ContinuousOn.log (by fun_prop) (hl M hM)) (ContinuousOn.log (by fun_prop) (hl _ le_rfl))))
  unfold vacuumPolarizationLoop
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi _ h.h₁.le).const_mul _) ((hi _ h.h₂.le).const_mul _)]
  refine congrArg _ (intervalIntegral.integral_congr fun x _ => ?_)
  simp only [Fin.sum_univ_three, WickModel.vacuumPolarizationFeynmanMass,
    Params.loopCoeff, Params.mass, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-(x * (1 - x))) * log (P.m ^ 2 + x * (1 - x) * s) * h.ha

end QED.FourLoop.Link

end
