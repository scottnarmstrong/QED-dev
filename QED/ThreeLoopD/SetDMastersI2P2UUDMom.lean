/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UUProduct
public import QED.ThreeLoopD.SetDMastersI2P2UUCrossConv
import QED.Polylog.HPLValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Moments in the square coordinate at a fixed product

At fixed (p), the logarithm of the line bound (A) is the sum of a
constant and the two reflected logarithms. The map (s mapsto p/s)
preserves (ds/s) and interchanges those logarithms. Their product was
evaluated in `QED/ThreeLoopD/SetDMastersI2P2UUCrossConv.lean`.
-/

@[expose] public section

open Real Set MeasureTheory QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter
open scoped Interval

namespace QED.ThreeLoopD

/-- The order-zero logarithmic moment at fixed p. -/
noncomputable def i2P2UUD0 (p : ℝ) : ℝ := -log p

private noncomputable def i2P2UUConstLog (p : ℝ) : ℝ := log p - 2 * log (1 - p)

/-- The order-one logarithmic moment at fixed p. -/
noncomputable def i2P2UUD1 (p : ℝ) : ℝ :=
  (log p - 2 * log (1 - p)) * i2P2UUD0 p + 2 * (Li₂ p - π ^ 2 / 6)

/-- The order-two logarithmic moment at fixed p. -/
noncomputable def i2P2UUD2 (p : ℝ) : ℝ :=
  (log p - 2 * log (1 - p)) ^ 2 * i2P2UUD0 p +
    4 * (log p - 2 * log (1 - p)) * (Li₂ p - π ^ 2 / 6) +
    4 * (zeta3 - hpl [zero, one, one] p) + 2 * i2P2UUCrossValue p

/-- The product-coordinate formula for the line bound is positive on its domain. -/
theorem i2P2UUProductA_pos {p s : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo p 1) :
    0 < i2P2UUProductA p s := by
  unfold i2P2UUProductA
  have hp0 := hp.1
  have hs0 := hp.1.trans hs.1
  have h1s := sub_pos.mpr hs.2
  have hps := sub_pos.mpr ((div_lt_one hs0).2 hs.1)
  have h1p := sub_pos.mpr hp.2
  positivity

private theorem i2P2UUProductA_log {p s : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo p 1) :
    log (i2P2UUProductA p s) =
      i2P2UUConstLog p + log (1 - s) + log (1 - p / s) := by
  have hp0 := hp.1
  have hs0 := hp.1.trans hs.1
  have h1s := sub_pos.mpr hs.2
  have hps := sub_pos.mpr ((div_lt_one hs0).2 hs.1)
  have h1p := sub_pos.mpr hp.2
  unfold i2P2UUProductA i2P2UUConstLog
  rw [log_div (by positivity) (pow_pos h1p 2).ne', log_mul (by positivity) hps.ne',
    log_mul hp0.ne' h1s.ne', log_pow, Nat.cast_ofNat]
  ring

private theorem i2P2UU_reflect_moment {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (f : ℝ → ℝ)
    (hi : IntegrableOn (fun s => f s / s) (Ioo p 1)) :
    IntegrableOn (fun s => f (p / s) / s) (Ioo p 1) ∧
      (∫ s in Ioo p 1, f (p / s) / s) = ∫ s in Ioo p 1, f s / s := by
  let g (s : ℝ) := f s / s
  have e (s : ℝ) (hs : s ∈ Ioo p 1) : p / s ∈ Ioo p 1 := by
    have hs0 := hp.1.trans hs.1
    exact ⟨(lt_div_iff₀ hs0).2 (mul_lt_of_lt_one_right hp.1 hs.2), (div_lt_one hs0).2 hs.1⟩
  have himg : (fun s => p / s) '' Ioo p 1 = Ioo p 1 := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact e s hs
    · intro hx
      exact ⟨p / x, e x hx, by field_simp [hp.1.ne', (hp.1.trans hx.1).ne']⟩
  have hd : ∀ s ∈ Ioo p 1, HasDerivWithinAt (fun s => p / s) (-p / s ^ 2) (Ioo p 1) s := by
    intro s hs
    have hh := (hasDerivAt_const s p).div (hasDerivAt_id' s) (hp.1.trans hs.1).ne'
    exact hh.hasDerivWithinAt.congr_deriv (by simp)
  have hinj : InjOn (fun s => p / s) (Ioo p 1) := by
    intro s _ t _ he
    simp only [div_eq_mul_inv] at he
    exact inv_injective (mul_left_cancel₀ hp.1.ne' he)
  have hI := integrableOn_image_iff_integrableOn_abs_deriv_smul (g := g)
    measurableSet_Ioo hd hinj
  have hV := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj g
  rw [himg] at hI hV
  have hh : EqOn (fun s => |-p / s ^ 2| • g (p / s)) (fun s => f (p / s) / s) (Ioo p 1) := by
    intro s hs
    have hs0 := hp.1.trans hs.1
    simp only [smul_eq_mul, g, abs_div, abs_neg, abs_of_pos hp.1, abs_of_pos (pow_pos hs0 2)]
    field_simp [hp.1.ne', hs0.ne']
  exact ⟨(hI.1 hi).congr_fun hh measurableSet_Ioo,
    (setIntegral_congr_fun measurableSet_Ioo hh).symm.trans hV.symm⟩

private theorem i2P2UU_hpl_tail {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {w : List Letter}
    (hw : ¬AllZero (zero :: w)) :
    IntegrableOn (fun s => s⁻¹ * hpl w s) (Ioo p 1) ∧
      (∫ s in Ioo p 1, s⁻¹ * hpl w s) = hpl (zero :: w) 1 - hpl (zero :: w) p := by
  have h1 := intervalIntegrable_kernel_mul_hpl_one (a := zero) (by decide) hw
  have hp' := intervalIntegrable_kernel_mul_hpl hw hp.1.le hp.2
  have h2 := hp'.symm.trans h1
  simp only [kernel_zero] at h2
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hp.2.le).1 h2, ?_⟩
  simp only [hpl_cons_of_not_allZero hw]
  rw [← intervalIntegral.integral_add_adjacent_intervals hp'
    (hp'.symm.trans h1), add_sub_cancel_left, intervalIntegral.integral_of_le hp.2.le,
    integral_Ioc_eq_integral_Ioo]
  simp only [kernel_zero]

private theorem integral_i2P2UU_log_reflected {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s => log (1 - s) / s) (Ioo p 1) ∧
      (∫ s in Ioo p 1, log (1 - s) / s) = Li₂ p - π ^ 2 / 6 := by
  obtain ⟨hi, he⟩ := i2P2UU_hpl_tail hp (w := [one]) (by decide)
  have h : EqOn (fun s => -(s⁻¹ * hpl [one] s)) (fun s => log (1 - s) / s) (Ioo p 1) := by
    intro s hs
    dsimp only
    rw [hpl_one ⟨hp.1.trans hs.1, hs.2⟩]
    ring
  refine ⟨hi.neg.congr_fun h measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo h, integral_neg, he, hpl_zero_one_at_one,
    hpl_zero_one hp, Li_two]
  ring

private theorem integral_i2P2UU_log_reflected_sq {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s => log (1 - s) ^ 2 / s) (Ioo p 1) ∧
      (∫ s in Ioo p 1, log (1 - s) ^ 2 / s) = 2 * (zeta3 - hpl [zero, one, one] p) := by
  obtain ⟨hi, he⟩ := i2P2UU_hpl_tail hp (w := [one, one]) (by decide)
  have h : EqOn (fun s => 2 * (s⁻¹ * hpl [one, one] s))
      (fun s => log (1 - s) ^ 2 / s) (Ioo p 1) := by
    intro s hs
    dsimp only
    rw [hpl_one_one ⟨hp.1.trans hs.1, hs.2⟩]
    ring
  refine ⟨IntegrableOn.congr_fun (hi.const_mul 2) h measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo h, integral_const_mul, he, hpl_zero_one_one_at_one]

/-- The integral of (ds/s) at fixed p. -/
theorem integral_i2P2UU_D0 {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s : ℝ => s⁻¹) (Ioo p 1) ∧ (∫ s in Ioo p 1, s⁻¹) = i2P2UUD0 p := by
  have hn : (0 : ℝ) ∉ uIcc p 1 := by
    rw [uIcc_of_le hp.2.le]
    exact fun h => hp.1.not_ge h.1
  have hi : IntervalIntegrable (fun s : ℝ => s⁻¹) volume p 1 :=
    intervalIntegral.intervalIntegrable_inv (f := id)
      (fun _ hx h => hn (h ▸ hx)) continuousOn_id
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hp.2.le).1 hi, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.2.le,
    integral_inv hn, one_div, log_inv, i2P2UUD0]

/-- First logarithmic moment at fixed p. -/
theorem integral_i2P2UU_D1 {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s => log (i2P2UUProductA p s) / s) (Ioo p 1) ∧
      (∫ s in Ioo p 1, log (i2P2UUProductA p s) / s) = i2P2UUD1 p := by
  obtain ⟨h0, v0⟩ := integral_i2P2UU_D0 hp
  obtain ⟨h1, v1⟩ := integral_i2P2UU_log_reflected hp
  obtain ⟨h2, v2⟩ := i2P2UU_reflect_moment hp (fun s => log (1 - s)) h1
  let c := i2P2UUConstLog p
  have e : EqOn (((fun s : ℝ => c * s⁻¹) + (fun s => log (1 - s) / s)) +
        (fun s => log (1 - p / s) / s))
      (fun s => log (i2P2UUProductA p s) / s) (Ioo p 1) := by
    intro s hs
    simp only [Pi.add_apply]
    rw [i2P2UUProductA_log hp hs]
    ring
  have hc := h0.const_mul c
  refine ⟨IntegrableOn.congr_fun ((hc.add h1).add h2) e measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo e, integral_add' (hc.add h1) h2,
    integral_add' hc h1, integral_const_mul, v0, v1, v2, v1]
  unfold c i2P2UUConstLog i2P2UUD1
  ring

/-- Second logarithmic moment at fixed p. -/
theorem integral_i2P2UU_D2 {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s => log (i2P2UUProductA p s) ^ 2 / s) (Ioo p 1) ∧
      (∫ s in Ioo p 1, log (i2P2UUProductA p s) ^ 2 / s) = i2P2UUD2 p := by
  obtain ⟨h0, v0⟩ := integral_i2P2UU_D0 hp
  obtain ⟨h1, v1⟩ := integral_i2P2UU_log_reflected hp
  obtain ⟨h2, v2⟩ := i2P2UU_reflect_moment hp (fun s => log (1 - s)) h1
  obtain ⟨h3, v3⟩ := integral_i2P2UU_log_reflected_sq hp
  obtain ⟨h4, v4⟩ := i2P2UU_reflect_moment hp (fun s => log (1 - s) ^ 2) h3
  obtain ⟨h5, v5⟩ := integral_i2P2UU_reflected_logs hp
  let c := i2P2UUConstLog p
  let f₁ (s : ℝ) := c ^ 2 * s⁻¹
  let f₂ := fun s : ℝ => 2 * c * ((fun s => log (1 - s) / s) + (fun s => log (1 - p / s) / s)) s
  let f₃ := (fun s : ℝ => log (1 - s) ^ 2 / s) + (fun s => log (1 - p / s) ^ 2 / s)
  let f₄ (s : ℝ) := 2 * (log (1 - s) * log (1 - p / s) / s)
  have e : EqOn (f₁ + f₂ + f₃ + f₄) (fun s => log (i2P2UUProductA p s) ^ 2 / s) (Ioo p 1) := by
    intro s hs
    simp only [f₁, f₂, f₃, f₄, Pi.add_apply]
    rw [i2P2UUProductA_log hp hs]
    ring
  have hc : IntegrableOn f₁ (Ioo p 1) := h0.const_mul (c ^ 2)
  have hl : IntegrableOn f₂ (Ioo p 1) := (h1.add h2).const_mul (2 * c)
  have hs : IntegrableOn f₃ (Ioo p 1) := h3.add h4
  have hm : IntegrableOn f₄ (Ioo p 1) := h5.const_mul 2
  refine ⟨IntegrableOn.congr_fun (((hc.add hl).add hs).add hm) e measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo e, integral_add' ((hc.add hl).add hs) hm,
    integral_add' (hc.add hl) hs, integral_add' hc hl]
  unfold f₁ f₂ f₃ f₄
  rw [integral_add' h3 h4, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add' h1 h2, v0, v2, v4, v1, v3, v5]
  unfold c i2P2UUConstLog i2P2UUD2
  ring

end QED.ThreeLoopD
