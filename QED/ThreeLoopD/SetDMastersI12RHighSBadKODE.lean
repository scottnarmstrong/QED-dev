/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKDeriv
import QED.ThreeLoopD.SetDMastersI12RHighSBadKBeta

/-!
# Set (d), master I₁₂: differential equation of the central beta moment

The scale differential operator applied to the quadratic moment is
an angular derivative. The adjacent-weight recurrence removes the
constant used in the angular endpoint subtraction.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

private theorem i12HSBadKMomentN_zero_delta {b : ℂ} (hb : -1 < b.re) (a : ℂ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight b σ * i12HSBadKDifference a x σ) =
      i12HSBadKMomentN b a 0 x -
        i12HSBadKWeight a x * (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight b σ) := by
  unfold i12HSBadKMomentN i12HSBadKDifference
  simp only [pow_zero, one_mul, mul_sub]
  rw [integral_sub (integrableOn_i12HSBadKMoment hb a hx)
    ((integrableOn_i12HSBadKWeight hb).mul_const _), integral_mul_const,
    mul_comm (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight b σ)]

private theorem i12HSBadKMomentN_two_sub {b : ℂ} (hb : -1 < b.re) (a : ℂ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadKMomentN b a 2 x = i12HSBadKMomentN b a 0 x - i12HSBadKMomentN (b + 1) a 0 x := by
  have hb' : -1 < (b + 1).re := by simp; linarith
  unfold i12HSBadKMomentN
  simp only [pow_zero, one_mul]
  rw [← integral_sub (integrableOn_i12HSBadKMoment hb a hx)
    (integrableOn_i12HSBadKMoment hb' a hx)]
  refine setIntegral_congr_fun measurableSet_Ioo fun σ hs => ?_
  rw [i12HSBadKWeight_succ b hs, i12HSBadKUnit]
  push_cast
  ring

private theorem i12HSBadK_angular_flux {u a : ℂ} (hu : 0 < u.re) (ha : a.re ≤ 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadKMomentN u a 0 x -
      2 * u * i12HSBadKMomentN (u - 1) a 2 x -
      (2 * a * (x : ℂ) ^ 2) * i12HSBadKMomentN u (a - 1) 2 x = 0 := by
  have hu₁ : -1 < (u - 1).re := by simp; linarith
  have hu₂ : -1 < u.re := by linarith
  have h := i12HSBadK_contiguous hu₂ ha hx
  rw [i12HSBadKMomentN_zero_delta hu₁ a hx, i12HSBadKMomentN_zero_delta hu₂ a hx] at h
  have hE : (∫ σ in Ioo (0 : ℝ) 1, ((σ ^ 2 : ℝ) : ℂ) * i12HSBadKWeight u σ *
      i12HSBadKPower (a - 1) x σ) = i12HSBadKMomentN u (a - 1) 2 x := by
    unfold i12HSBadKMomentN
    simp only [ofReal_pow]
  rw [hE, ofReal_pow] at h
  rw [i12HSBadKMomentN_two_sub hu₁ a hx, sub_add_cancel]
  linear_combination -h - i12HSBadKWeight a x * i12HSBadKWeight_recurrence hu

private theorem i12HSBadK_ode_density (u a : ℂ) {x σ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hs : σ ∈ Ioo (0 : ℝ) 1) :
    let q := (i12HSBadKUnit x : ℂ)
    let k := (x : ℂ) ^ 2
    let W := i12HSBadKWeight (u - 1) σ
    let V := i12HSBadKWeight u σ
    let G := fun A => i12HSBadKPower A x σ
    2 * a * (W * G a) +
      (-2 * a * (q + 2 * u - (2 - 2 * a) * k)) * ((σ : ℂ) ^ 2 * W * G (a - 1)) +
      (4 * a * (a - 1) * k * q) * ((σ : ℂ) ^ 4 * W * G (a - 2)) =
      2 * a * (V * G (a - 1) - 2 * u * ((σ : ℂ) ^ 2 * W * G (a - 1)) -
        (2 * (a - 1) * k) * ((σ : ℂ) ^ 2 * V * G (a - 2))) := by
  obtain ⟨hq, hg, -⟩ := i12HSBadK_base_bounds hx (Ioo_subset_Icc_self hs)
  let g := (i12HSBadKQuadratic x σ : ℂ)
  have hg₀ : g ≠ 0 := ofReal_ne_zero.mpr (hq.trans_le hg).ne'
  have h1 : g ^ (a - 1) = g ^ (a - 2) * g := by
    simpa only [show a - 2 + 1 = a - 1 by ring, cpow_one] using cpow_add (a - 2) 1 hg₀
  have h2 : g ^ a = g ^ (a - 2) * g ^ 2 := by
    rw [← cpow_two, ← cpow_add _ _ hg₀, sub_add_cancel]
  have hW : i12HSBadKWeight u σ =
      i12HSBadKWeight (u - 1) σ * (i12HSBadKUnit σ : ℂ) := by
    simpa only [sub_add_cancel] using i12HSBadKWeight_succ (u - 1) hs
  dsimp only
  rw [hW]
  unfold i12HSBadKPower
  change _ * (_ * g ^ a) + _ * (_ * _ * g ^ (a - 1)) +
      _ * (_ * _ * g ^ (a - 2)) =
    _ * (_ * g ^ (a - 1) - _ * (_ * _ * g ^ (a - 1)) - _ * (_ * _ * g ^ (a - 2)))
  rw [h1, h2]
  generalize g ^ (a - 2) = A
  unfold g i12HSBadKQuadratic i12HSBadKUnit
  push_cast
  ring

private theorem i12HSBadK_ode_moments {u a : ℂ} (hu : 0 < u.re) (ha : (a - 1).re ≤ 1)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let q := (i12HSBadKUnit x : ℂ)
    let k := (x : ℂ) ^ 2
    2 * a * i12HSBadKMomentN (u - 1) a 0 x +
      (-2 * a * (q + 2 * u - (2 - 2 * a) * k)) * i12HSBadKMomentN (u - 1) (a - 1) 2 x +
      (4 * a * (a - 1) * k * q) * i12HSBadKMomentN (u - 1) (a - 2) 4 x = 0 := by
  let q := (i12HSBadKUnit x : ℂ)
  let k := (x : ℂ) ^ 2
  let C := -2 * a * (q + 2 * u - (2 - 2 * a) * k)
  let D := 4 * a * (a - 1) * k * q
  let E := 2 * (a - 1) * k
  let F : ℂ → ℂ → ℕ → ℝ → ℂ := fun b p n σ =>
    (σ : ℂ) ^ n * i12HSBadKWeight b σ * i12HSBadKPower p x σ
  have hX : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have hu₁ : -1 < (u - 1).re := by simp; linarith
  have hu₂ : -1 < u.re := by linarith
  have iF (b p : ℂ) (n : ℕ) (hb : -1 < b.re) :
      IntegrableOn (F b p n) (Ioo 0 1) := integrableOn_i12HSBadKMomentN hb p n hX
  have hL₁ := (iF (u - 1) a 0 hu₁).const_mul (2 * a)
  have hL₂ := (iF (u - 1) (a - 1) 2 hu₁).const_mul C
  have hL₃ := (iF (u - 1) (a - 2) 4 hu₁).const_mul D
  have hR₁ := iF u (a - 1) 0 hu₂
  have hR₂ := (iF (u - 1) (a - 1) 2 hu₁).const_mul (2 * u)
  have hR₃ := (iF u (a - 1 - 1) 2 hu₂).const_mul E
  have he : EqOn (fun σ => 2 * a * F (u - 1) a 0 σ + C * F (u - 1) (a - 1) 2 σ +
      D * F (u - 1) (a - 2) 4 σ)
      (fun σ => 2 * a * (F u (a - 1) 0 σ - 2 * u * F (u - 1) (a - 1) 2 σ -
        E * F u (a - 1 - 1) 2 σ)) (Ioo 0 1) := by
    intro σ hs
    simpa only [F, C, D, E, q, k, pow_zero, one_mul, show a - 1 - 1 = a - 2 by ring]
      using i12HSBadK_ode_density u a hx hs
  have hv := setIntegral_congr_fun (μ := volume) measurableSet_Ioo he
  have hLS : IntegrableOn (fun σ => 2 * a * F (u - 1) a 0 σ + C * F (u - 1) (a - 1) 2 σ)
      (Ioo 0 1) := hL₁.add hL₂
  have hRS : IntegrableOn (fun σ => F u (a - 1) 0 σ - 2 * u * F (u - 1) (a - 1) 2 σ)
      (Ioo 0 1) := hR₁.sub hR₂
  rw [integral_add hLS hL₃, integral_add hL₁ hL₂, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sub hRS hR₃, integral_sub hR₁ hR₂,
    integral_const_mul, integral_const_mul] at hv
  change 2 * a * i12HSBadKMomentN (u - 1) a 0 x +
    C * i12HSBadKMomentN (u - 1) (a - 1) 2 x + D * i12HSBadKMomentN (u - 1) (a - 2) 4 x =
    2 * a * (i12HSBadKMomentN u (a - 1) 0 x - 2 * u * i12HSBadKMomentN (u - 1) (a - 1) 2 x -
      E * i12HSBadKMomentN u (a - 1 - 1) 2 x) at hv
  rw [i12HSBadK_angular_flux hu ha hx, mul_zero] at hv
  exact hv

/-- The central moment satisfies the quadratic Gauss differential equation. -/
theorem hasDerivAt_i12HSBadKMomentSlope {ε : ℂ} (h0 : 0 < ε.re) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadKMomentSlope ε)
      ((((2 + 6 * ε) * (x : ℂ) - 4 * ε / (x : ℂ)) * i12HSBadKMomentSlope ε x +
        6 * ε * i12HSBadKMoment ε x) / (i12HSBadKUnit x : ℂ)) x := by
  let u := 2 * ε
  let a := -3 * ε
  have hX : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have h0u : 0 < u.re := by unfold u; simp; linarith
  have hB : -1 < (u - 1).re := by simp; linarith
  have hA : (a - 1).re ≤ 1 := by unfold a; simp; linarith
  have hxC := ofReal_ne_zero.mpr hx.1.ne'
  have hqC := ofReal_ne_zero.mpr (i12HSBadKUnit_pos hx).ne'
  have hM : i12HSBadKMomentN (u - 1) a 0 x = i12HSBadKMoment ε x := by
    unfold i12HSBadKMomentN i12HSBadKMoment u a
    simp only [pow_zero, one_mul]
  have hN : i12HSBadKMomentSlope ε =
      fun y : ℝ => (-2 * a * (y : ℂ)) * i12HSBadKMomentN (u - 1) (a - 1) 2 y := by
    funext y
    unfold i12HSBadKMomentSlope i12HSBadKMomentN u a
    simp only [ofReal_pow]
  have h := hasDerivAt_i12HSBadKMomentN hB (a - 1) 2 hX
  have dx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have dd := (dx.const_mul (-2 * a)).mul h
  rw [hN]
  apply dd.congr_deriv
  simp only [mul_one, show a - 1 - 1 = a - 2 by ring, show (2 : ℕ) + 2 = 4 by norm_num]
  apply (eq_div_iff hqC).2
  have he := i12HSBadK_ode_moments h0u hA hx
  dsimp only at he
  rw [hM] at he
  dsimp [a, u] at he ⊢
  field_simp [hxC]
  linear_combination (norm := ring_nf) he

end QED.ThreeLoopD
