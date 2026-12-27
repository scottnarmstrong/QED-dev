/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumFlowDeriv
public import QED.FourLoop.SetOneC.NumRelBase

/-!
# Group I(c), decimals: the derivatives of `E` and `N` in `K`

Both derivatives are combinations of `1`, `E`, `N` and `F`. The certificate is
`α w / r + β (s w / r - w) - γ w / s`. It vanishes at `s = 4`, and at infinity its limit is
`α - β (K + L) - γ`, which is zero for the coefficients used here.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Flow

variable {K L s : ℝ}

/-- The certificate for the derivatives of `E` and `N`. -/
noncomputable def certE (K L α β γ s : ℝ) : ℝ :=
  α * (rootW s / rootR K L s) + β * (s * rootW s / rootR K L s - rootW s) - γ * (rootW s / s)

theorem certE_four (K L α β γ : ℝ) : certE K L α β γ 4 = 0 := by simp [certE, rootW_four]

theorem continuousAt_certE (hK : 0 ≤ K) (hL : 0 ≤ L) (α β γ : ℝ) :
    ContinuousAt (certE K L α β γ) 4 := by
  have hr := (rootR_pos hK hL (by norm_num : (0 : ℝ) < 4)).ne'
  have h1 := (continuous_rootR K L).continuousAt (x := 4)
  have h2 := continuous_rootW.continuousAt (x := 4)
  exact ((continuousAt_const.mul (h2.div h1 hr)).add (continuousAt_const.mul
    (((continuousAt_id.mul h2).div h1 hr).sub h2))).sub
      (continuousAt_const.mul (h2.div continuousAt_id (by norm_num)))

theorem tendsto_certE (hK : 0 ≤ K) (hL : 0 ≤ L) {α β γ : ℝ} (h : α - β * (K + L) - γ = 0) :
    Tendsto (certE K L α β γ) atTop (𝓝 0) := by
  have h1 := (tendsto_ratioW).mul (tendsto_ratioR hK hL)
  have h2 := h1.mul (tendsto_rootR_sub hK hL)
  have h3 := ((h1.const_mul α).sub (h2.const_mul β)).sub (tendsto_ratioW.const_mul γ)
  rw [mul_one, mul_one, one_mul, mul_one, h] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s h0
  have hr := rootR_pos hK hL h0
  unfold certE
  field_simp
  ring

/-- The derivative of the certificate, over the common denominators `r³ w` and `w`. -/
theorem hasDerivAt_certE (hK : 0 ≤ K) (hL : 0 ≤ L) (α β γ : ℝ) (hs : 4 < s) :
    HasDerivAt (certE K L α β γ)
      ((α * ((s - 2) * rootR K L s ^ 2 - rootW s ^ 2 * sumN K L s) +
        β * (rootW s ^ 2 * rootR K L s ^ 2 +
          s * ((s - 2) * rootR K L s ^ 2 - rootW s ^ 2 * sumN K L s))) /
          (rootR K L s ^ 3 * rootW s) -
        β * ((s - 2) / rootW s) - γ * (2 / (s * rootW s))) s := by
  have h0 : 0 < s := by linarith
  have hr := rootR_pos hK hL h0
  have hw := rootW_pos hs
  have d1 := hasDerivAt_rootW hs
  have d2 := hasDerivAt_rootR hK hL h0
  refine ((((d1.div d2 hr.ne').const_mul α).add
    (((((hasDerivAt_id s).mul d1).div d2 hr.ne').sub d1).const_mul β)).sub
      ((hasDerivAt_ratioW hs).const_mul γ)).congr_deriv ?_
  simp only [Pi.mul_apply, id_eq]
  field_simp
  ring

/-- The rewriting of the four integrands over the denominators `r³ w` and `w`. -/
theorem elliptic_form (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) (a b c d x : ℝ) :
    x / rootR K L s ^ 3 / rootW s - (a * (2 / (s * rootW s)) +
      b * (1 / (rootR K L s * rootW s)) + c * ((sumN K L s - rootR K L s) / rootW s) +
      d * ((sumN K L s / rootR K L s - 1) / rootW s)) =
    (x - b * rootR K L s ^ 2 + c * (rootR K L s ^ 2) ^ 2 -
      d * sumN K L s * rootR K L s ^ 2) / (rootR K L s ^ 3 * rootW s) -
      (c * sumN K L s - d) / rootW s - a * (2 / (s * rootW s)) := by
  have h0 : 0 < s := by linarith
  have hr := rootR_pos hK hL h0
  have hw := rootW_pos hs
  field_simp
  ring

/-- **The derivative of `E` in `K`.** -/
theorem hasDerivAt_funE (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    HasDerivAt (fun K => funE K L)
      ((K + 3 * L + 4) / ((K - L) * lam K L) * (1 - (K + L + 2) * funE K L) +
        (3 * K + L + 4) / (2 * K * ((K - L) * lam K L)) *
          (funF K L + (K + L + 2) * funN K L)) K := by
  obtain ⟨hi, hd⟩ := hasDerivAt_funE_int hK hL
  have hl := (lam_pos hK hL).ne'
  have hs' : K - L ≠ 0 := sub_ne_zero.2 hKL
  have hK0 := hK.ne'
  set γ := (K + 3 * L + 4) / ((K - L) * lam K L) with hγ
  set β := (3 * K + L + 4) / (2 * K * ((K - L) * lam K L)) with hβ
  set α := (5 * K ^ 2 + 10 * K * L + 12 * K + L ^ 2 + 4 * L) / (2 * K * ((K - L) * lam K L))
    with hα
  refine hd.congr_deriv (Val.of_cert hi ((((((val_one.smul γ).add
    ((val_funE hK.le hL.le).smul (-(K + L + 2) * γ))).add ((val_funF hK.le hL.le).smul β)).add
      ((val_funN hK.le hL.le).smul ((K + L + 2) * β))).eq (by ring)))
    (c := certE K L α β γ) (fun s hs => ?_) (continuousAt_certE hK.le hL.le _ _ _)
    (certE_four _ _ _ _ _) (tendsto_certE hK.le hL.le ?_)).2
  · refine (hasDerivAt_certE hK.le hL.le α β γ hs).congr_deriv ?_
    rw [← neg_div, elliptic_form hK.le hL.le hs]
    congr 1
    have h0 : (0 : ℝ) ≤ s := by linarith
    have e1 : β * sumN K L s - (K + L + 2) * β = β * (s - 2) := by unfold sumN; ring
    rw [e1, mul_div_assoc]
    congr 2
    rw [rootR_sq hK.le hL.le h0, rootW_sq hs.le, hα, hβ, hγ]
    unfold sumN
    unfold lam at hl ⊢
    field_simp
    ring
  · rw [hα, hβ, hγ]
    field_simp
    ring

/-- **The derivative of `N` in `K`.** -/
theorem hasDerivAt_funN (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    HasDerivAt (fun K => funN K L)
      (2 * L * (3 * K + L + 4) / ((K - L) * lam K L) * (1 - (K + L + 2) * funE K L) +
        (K + 3 * L + 4) / ((K - L) * lam K L) * (funF K L + (K + L + 2) * funN K L)) K := by
  obtain ⟨hi, hd⟩ := hasDerivAt_funN_int hK hL
  have hl := (lam_pos hK hL).ne'
  have hs' : K - L ≠ 0 := sub_ne_zero.2 hKL
  have hK0 := hK.ne'
  set γ := 2 * L * (3 * K + L + 4) / ((K - L) * lam K L) with hγ
  set β := (K + 3 * L + 4) / ((K - L) * lam K L) with hβ
  set α := (K ^ 2 + 10 * K * L + 4 * K + 5 * L ^ 2 + 12 * L) / ((K - L) * lam K L) with hα
  refine hd.congr_deriv (Val.of_cert hi ((((((val_one.smul γ).add
    ((val_funE hK.le hL.le).smul (-(K + L + 2) * γ))).add ((val_funF hK.le hL.le).smul β)).add
      ((val_funN hK.le hL.le).smul ((K + L + 2) * β))).eq (by ring)))
    (c := certE K L α β γ) (fun s hs => ?_) (continuousAt_certE hK.le hL.le _ _ _)
    (certE_four _ _ _ _ _) (tendsto_certE hK.le hL.le ?_)).2
  · refine (hasDerivAt_certE hK.le hL.le α β γ hs).congr_deriv ?_
    rw [elliptic_form hK.le hL.le hs]
    congr 1
    have h0 : (0 : ℝ) ≤ s := by linarith
    have e1 : β * sumN K L s - (K + L + 2) * β = β * (s - 2) := by unfold sumN; ring
    rw [e1, mul_div_assoc]
    congr 2
    rw [rootR_sq hK.le hL.le h0, rootW_sq hs.le, hα, hβ, hγ]
    unfold sumN
    unfold lam at hl ⊢
    field_simp
    ring
  · rw [hα, hβ, hγ]
    field_simp
    ring

end QED.FourLoop.DressedLoop.Num.Flow

end
