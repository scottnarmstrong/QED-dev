/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumFlowLog

/-!
# Group I(c), decimals: the derivative of `Q` in `K`

The certificate is a combination of `s^i w / (r q)` for `i = 0, ..., 3` and of `s^i w / q` for
`i = -1, ..., 2`. All coefficients are polynomials times one common factor, so the identity between
the integrands is a polynomial identity.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Flow

variable {K L s : ℝ}

/-- The certificate for the derivative of `Q`. -/
noncomputable def certQ (K L a₁ a₂ a₃ a₄ b₀ b₁ b₂ s : ℝ) : ℝ :=
  (a₁ + a₂ * s + a₃ * s ^ 2 + a₄ * s ^ 3) * rootW s / (rootR K L s * denQ K L s) +
    (b₀ / s + b₁ + b₂ * s - a₄ * s ^ 2) * rootW s / denQ K L s

theorem certQ_four (K L a₁ a₂ a₃ a₄ b₀ b₁ b₂ : ℝ) : certQ K L a₁ a₂ a₃ a₄ b₀ b₁ b₂ 4 = 0 := by
  simp [certQ, rootW_four]

theorem continuousAt_certQ (hK : 0 ≤ K) (hL : 0 ≤ L) (a₁ a₂ a₃ a₄ b₀ b₁ b₂ : ℝ) :
    ContinuousAt (certQ K L a₁ a₂ a₃ a₄ b₀ b₁ b₂) 4 := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hr := (rootR_pos hK hL h4).ne'
  have hq := (denQ_pos hK hL h4).ne'
  have h1 := (continuous_rootR K L).continuousAt (x := 4)
  have h2 := continuous_rootW.continuousAt (x := 4)
  have h3 := (continuous_denQ K L).continuousAt (x := 4)
  have h5 : ContinuousAt (fun s : ℝ => a₁ + a₂ * s + a₃ * s ^ 2 + a₄ * s ^ 3) 4 := by fun_prop
  have h6 : ContinuousAt (fun s : ℝ => b₀ / s + b₁ + b₂ * s - a₄ * s ^ 2) 4 := by
    have : ContinuousAt (fun s : ℝ => b₀ / s) 4 :=
      continuousAt_const.div continuousAt_id (by norm_num)
    fun_prop
  exact ((h5.mul h2).div (h1.mul h3) (mul_ne_zero hr hq)).add ((h6.mul h2).div h3 hq)

theorem tendsto_certQ (hK : 0 ≤ K) (hL : 0 ≤ L) {a₁ a₂ a₃ a₄ b₀ b₁ b₂ : ℝ}
    (h : a₃ + b₂ - a₄ * (K + L) = 0) :
    Tendsto (certQ K L a₁ a₂ a₃ a₄ b₀ b₁ b₂) atTop (𝓝 0) := by
  have hi : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 := tendsto_ratioW.mul (tendsto_ratioQ hK hL)
  have h2 := h1.mul (tendsto_ratioR hK hL)
  have h3 := ((((hi.pow 2).const_mul a₁).add (hi.const_mul a₂)).add_const a₃).sub
    ((tendsto_rootR_sub hK hL).const_mul a₄)
  have h4 := (((hi.pow 2).const_mul b₀).add (hi.const_mul b₁)).add_const b₂
  have h5 := (h3.mul h2).add (h4.mul h1)
  have h6 : (a₁ * 0 ^ 2 + a₂ * 0 + a₃ - a₄ * (K + L)) * (1 * 1 * 1) +
      (b₀ * 0 ^ 2 + b₁ * 0 + b₂) * (1 * 1) = 0 := by linear_combination h
  rw [h6] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s h0
  have hr := rootR_pos hK hL h0
  have hq := denQ_pos hK hL h0
  unfold certQ
  field_simp
  ring

theorem hasDerivAt_denQ (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) :
    HasDerivAt (denQ K L) (2 * sumN K L s + K * L) s := by
  have hp := rootR_pos hK hL hs
  have h := ((hasDerivAt_rootR hK hL hs).pow 2).add
    (((hasDerivAt_id s).mul_const K).mul_const L)
  refine h.congr_deriv ?_
  simp
  field_simp

/-- The derivative of the certificate, over the common denominators `r³ w q²` and `s w q²`. -/
theorem hasDerivAt_certQ (hK : 0 ≤ K) (hL : 0 ≤ L) (a₁ a₂ a₃ a₄ b₀ b₁ b₂ : ℝ) (hs : 4 < s) :
    HasDerivAt (certQ K L a₁ a₂ a₃ a₄ b₀ b₁ b₂)
      (((a₂ + 2 * a₃ * s + 3 * a₄ * s ^ 2) * rootW s ^ 2 * rootR K L s ^ 2 * denQ K L s +
        (a₁ + a₂ * s + a₃ * s ^ 2 + a₄ * s ^ 3) * ((s - 2) * rootR K L s ^ 2 * denQ K L s -
          rootW s ^ 2 * sumN K L s * denQ K L s -
          rootW s ^ 2 * (2 * sumN K L s + K * L) * rootR K L s ^ 2)) /
          (rootR K L s ^ 3 * rootW s * denQ K L s ^ 2) +
        ((-b₀ + b₂ * s ^ 2 - 2 * a₄ * s ^ 3) * rootW s ^ 2 * denQ K L s +
          s * (b₀ + b₁ * s + b₂ * s ^ 2 - a₄ * s ^ 3) * ((s - 2) * denQ K L s -
            rootW s ^ 2 * (2 * sumN K L s + K * L))) / (s ^ 2 * rootW s * denQ K L s ^ 2)) s := by
  have h0 : 0 < s := by linarith
  have hr := rootR_pos hK hL h0
  have hw := rootW_pos hs
  have hq := denQ_pos hK hL h0
  have d1 := hasDerivAt_rootW hs
  have d2 := hasDerivAt_rootR hK hL h0
  have d3 := hasDerivAt_denQ hK hL h0
  have hi := hasDerivAt_id s
  have p1 : HasDerivAt (fun s : ℝ => a₁ + a₂ * s + a₃ * s ^ 2 + a₄ * s ^ 3)
      (a₂ + 2 * a₃ * s + 3 * a₄ * s ^ 2) s := by
    refine ((((hi.const_mul a₂).const_add a₁).add ((hi.pow 2).const_mul a₃)).add
      ((hi.pow 3).const_mul a₄)).congr_deriv ?_
    simp; ring
  have p2 : HasDerivAt (fun s : ℝ => b₀ / s + b₁ + b₂ * s - a₄ * s ^ 2)
      (-b₀ / s ^ 2 + b₂ - 2 * a₄ * s) s := by
    refine (((((hasDerivAt_const s b₀).div hi h0.ne').add_const b₁).add (hi.const_mul b₂)).sub
      ((hi.pow 2).const_mul a₄)).congr_deriv ?_
    simp; ring
  refine (((p1.mul d1).div (d2.mul d3) (mul_pos hr hq).ne').add
    ((p2.mul d1).div d3 hq.ne')).congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- The rewriting of the integrands over the denominators `r³ w q²` and `s w q²`. -/
theorem pole_form (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) (a b c d e f x : ℝ) :
    x / (rootR K L s ^ 3 * denQ K L s ^ 2) / rootW s - (a * (2 / (s * rootW s)) +
      b * (1 / (rootR K L s * rootW s)) + c * ((sumN K L s - rootR K L s) / rootW s) +
      d * ((sumN K L s / rootR K L s - 1) / rootW s) +
      e * (s / (rootR K L s * rootW s * denQ K L s)) +
      f * (1 / (rootR K L s * rootW s * denQ K L s))) =
    (x - b * rootR K L s ^ 2 * denQ K L s ^ 2 + c * (rootR K L s ^ 2) ^ 2 * denQ K L s ^ 2 -
      d * sumN K L s * rootR K L s ^ 2 * denQ K L s ^ 2 -
      (e * s + f) * rootR K L s ^ 2 * denQ K L s) /
        (rootR K L s ^ 3 * rootW s * denQ K L s ^ 2) +
      (-(2 * a * s * denQ K L s ^ 2) - (c * sumN K L s - d) * s ^ 2 * denQ K L s ^ 2) /
        (s ^ 2 * rootW s * denQ K L s ^ 2) := by
  have h0 : 0 < s := by linarith
  have hr := rootR_pos hK hL h0
  have hw := rootW_pos hs
  have hq := denQ_pos hK hL h0
  field_simp
  ring

/-! ### The coefficients -/

/-- The common factor of all coefficients. -/
noncomputable def facQ (K L : ℝ) : ℝ :=
  1 / (2 * K * L * (K + 4) * (K - L) * (K + L + 4) * lam K L)

/-- The coefficient of `F`, up to the common factor. -/
def polF (K L : ℝ) : ℝ := K ^ 2 + 8 * K * L + 8 * K - L ^ 2 + 16 * L + 16

/-- The coefficient of `E`, up to the common factor. -/
def polE (K L : ℝ) : ℝ := -2 * L * (3 * K ^ 3 + 15 * K ^ 2 * L + 18 * K ^ 2 - 3 * K * L ^ 2 +
  32 * K * L + 32 * K + L ^ 3 + 14 * L ^ 2 + 48 * L + 32)

/-- The certificate coefficient of `w / (r q)`, up to the common factor. -/
def polA₁ (K L : ℝ) : ℝ := -(K - L) ^ 3 *
  (2 * K ^ 2 * L - K ^ 2 - 2 * K * L ^ 2 - 8 * K - 7 * L ^ 2 - 16 * L - 16)

/-- The certificate coefficient of `s w / (r q)`, up to the common factor. -/
def polA₂ (K L : ℝ) : ℝ := K ^ 4 * L + 3 * K ^ 4 + 19 * K ^ 3 * L ^ 2 + 58 * K ^ 3 * L +
  24 * K ^ 3 + 15 * K ^ 2 * L ^ 3 + 112 * K ^ 2 * L ^ 2 + 208 * K ^ 2 * L + 48 * K ^ 2 -
  3 * K * L ^ 4 + 62 * K * L ^ 3 + 200 * K * L ^ 2 + 160 * K * L - 11 * L ^ 4 + 16 * L ^ 3 +
  48 * L ^ 2

/-- The certificate coefficient of `s² w / (r q)`, up to the common factor. -/
def polA₃ (K L : ℝ) : ℝ := K ^ 3 * L + 3 * K ^ 3 + 8 * K ^ 2 * L ^ 2 + 45 * K ^ 2 * L +
  24 * K ^ 2 - K * L ^ 3 + 45 * K * L ^ 2 + 136 * K * L + 48 * K - 5 * L ^ 3 + 48 * L ^ 2 + 80 * L

/-- The coefficient of `1`, up to the common factor. -/
def polOne (K L : ℝ) : ℝ := 2 * L * (K + L + 4) * (5 * K - L + 4)

/-- The certificate coefficient of `w / q`, up to the common factor. -/
def polB₁ (K L : ℝ) : ℝ := -(K ^ 4 + 10 * K ^ 3 * L ^ 2 + 26 * K ^ 3 * L + 8 * K ^ 3 +
  8 * K ^ 2 * L ^ 3 + 68 * K ^ 2 * L ^ 2 + 96 * K ^ 2 * L + 16 * K ^ 2 - 2 * K * L ^ 4 +
  22 * K * L ^ 3 + 104 * K * L ^ 2 + 32 * K * L - 5 * L ^ 4 + 16 * L ^ 3 + 80 * L ^ 2)

/-- The certificate coefficient of `s w / q`, up to the common factor. -/
def polB₂ (K L : ℝ) : ℝ := -(K ^ 3 * L + 2 * K ^ 3 + 8 * K ^ 2 * L ^ 2 + 36 * K ^ 2 * L +
  16 * K ^ 2 - K * L ^ 3 + 38 * K * L ^ 2 + 112 * K * L + 32 * K - 4 * L ^ 3 + 32 * L ^ 2 + 64 * L)

/-- The coefficient of `Q`, up to the common factor. -/
noncomputable def polQ (K L : ℝ) : ℝ :=
  -2 * L * (K - L) * lam K L * (2 * K ^ 2 + 2 * K * L + 13 * K + 5 * L + 16)

/-- The part of the identity without the root `r`. -/
theorem poly_even (K L s q : ℝ) (hq : q = (s + K + L) ^ 2 - 4 * K * L + s * K * L) :
    -(2 * polOne K L * s * q ^ 2) - polF K L * (s - 2) * s ^ 2 * q ^ 2 =
      ((K - L) ^ 2 * polOne K L + polB₂ K L * s ^ 2 - 2 * polF K L * s ^ 3) *
        (s * (s - 4)) * q +
      s * (-(K - L) ^ 2 * polOne K L + polB₁ K L * s + polB₂ K L * s ^ 2 - polF K L * s ^ 3) *
        ((s - 2) * q - s * (s - 4) * (2 * (s + K + L) + K * L)) := by
  subst hq
  unfold polOne polF polB₁ polB₂
  ring

/-- The part of the identity with the root `r`. -/
theorem poly_odd (K L s q R : ℝ) (hR : R = (s + K + L) ^ 2 - 4 * K * L)
    (hq : q = (s + K + L) ^ 2 - 4 * K * L + s * K * L) :
    -(2 * K * L * (K + 4) * (K - L) * (K + L + 4) * lam K L *
        (s * ((s + K - L) * q + (2 * (s + K - L) + s * L) * R))) -
      polE K L * R * q ^ 2 + polF K L * R ^ 2 * q ^ 2 -
      (K + L + 2) * polF K L * (s + K + L) * R * q ^ 2 -
      (polQ K L * s + -2 * L * (K - L) ^ 3 * lam K L) * R * q =
    (polA₂ K L + 2 * polA₃ K L * s + 3 * polF K L * s ^ 2) * (s * (s - 4)) * R * q +
      (polA₁ K L + polA₂ K L * s + polA₃ K L * s ^ 2 + polF K L * s ^ 3) *
        ((s - 2) * R * q - s * (s - 4) * (s + K + L) * q -
          s * (s - 4) * (2 * (s + K + L) + K * L) * R) := by
  subst hq hR
  unfold polQ polF polE polA₁ polA₂ polA₃ lam
  ring

/-! ### The derivative of `Q` -/

theorem facQ_mul (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    facQ K L * (2 * K * L * (K + 4) * (K - L) * (K + L + 4) * lam K L) = 1 := by
  have h1 := (lam_pos hK hL).ne'
  have h2 := sub_ne_zero.2 hKL
  unfold facQ
  field_simp

/-- **The derivative of `Q` in `K`.** -/
theorem hasDerivAt_funQ (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (he : Elementary K L) :
    HasDerivAt (fun K => funQ K L)
      ((5 * K - L + 4) / (K * (K + 4) * (K - L) * lam K L) -
        2 * (K + 3 * L + 4) * (2 * K ^ 2 + 5 * K + L + 4) /
          (K * (K + 4) * (K - L) * (K + L + 4) * lam K L) * funE K L +
        (K ^ 2 + 8 * K * L + 8 * K - L ^ 2 + 16 * L + 16) /
          (2 * K * L * (K + 4) * (K - L) * (K + L + 4) * lam K L) * funF K L +
        (K ^ 3 + 8 * K ^ 2 * L + 4 * K ^ 2 - K * L ^ 2 + 10 * K * L + 2 * L ^ 2 + 8 * L) /
          (2 * K ^ 2 * L * (K + 4) * (K - L) * lam K L) * funN K L -
        (2 * K ^ 2 + K * L + 10 * K + 2 * L + 8) / (K * (K + 4) * (K + L + 4)) * funQ K L) K := by
  obtain ⟨hi, hd⟩ := hasDerivAt_funQ_int hK hL
  have hf := facQ_mul hK hL hKL
  set κ := facQ K L with hκ
  have hv := (((((val_one.smul (κ * polOne K L)).add
    ((val_funE hK.le hL.le).smul (κ * polE K L))).add
    ((val_funF hK.le hL.le).smul (κ * polF K L))).add
    ((val_funN hK.le hL.le).smul (κ * ((K + L + 2) * polF K L)))).add
    ((val_funQ hK.le hL.le).smul (κ * polQ K L))).add
    ((val_funY hK.le hL.le).smul (κ * (-2 * L * (K - L) ^ 3 * lam K L)))
  refine hd.congr_deriv ((Val.of_cert hi hv
    (c := certQ K L (κ * polA₁ K L) (κ * polA₂ K L) (κ * polA₃ K L) (κ * polF K L)
      (-(κ * ((K - L) ^ 2 * polOne K L))) (κ * polB₁ K L) (κ * polB₂ K L))
    (fun s hs => ?_) (continuousAt_certQ hK.le hL.le _ _ _ _ _ _ _)
    (certQ_four _ _ _ _ _ _ _ _ _) (tendsto_certQ hK.le hL.le ?_)).2.trans ?_)
  · refine (hasDerivAt_certQ hK.le hL.le _ _ _ _ _ _ _ hs).congr_deriv ?_
    rw [← neg_div, pole_form hK.le hL.le hs]
    have h0 : (0 : ℝ) ≤ s := by linarith
    have hR := rootR_sq hK.le hL.le h0
    have hq := denQ_eq hK.le hL.le h0
    have hn : sumN K L s = s + K + L := rfl
    have e1 := poly_odd K L s _ _ hR hq
    have e2 := poly_even K L s _ hq
    rw [rootW_sq hs.le, hn]
    congr 2
    · linear_combination -κ * e1 - (s * ((s + K - L) * denQ K L s +
        (2 * (s + K - L) + s * L) * rootR K L s ^ 2)) * hf
    · linear_combination -κ * e2
  · unfold polA₃ polB₂ polF
    ring
  · have hm := he.mixed
    have h1 := (lam_pos hK hL).ne'
    have h2 := sub_ne_zero.2 hKL
    have h3 : κ * (-2 * L * (K - L) ^ 3 * lam K L) * funY K L =
        -(1 / (K ^ 2 * L * (K + 4) * (K + L + 4))) *
          (K * L * ((K - L) ^ 2 * funY K L)) := by
      rw [hκ, facQ]; field_simp
    have h4 : K * L * ((K - L) ^ 2 * funY K L) = funN K L + K * L * funE K L -
        K * L * (3 * (K + L) + K * L + 8) * funQ K L := by linear_combination -hm
    rw [h3, h4]
    have c1 : κ * polOne K L = (5 * K - L + 4) / (K * (K + 4) * (K - L) * lam K L) := by
      rw [hκ, facQ, polOne]; field_simp
    have c2 : κ * polE K L - 1 / (K * (K + 4) * (K + L + 4)) =
        -(2 * (K + 3 * L + 4) * (2 * K ^ 2 + 5 * K + L + 4) /
          (K * (K + 4) * (K - L) * (K + L + 4) * lam K L)) := by
      rw [hκ, facQ, polE]
      unfold lam at h1 ⊢
      field_simp
      ring
    have c3 : κ * polF K L = (K ^ 2 + 8 * K * L + 8 * K - L ^ 2 + 16 * L + 16) /
          (2 * K * L * (K + 4) * (K - L) * (K + L + 4) * lam K L) := by
      rw [hκ, facQ, polF]; field_simp
    have c4 : κ * ((K + L + 2) * polF K L) - 1 / (K ^ 2 * L * (K + 4) * (K + L + 4)) =
        (K ^ 3 + 8 * K ^ 2 * L + 4 * K ^ 2 - K * L ^ 2 + 10 * K * L + 2 * L ^ 2 + 8 * L) /
          (2 * K ^ 2 * L * (K + 4) * (K - L) * lam K L) := by
      rw [hκ, facQ, polF]
      unfold lam at h1 ⊢
      field_simp
      ring
    have c5 : κ * polQ K L + (3 * (K + L) + K * L + 8) / (K * (K + 4) * (K + L + 4)) =
        -((2 * K ^ 2 + K * L + 10 * K + 2 * L + 8) / (K * (K + 4) * (K + L + 4))) := by
      rw [hκ, facQ, polQ]
      field_simp
      ring
    have c6 : 1 / (K ^ 2 * L * (K + 4) * (K + L + 4)) * (K * L) =
        1 / (K * (K + 4) * (K + L + 4)) := by field_simp
    linear_combination c1 + funE K L * c2 + funF K L * c3 + funN K L * c4 + funQ K L * c5 +
      (-funE K L + (3 * (K + L) + K * L + 8) * funQ K L) * c6

end QED.FourLoop.DressedLoop.Num.Flow

end
