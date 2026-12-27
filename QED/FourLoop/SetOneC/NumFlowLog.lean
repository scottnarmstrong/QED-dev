/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumFlowElliptic

/-!
# Group I(c), decimals: the derivative of `A` in `K`

The certificate is `-(s + L - K) / (2 K) * l * (1 / r - 1 / n)`. It removes the logarithm from the
derivative and vanishes at both ends. What remains are integrals without logarithm, three of which
are elementary; their values enter through the hypothesis `Elementary`, which is proved for all
positive `K` and `L` as `elementary` in NumFlow.lean.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Flow

variable {K L s : ℝ}

/-- The integral `∫ 1 / (r w q) ds`. -/
noncomputable def funY (K L : ℝ) : ℝ :=
  ∫ s in Ioi (4 : ℝ), 1 / (rootR K L s * rootW s * denQ K L s)

/-- The three elementary relations between the integrals over `s`, as a statement. It is proved for
positive `K` and `L` as `elementary` in NumFlow.lean. -/
structure Elementary (K L : ℝ) : Prop where
  /-- The integral of the derivative of `l - 2 artanh (w / s)`. -/
  mixed : funN K L = K * L * (-funE K L + (K - L) ^ 2 * funY K L +
    (3 * (K + L) + K * L + 8) * funQ K L)
  /-- The integral `∫ s / (w q) ds`. -/
  first : ∫ s in Ioi (4 : ℝ), s / (rootW s * denQ K L s) = (loopJ K + loopJ L) / (K + L + 4)
  /-- The integral `∫ 1 / (w q) ds`. -/
  zeroth : K ≠ L → ∫ s in Ioi (4 : ℝ), 1 / (rootW s * denQ K L s) =
    ((K + 2) * loopJ K - (L + 2) * loopJ L) / (2 * (K - L) * (K + L + 4))

theorem funY_comm (K L : ℝ) : funY K L = funY L K := by
  unfold funY; simp only [rootR_comm K L, denQ_comm K L]

theorem Elementary.symm (h : Elementary K L) : Elementary L K where
  mixed := by
    rw [funN_comm, h.mixed, funE_comm L K, funQ_comm L K, funY_comm L K]; ring
  first := by
    simp only [denQ_comm L K]
    rw [h.first]; congr 1 <;> ring
  zeroth hKL := by
    simp only [denQ_comm L K]
    have h1 := sub_ne_zero.2 hKL
    have h2 := sub_ne_zero.2 hKL.symm
    rw [h.zeroth hKL.symm]
    rw [show (K + 2) * loopJ K - (L + 2) * loopJ L =
      -((L + 2) * loopJ L - (K + 2) * loopJ K) by ring,
      show 2 * (K - L) * (K + L + 4) = -(2 * (L - K) * (L + K + 4)) by ring, neg_div_neg_eq]

theorem val_funY (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Val (fun s => 1 / (rootR K L s * rootW s * denQ K L s)) (funY K L) :=
  val_of_integrableOn (integrableOn_thirdKind hK hL)

theorem Elementary.val_first (h : Elementary K L) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Val (fun s => s / (rootW s * denQ K L s)) ((loopJ K + loopJ L) / (K + L + 4)) :=
  ⟨integrableOn_denQ hK hL, h.first⟩

theorem Elementary.val_zeroth (h : Elementary K L) (hK : 0 ≤ K) (hL : 0 ≤ L) (hKL : K ≠ L) :
    Val (fun s => 1 / (rootW s * denQ K L s))
      (((K + 2) * loopJ K - (L + 2) * loopJ L) / (2 * (K - L) * (K + L + 4))) :=
  ⟨integrableOn_denQ' hK hL, h.zeroth hKL⟩

theorem tendsto_ratioN (K L : ℝ) : Tendsto (fun s => s / sumN K L s) atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => (1 + (K + L) * s⁻¹)⁻¹) atTop (𝓝 1) := by
    have := (tendsto_inv_atTop_zero.const_mul (K + L)).const_add 1
    simpa using this.inv₀ (by simp)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s h0
  rw [show 1 + (K + L) * s⁻¹ = sumN K L s / s by unfold sumN; field_simp; ring, inv_div]

theorem tendsto_sumN_sub (hK : 0 ≤ K) (hL : 0 ≤ L) :
    Tendsto (fun s => sumN K L s - rootR K L s) atTop (𝓝 0) := by
  have := (tendsto_rootR_sub hK hL).const_sub (K + L)
  rw [sub_self] at this
  exact this.congr fun s => by unfold sumN; ring

/-- The certificate for the derivative of `A`. -/
noncomputable def certA (K L s : ℝ) : ℝ :=
  -((s + L - K) / (2 * K)) * (logL K L s * (1 / rootR K L s - 1 / sumN K L s))

theorem tendsto_certA (hK : 0 < K) (hL : 0 ≤ L) : Tendsto (certA K L) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => 1 + (L - K) * s⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (L - K)).const_add 1
  have h := ((((h1.mul (tendsto_logL_div hK.le hL)).mul (tendsto_ratioR hK.le hL)).mul
    (tendsto_ratioN K L)).mul (tendsto_sumN_sub hK.le hL)).const_mul (-(1 / (2 * K)))
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s h0
  have hr := rootR_pos hK.le hL h0
  have hn := sumN_pos hK.le hL h0
  unfold certA
  field_simp
  ring

theorem continuousAt_certA (hK : 0 ≤ K) (hL : 0 ≤ L) : ContinuousAt (certA K L) 4 := by
  have hr := (rootR_pos hK hL (by norm_num : (0 : ℝ) < 4)).ne'
  have hn := (sumN_pos hK hL (by norm_num : (0 : ℝ) < 4)).ne'
  have h1 := (continuous_rootR K L).continuousAt (x := 4)
  have h2 := (continuous_sumN K L).continuousAt (x := 4)
  have h3 : ContinuousAt (fun s : ℝ => -((s + L - K) / (2 * K))) 4 := by fun_prop
  exact h3.mul ((continuousAt_logL_four hK hL).mul
    ((continuousAt_const.div h1 hr).sub (continuousAt_const.div h2 hn)))

/-- The derivative of the certificate leaves a remainder without logarithm. -/
theorem hasDerivAt_certA (hK : 0 < K) (hL : 0 ≤ L) (hs : 4 < s) :
    HasDerivAt (certA K L) (-(L * rootW s * (s + L - K)) / (denQ K L s * rootR K L s) *
        (1 / rootR K L s - 1 / sumN K L s) +
        logL K L s * (1 / sumN K L s ^ 2 - (s + K - L) / rootR K L s ^ 3) -
      (s + L - K) * (sumN K L s - rootR K L s) / (2 * K * denQ K L s * rootW s)) s := by
  have h0 : 0 < s := by linarith
  have hr := rootR_pos hK.le hL h0
  have hn := sumN_pos hK.le hL h0
  have hq := denQ_pos hK.le hL h0
  have hw := rootW_pos hs
  have d1 : HasDerivAt (fun s : ℝ => -((s + L - K) / (2 * K))) (-(1 / (2 * K))) s :=
    ((((hasDerivAt_id s).add_const L).sub_const K).div_const (2 * K)).neg
  have d2 := ((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_rootR hK.le hL h0) hr.ne').sub
    ((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_sumN K L s) hn.ne')
  refine (d1.mul ((hasDerivAt_logL hK.le hL hs).mul d2)).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
  have hr2 := rootR_sq hK.le hL h0.le
  have hns : sumN K L s = s + K + L := rfl
  have e1 : -(1 / (2 * K)) * (1 / rootR K L s - 1 / sumN K L s) + -((s + L - K) / (2 * K)) *
      ((0 * rootR K L s - 1 * (sumN K L s / rootR K L s)) / rootR K L s ^ 2 -
        (0 * sumN K L s - 1 * 1) / sumN K L s ^ 2) =
      1 / sumN K L s ^ 2 - (s + K - L) / rootR K L s ^ 3 := by
    have a1 : -(1 / (2 * K)) * (1 / rootR K L s) + -((s + L - K) / (2 * K)) *
        ((0 * rootR K L s - 1 * (sumN K L s / rootR K L s)) / rootR K L s ^ 2) =
        -((s + K - L) / rootR K L s ^ 3) := by
      rw [hns]
      field_simp
      linear_combination -hr2
    have a2 : -(1 / (2 * K)) * (1 / sumN K L s) + -((s + L - K) / (2 * K)) *
        ((0 * sumN K L s - 1 * 1) / sumN K L s ^ 2) = -(1 / sumN K L s ^ 2) := by
      field_simp
      rw [hns]
      ring
    linear_combination a1 - a2
  have e2 : -((s + L - K) / (2 * K)) * ((sumN K L s * rootR K L s ^ 2 +
      2 * K * L * rootW s ^ 2) / (denQ K L s * rootR K L s * rootW s) *
        (1 / rootR K L s - 1 / sumN K L s)) =
      -(L * rootW s * (s + L - K)) / (denQ K L s * rootR K L s) *
        (1 / rootR K L s - 1 / sumN K L s) -
      (s + L - K) * (sumN K L s - rootR K L s) / (2 * K * denQ K L s * rootW s) := by
    field_simp
    ring
  linear_combination logL K L s * e1 + e2

/-- **The derivative of `A` in `K`.** -/
theorem hasDerivAt_funA (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (he : Elementary K L) :
    HasDerivAt (fun K => funA K L)
      (-(funN K L / K) + funE K L + L * (L + 4) * funQ K L - loopJ K / 2) K := by
  obtain ⟨hi, hd⟩ := hasDerivAt_funA_int hK hL
  have hK0 := hK.ne'
  have hS : K + L + 4 ≠ 0 := by positivity
  have hs' : K - L ≠ 0 := sub_ne_zero.2 hKL
  have hv : Val (fun s => (s + L - K) * (sumN K L s - rootR K L s) /
      (2 * K * denQ K L s * rootW s))
      (-(funN K L / K) + funE K L + L * (L + 4) * funQ K L - loopJ K / 2) := by
    have hv := (((((((val_funN hK.le hL.le).smul (-(1 / (2 * K)))).add
      ((val_funE hK.le hL.le).smul (1 + L / 2))).add
      ((val_funQ hK.le hL.le).smul (L * (L + 4) - L * (3 * (K + L) + K * L + 8) / 2))).add
      ((val_funY hK.le hL.le).smul (-(L * (K - L) ^ 2 / 2)))).add
      ((he.val_first hK.le hL.le).smul (-((L + 2) / 2)))).add
      ((he.val_zeroth hK.le hL.le hKL).smul (L - K)))
    refine (hv.congr fun s hs => ?_).eq ?_
    · have h0 : 0 < s := by linarith
      have hr := rootR_pos hK.le hL.le h0
      have hq := denQ_pos hK.le hL.le h0
      have hw := rootW_pos hs
      have hr2 := rootR_sq hK.le hL.le h0.le
      have hq2 := denQ_eq hK.le hL.le h0.le
      have hns : sumN K L s = s + K + L := rfl
      field_simp
      rw [hns]
      generalize rootR K L s = r at *
      generalize denQ K L s = q at *
      subst hq2
      linear_combination -(s + L - K) * hr2
    · have j : -((L + 2) / 2) * ((loopJ K + loopJ L) / (K + L + 4)) + (L - K) *
          (((K + 2) * loopJ K - (L + 2) * loopJ L) / (2 * (K - L) * (K + L + 4))) =
          -(loopJ K / 2) := by
        field_simp
        ring
      have hm : funN K L / (2 * K) = L / 2 * (-funE K L + (K - L) ^ 2 * funY K L +
          (3 * (K + L) + K * L + 8) * funQ K L) := by
        rw [he.mixed]; field_simp
      have hn : funN K L / K = 2 * (funN K L / (2 * K)) := by field_simp
      linear_combination j + hm - hn
  refine hd.congr_deriv (Val.of_cert hi hv (fun s hs => hasDerivAt_certA hK hL.le hs)
    (continuousAt_certA hK.le hL.le) ?_ (tendsto_certA hK hL.le)).2
  rw [certA, logL_four]; ring

end QED.FourLoop.DressedLoop.Num.Flow

end
