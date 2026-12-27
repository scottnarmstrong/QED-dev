/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumFlow
public import QED.FourLoop.SetOneC.NumRelMain

/-!
# Group I(c), decimals: the kernel in terms of the inner functions

The integral over `s` of the kernel is a combination of `1`, `loopJ` and the five inner functions,
for all `K, L > 0`. With `m = s - 3 (K + L) + 8` the certificate is
`4 l (m (n - r) - 2 K L) / (K L) + 6 w (n - r) / (K L) - 12 w / s`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num

variable {K L s : ℝ}

/-- The integrand of the kernel, with `g = 1 / (n + r)`:
`l (g / r) (64 (K + L - 2) + 64 (4 - (K + L)²) / n - 64 K L g) + 16 (w / s) (2 g - 1 / s) +
32 (2 - K) (2 - L) (w / s) s g / q`. -/
noncomputable def kernelIntegrand (K L s : ℝ) : ℝ :=
  logL K L s * (1 / (sumN K L s + rootR K L s) / rootR K L s) *
      (64 * (K + L - 2) + 64 * (4 - (K + L) ^ 2) / sumN K L s -
        64 * K * L * (1 / (sumN K L s + rootR K L s))) +
    16 * (rootW s / s) * (2 * (1 / (sumN K L s + rootR K L s)) - 1 / s) +
    32 * (2 - K) * (2 - L) * (rootW s / s) * s * (1 / (sumN K L s + rootR K L s)) / denQ K L s

namespace Flow

/-! ### Integrability -/

theorem abs_kernelIntegrand_le (hK : 0 < K) (hL : 0 < L) (hs : 4 < s) :
    |kernelIntegrand K L s| ≤ (2 * (1 + (K + L) / 4) * (64 * (K + L + 2) +
      64 * (4 + (K + L) ^ 2) + 64 * K * L) + 16 * (2 * (K + L)) + 32 * |(2 - K) * (2 - L)|) *
        (√s / s ^ 2) := by
  have h0 : 0 < s := by linarith
  have hr := rootR_pos hK.le hL.le h0
  have hn := sumN_pos hK.le hL.le h0
  have hq := denQ_pos hK.le hL.le h0
  have hrs := le_rootR hK.le hL.le h0.le
  have hrn := rootR_le hK.le hL.le h0.le
  have hsq := sq_le_denQ' hK.le hL.le h0
  have hs1 : 1 ≤ √s := by rw [one_le_sqrt]; linarith
  have hw := rootW_nonneg s
  have hβ : rootW s / s ≤ 1 := (div_le_one h0).2 (rootW_le h0.le)
  have hβ0 : 0 ≤ rootW s / s := by positivity
  have hl0 := logL_nonneg hK.le hL.le hs.le
  have hl := logL_le hK.le hL.le hs.le
  have hKL := mul_pos hK hL
  set g := 1 / (sumN K L s + rootR K L s) with hg
  have hg0 : 0 < g := by positivity
  have hg1 : g ≤ 1 / s := one_div_le_one_div_of_le h0 (by linarith)
  have hg2 : g ≤ 1 := hg1.trans ((div_le_one h0).2 (by linarith))
  have hi : 1 / s ^ 2 ≤ √s / s ^ 2 := div_le_div_of_nonneg_right hs1 (by positivity)
  have a1 : |64 * (K + L - 2) + 64 * (4 - (K + L) ^ 2) / sumN K L s - 64 * K * L * g| ≤
      64 * (K + L + 2) + 64 * (4 + (K + L) ^ 2) + 64 * K * L := by
    have b1 : |64 * (K + L - 2)| ≤ 64 * (K + L + 2) := by
      rw [abs_le]; constructor <;> linarith
    have b2 : |64 * (4 - (K + L) ^ 2) / sumN K L s| ≤ 64 * (4 + (K + L) ^ 2) := by
      rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
      have c1 : |64 * (4 - (K + L) ^ 2)| ≤ 64 * (4 + (K + L) ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (K + L)]
      exact c1.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    have b3 : |64 * K * L * g| ≤ 64 * K * L := by
      rw [abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hg2
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)
  have a2 : g / rootR K L s ≤ 1 / s ^ 2 := by
    calc g / rootR K L s ≤ 1 / s / s := div_le_div₀ (by positivity) hg1 h0 hrs
      _ = 1 / s ^ 2 := by field_simp
  have a3 : |2 * g - 1 / s| ≤ 2 * (K + L) * (1 / s ^ 2) := by
    have e : 2 * g - 1 / s = -((sumN K L s + rootR K L s - 2 * s) * (g / s)) := by
      rw [hg]; field_simp; ring
    have hd : 0 ≤ sumN K L s + rootR K L s - 2 * s := by linarith
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    refine mul_le_mul (by unfold sumN at *; linarith) ?_ (by positivity) (by positivity)
    calc g / s ≤ 1 / s / s := div_le_div_of_nonneg_right hg1 h0.le
      _ = 1 / s ^ 2 := by field_simp
  have a4 : |32 * (2 - K) * (2 - L) * (rootW s / s) * s * g / denQ K L s| ≤
      32 * |(2 - K) * (2 - L)| * (1 / s ^ 2) := by
    have e : 32 * (2 - K) * (2 - L) * (rootW s / s) * s * g / denQ K L s =
        32 * ((2 - K) * (2 - L)) * (rootW s / s * (s * g) * (1 / denQ K L s)) := by ring
    have c1 : s * g ≤ 1 := by
      calc s * g ≤ s * (1 / s) := mul_le_mul_of_nonneg_left hg1 h0.le
        _ = 1 := by field_simp
    rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * 1 * (1 / s ^ 2) := mul_le_mul (mul_le_mul hβ c1 (by positivity) zero_le_one)
          (one_div_le_one_div_of_le (by positivity) hsq) (by positivity) (by norm_num)
      _ = _ := by ring
  set M := 64 * (K + L + 2) + 64 * (4 + (K + L) ^ 2) + 64 * K * L with hM
  have hM0 : 0 ≤ M := by positivity
  have t1 : |logL K L s * (g / rootR K L s) * (64 * (K + L - 2) +
      64 * (4 - (K + L) ^ 2) / sumN K L s - 64 * K * L * g)| ≤
      2 * (1 + (K + L) / 4) * M * (√s / s ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ logL K L s * (g / rootR K L s))]
    calc _ ≤ 2 * (1 + (K + L) / 4) * √s * (1 / s ^ 2) * M :=
          mul_le_mul (mul_le_mul hl a2 (by positivity) (by positivity)) a1 (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have t2 : |16 * (rootW s / s) * (2 * g - 1 / s)| ≤ 16 * (2 * (K + L)) * (√s / s ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 16 * 1 * (2 * (K + L) * (1 / s ^ 2)) :=
          mul_le_mul (by linarith) a3 (abs_nonneg _) (by norm_num)
      _ = 16 * (2 * (K + L)) * (1 / s ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  have t3 := a4.trans (mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ 32 * |(2 - K) * (2 - L)|))
  calc |kernelIntegrand K L s| ≤ _ :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)
    _ = _ := by ring

theorem integrableOn_kernel (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (kernelIntegrand K L) (Ioi 4) :=
  integrableOn_of_sqrt (by unfold kernelIntegrand; fun_prop) _
    fun _ hs => abs_kernelIntegrand_le hK hL hs

/-! ### The certificate -/

/-- The certificate for the kernel. -/
noncomputable def certT (K L s : ℝ) : ℝ :=
  logL K L s * (4 * ((s - 3 * (K + L) + 8) * (sumN K L s - rootR K L s) - 2 * K * L) / (K * L)) +
    6 / (K * L) * (rootW s * (sumN K L s - rootR K L s)) - 12 * (rootW s / s)

theorem certT_four (K L : ℝ) : certT K L 4 = 0 := by simp [certT, logL_four, rootW_four]

theorem continuousAt_certT (hK : 0 ≤ K) (hL : 0 ≤ L) : ContinuousAt (certT K L) 4 := by
  have h1 := (continuous_rootR K L).continuousAt (x := 4)
  have h2 := (continuous_sumN K L).continuousAt (x := 4)
  have h3 := continuous_rootW.continuousAt (x := 4)
  have h4 : ContinuousAt (fun s => 4 * ((s - 3 * (K + L) + 8) * (sumN K L s - rootR K L s) -
      2 * K * L) / (K * L)) 4 := by fun_prop
  exact (((continuousAt_logL_four hK hL).mul h4).add (continuousAt_const.mul
    (h3.mul (h2.sub h1)))).sub (continuousAt_const.mul
      (h3.div continuousAt_id (by norm_num)))

theorem sub_eq_div (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) :
    sumN K L s - rootR K L s = 4 * K * L / (sumN K L s + rootR K L s) := by
  have hr := rootR_pos hK hL hs
  have hn := sumN_pos hK hL hs
  rw [eq_div_iff (by positivity)]
  have := rootR_sq hK hL hs.le
  unfold sumN at *
  linear_combination -this

theorem tendsto_certT (hK : 0 < K) (hL : 0 < L) : Tendsto (certT K L) atTop (𝓝 0) := by
  have hrs := tendsto_rootR_sub hK.le hL.le
  have hi : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hg : Tendsto (fun s => (2 + ((K + L) + (rootR K L s - s)) * s⁻¹)⁻¹) atTop (𝓝 (1 / 2)) := by
    have := (((hrs.const_add (K + L)).mul hi).const_add 2).inv₀ (by simp)
    simpa using this
  have h1 := ((tendsto_logL_div hK.le hL.le).mul hg).mul
    ((hrs.const_add (7 * (K + L) - 16)).const_mul (-8))
  have h2 := ((tendsto_ratioW.mul hg).const_mul 24).sub (tendsto_ratioW.const_mul 12)
  have h3 := h1.add h2
  have h4 : (0 * (1 / 2) * (-8 * (7 * (K + L) - 16 + (K + L))) +
      (24 * (1 * (1 / 2)) - 12 * 1) : ℝ) = 0 := by ring
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s h0
  have hr := rootR_pos hK.le hL.le h0
  have hn := sumN_pos hK.le hL.le h0
  have hp : 0 < sumN K L s + rootR K L s := by positivity
  have e : (2 + ((K + L) + (rootR K L s - s)) * s⁻¹)⁻¹ = s / (sumN K L s + rootR K L s) := by
    rw [show 2 + ((K + L) + (rootR K L s - s)) * s⁻¹ = (sumN K L s + rootR K L s) / s by
      unfold sumN; field_simp; ring, inv_div]
  unfold certT
  rw [e, sub_eq_div hK.le hL.le h0]
  field_simp
  unfold sumN
  ring

theorem hasDerivAt_certT (hK : 0 < K) (hL : 0 < L) (hs : 4 < s) :
    HasDerivAt (certT K L)
      ((sumN K L s * rootR K L s ^ 2 + 2 * K * L * rootW s ^ 2) /
          (denQ K L s * rootR K L s * rootW s) *
          (4 * ((s - 3 * (K + L) + 8) * (sumN K L s - rootR K L s) - 2 * K * L) / (K * L)) +
        logL K L s * (4 * (sumN K L s - rootR K L s +
          (s - 3 * (K + L) + 8) * (1 - sumN K L s / rootR K L s)) / (K * L)) +
        6 / (K * L) * ((s - 2) / rootW s * (sumN K L s - rootR K L s) +
          rootW s * (1 - sumN K L s / rootR K L s)) - 12 * (2 / (s * rootW s))) s := by
  have h0 : 0 < s := by linarith
  have dr := (hasDerivAt_sumN K L s).sub (hasDerivAt_rootR hK.le hL.le h0)
  have dm : HasDerivAt (fun s : ℝ => s - 3 * (K + L) + 8) 1 s :=
    ((hasDerivAt_id s).sub_const _).add_const _
  have d1 := (((dm.mul dr).sub_const (2 * K * L)).const_mul 4).div_const (K * L)
  refine ((((hasDerivAt_logL hK.le hL.le hs).mul d1).add
    (((hasDerivAt_rootW hs).mul dr).const_mul (6 / (K * L)))).sub
      ((hasDerivAt_ratioW hs).const_mul 12)).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring

/-! ### The coefficients after elimination of `loopJ` -/

/-- The coefficient of `∫ s / (w q) ds`, times `K L`. -/
def polP (K L : ℝ) : ℝ := 4 * (3 * K ^ 3 * L ^ 3 + 10 * K ^ 3 * L ^ 2 + 4 * K ^ 3 * L - 4 * K ^ 3 +
  10 * K ^ 2 * L ^ 3 + 36 * K ^ 2 * L ^ 2 + 4 * K ^ 2 * L - 8 * K ^ 2 + 4 * K * L ^ 3 +
  4 * K * L ^ 2 - 16 * K * L + 32 * K - 4 * L ^ 3 - 8 * L ^ 2 + 32 * L)

/-- The coefficient of `∫ 1 / (w q) ds`, times `K L / (K - L)²`. -/
def polP₀ (K L : ℝ) : ℝ := 4 * (3 * K ^ 2 * L ^ 2 + 4 * K ^ 2 * L - 4 * K ^ 2 + 4 * K * L ^ 2 +
  8 * K * L - 8 * K - 4 * L ^ 2 - 8 * L + 32)

/-- The coefficient of `N`, times `K L`, when `∫ 1 / (r w q) ds` is kept. -/
def polN (K L : ℝ) : ℝ := 2 * (6 * K ^ 2 * L ^ 2 + 14 * K ^ 2 * L - 13 * K ^ 2 + 14 * K * L ^ 2 +
  14 * K * L + 12 * K - 13 * L ^ 2 + 12 * L + 64)

/-- The coefficient of `E`, times `K L`, when `∫ 1 / (r w q) ds` is kept. -/
def polE' (K L : ℝ) : ℝ := -4 * (3 * K ^ 3 * L ^ 3 + 10 * K ^ 3 * L ^ 2 + 4 * K ^ 3 * L -
  4 * K ^ 3 + 10 * K ^ 2 * L ^ 3 + 38 * K ^ 2 * L ^ 2 - 8 * K ^ 2 + 4 * K * L ^ 3 + 40 * K * L +
  32 * K - 4 * L ^ 3 - 8 * L ^ 2 + 32 * L)

/-- The coefficient of `F`, times `K L`. -/
def polF' (K L : ℝ) : ℝ := 2 * (6 * K * L - 11 * K - 11 * L + 34)

/-- The coefficient of `Q` when `∫ 1 / (r w q) ds` is kept. -/
def polQ' (K L : ℝ) : ℝ := 4 * (3 * K ^ 3 * L ^ 3 + 13 * K ^ 3 * L ^ 2 + 11 * K ^ 3 * L -
  4 * K ^ 3 + 13 * K ^ 2 * L ^ 3 + 52 * K ^ 2 * L ^ 2 + 42 * K ^ 2 * L + 8 * K ^ 2 +
  11 * K * L ^ 3 + 42 * K * L ^ 2 - 4 * L ^ 3 + 8 * L ^ 2)

/-- The coefficient of `∫ 1 / (r w q) ds`. -/
def polY (K L : ℝ) : ℝ := 4 * (K - L) ^ 2 * (3 * K ^ 2 * L ^ 2 + 7 * K ^ 2 * L + 7 * K * L ^ 2 +
  18 * K * L + 16 * K + 16 * L - 32)

/-- The part of the identity with even powers of `r`, times `s² q K L`. -/
theorem kernel_even (K L s n q R W : ℝ) (hn : n = s + K + L)
    (hR : R = (s + K + L) ^ 2 - 4 * K * L)
    (hq : q = (s + K + L) ^ 2 - 4 * K * L + s * K * L) (hW : W = s * (s - 4)) :
    (8 * W * s * n - 16 * K * L * W) * q + 8 * (2 - K) * (2 - L) * W * n * s ^ 2 +
        4 * (s - 3 * (K + L) + 8) * (n * R + 2 * K * L * W) * s ^ 2 -
        6 * ((s - 2) * n + W) * s ^ 2 * q + 24 * K * L * s * q -
      (88 * K * L * s * q + polF' K L * n * s ^ 2 * q - polN K L * s ^ 2 * q +
        polP K L * s ^ 3 + polP₀ K L * (K - L) ^ 2 * s ^ 2) = 0 := by
  subst hn hR hq hW
  unfold polF' polN polP polP₀
  ring

/-- The part of the identity with odd powers of `r`, times `s q K L`. -/
theorem kernel_odd (K L s n q R W : ℝ) (hn : n = s + K + L)
    (hR : R = (s + K + L) ^ 2 - 4 * K * L)
    (hq : q = (s + K + L) ^ 2 - 4 * K * L + s * K * L) (hW : W = s * (s - 4)) :
    -(8 * W * R * q) - 8 * (2 - K) * (2 - L) * W * R * s -
        4 * (n * R + 2 * K * L * W) * ((s - 3 * (K + L) + 8) * n - 2 * K * L) * s +
        6 * ((s - 2) * R + W * n) * s * q -
      (polE' K L * s * q - polF' K L * R * s * q + polN K L * n * s * q +
        K * L * (polQ' K L * s + polY K L) * s) = 0 := by
  subst hn hR hq hW
  unfold polF' polN polE' polQ' polY
  ring

/-- The logarithmic part of the identity. -/
theorem kernel_log (hK : 0 < K) (hL : 0 < L) (hs : 4 < s) :
    1 / (sumN K L s + rootR K L s) / rootR K L s *
        (64 * (K + L - 2) + 64 * (4 - (K + L) ^ 2) / sumN K L s -
          64 * K * L * (1 / (sumN K L s + rootR K L s))) =
      tA K L * (1 / rootR K L s - 1 / sumN K L s) +
        4 * (sumN K L s - rootR K L s +
          (s - 3 * (K + L) + 8) * (1 - sumN K L s / rootR K L s)) / (K * L) := by
  have h0 : 0 < s := by linarith
  have hr := rootR_pos hK.le hL.le h0
  have hn := sumN_pos hK.le hL.le h0
  have hg : 1 / (sumN K L s + rootR K L s) =
      (sumN K L s - rootR K L s) / (4 * K * L) := by
    rw [sub_eq_div hK.le hL.le h0]; field_simp
  have hr2 := rootR_sq hK.le hL.le h0.le
  have hs' : s = sumN K L s - (K + L) := by unfold sumN; ring
  have hr3 : rootR K L s ^ 2 = sumN K L s ^ 2 - 4 * K * L := hr2
  rw [hg, tA]
  generalize sumN K L s = n at *
  generalize rootR K L s = r at *
  subst hs'
  field_simp
  ring

/-- The part of the identity without logarithm. -/
theorem kernel_free (hK : 0 < K) (hL : 0 < L) (hs : 4 < s) :
    16 * (rootW s / s) * (2 * (1 / (sumN K L s + rootR K L s)) - 1 / s) +
        32 * (2 - K) * (2 - L) * (rootW s / s) * s * (1 / (sumN K L s + rootR K L s)) /
          denQ K L s -
      ((sumN K L s * rootR K L s ^ 2 + 2 * K * L * rootW s ^ 2) /
          (denQ K L s * rootR K L s * rootW s) *
          (4 * ((s - 3 * (K + L) + 8) * (sumN K L s - rootR K L s) - 2 * K * L) / (K * L)) +
        6 / (K * L) * ((s - 2) / rootW s * (sumN K L s - rootR K L s) +
          rootW s * (1 - sumN K L s / rootR K L s)) - 12 * (2 / (s * rootW s))) =
      44 * (2 / (s * rootW s)) + polE' K L / (K * L) * (1 / (rootR K L s * rootW s)) +
        polF' K L / (K * L) * ((sumN K L s - rootR K L s) / rootW s) +
        polN K L / (K * L) * ((sumN K L s / rootR K L s - 1) / rootW s) +
        polQ' K L * (s / (rootR K L s * rootW s * denQ K L s)) +
        polY K L * (1 / (rootR K L s * rootW s * denQ K L s)) +
        polP K L / (K * L) * (s / (rootW s * denQ K L s)) +
        polP₀ K L * (K - L) ^ 2 / (K * L) * (1 / (rootW s * denQ K L s)) := by
  have h0 : 0 < s := by linarith
  have hr := rootR_pos hK.le hL.le h0
  have hw := rootW_pos hs
  have hq := denQ_pos hK.le hL.le h0
  have hg : 1 / (sumN K L s + rootR K L s) =
      (sumN K L s - rootR K L s) / (4 * K * L) := by
    have hn := sumN_pos hK.le hL.le h0
    rw [sub_eq_div hK.le hL.le h0]; field_simp
  have hr2 := rootR_sq hK.le hL.le h0.le
  have hq2 := denQ_eq hK.le hL.le h0.le
  have e1 := kernel_even K L s _ _ _ _ rfl hr2 hq2 (rootW_sq hs.le)
  have e2 := kernel_odd K L s _ _ _ _ rfl hr2 hq2 (rootW_sq hs.le)
  rw [show s + K + L = sumN K L s from rfl] at e1 e2
  rw [hg]
  clear hr2 hq2 hg
  generalize sumN K L s = n at *
  generalize rootR K L s = r at *
  generalize denQ K L s = q at *
  generalize rootW s = w at *
  generalize polE' K L = pE at *
  generalize polF' K L = pF at *
  generalize polN K L = pN at *
  generalize polQ' K L = pQ at *
  generalize polY K L = pY at *
  generalize polP K L = pP at *
  generalize polP₀ K L = pP₀ at *
  have key := congrArg₂ (fun x y => (x / (s ^ 2 * q * (K * L)) + y / (s * q * (K * L) * r)) / w)
    e1 e2
  simp only [zero_div, add_zero] at key
  rw [← sub_eq_zero, ← key]
  field_simp
  ring

/-! ### The value of the integral -/

/-- The elementary integral with the double zero at `K = L` of its coefficient. -/
theorem double_zero (hK : 0 < K) (hL : 0 < L) :
    (K - L) ^ 2 * ∫ s in Ioi (4 : ℝ), 1 / (rootW s * denQ K L s) =
      (K - L) * ((K + 2) * loopJ K - (L + 2) * loopJ L) / (2 * (K + L + 4)) := by
  by_cases h : K = L
  · simp [h]
  · have h1 := sub_ne_zero.2 h
    rw [(elementary hK hL).zeroth h]
    field_simp

theorem val_kernel (hK : 0 < K) (hL : 0 < L) :
    Val (kernelIntegrand K L) (RelMain.kernelT K L) := by
  have he := elementary hK hL
  have hK0 := hK.ne'
  have hL0 := hL.ne'
  have hS : K + L + 4 ≠ 0 := by positivity
  have hv := (((((((((val_one.smul 44).add
    ((val_funE hK.le hL.le).smul (polE' K L / (K * L)))).add
    ((val_funF hK.le hL.le).smul (polF' K L / (K * L)))).add
    ((val_funN hK.le hL.le).smul (polN K L / (K * L)))).add
    ((val_funQ hK.le hL.le).smul (polQ' K L))).add
    ((val_funY hK.le hL.le).smul (polY K L))).add
    ((he.val_first hK.le hL.le).smul (polP K L / (K * L)))).add
    ((val_of_integrableOn (integrableOn_denQ' hK.le hL.le)).smul
      (polP₀ K L * (K - L) ^ 2 / (K * L)))).add
    ((val_funA hK.le hL.le).smul (tA K L)))
  refine (Val.of_cert (integrableOn_kernel hK hL) hv (fun s hs => ?_)
    (continuousAt_certT hK.le hL.le) (certT_four K L) (tendsto_certT hK hL)).eq ?_
  · refine (hasDerivAt_certT hK hL hs).congr_deriv ?_
    have e1 := kernel_log hK hL hs
    have e2 := kernel_free hK hL hs
    unfold kernelIntegrand
    linear_combination -(logL K L s) * e1 - e2
  · have hm := he.mixed
    have hz := double_zero hK hL
    have h1 : polP₀ K L * (K - L) ^ 2 / (K * L) *
        (∫ s in Ioi (4 : ℝ), 1 / (rootW s * denQ K L s)) = polP₀ K L / (K * L) *
          ((K - L) * ((K + 2) * loopJ K - (L + 2) * loopJ L) / (2 * (K + L + 4))) := by
      rw [← hz]; ring
    have h2 : polP K L / (K * L) * ((loopJ K + loopJ L) / (K + L + 4)) + polP₀ K L / (K * L) *
        ((K - L) * ((K + 2) * loopJ K - (L + 2) * loopJ L) / (2 * (K + L + 4))) =
        tJK K L * loopJ K + tJL K L * loopJ L := by
      unfold polP polP₀ tJK tJL
      field_simp
      ring
    set z : ℝ := -4 * (3 * K ^ 2 * L ^ 2 + 7 * K ^ 2 * L + 7 * K * L ^ 2 + 18 * K * L +
      16 * K + 16 * L - 32) with hz'
    have c1 : polE' K L / (K * L) = tE K L + z := by
      rw [hz']; unfold polE' tE; field_simp; ring
    have c2 : polF' K L / (K * L) = tF K L := by unfold polF' tF; ring
    have c3 : polN K L / (K * L) = tN K L + z / (K * L) := by
      rw [hz']; unfold polN tN; field_simp; ring
    have c4 : polQ' K L = tQ K L - z * (3 * (K + L) + K * L + 8) := by
      rw [hz']; unfold polQ' tQ; ring
    have c5 : polY K L = -z * (K - L) ^ 2 := by rw [hz']; unfold polY; ring
    have h3 : z / (K * L) * funN K L = z * (-funE K L + (K - L) ^ 2 * funY K L +
        (3 * (K + L) + K * L + 8) * funQ K L) := by rw [hm]; field_simp
    rw [h1, c1, c2, c3, c4, c5]
    unfold RelMain.kernelT tOne
    linear_combination h2 + h3

end Flow

/-- **The kernel integral.** For `K, L > 0` the integrand of the kernel is integrable on `(4, ∞)`
and its integral is the combination `kernelT` of `1`, `loopJ` and the inner functions. -/
theorem integral_kernel (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (kernelIntegrand K L) (Ioi 4) ∧
      ∫ s in Ioi (4 : ℝ), kernelIntegrand K L s = RelMain.kernelT K L :=
  Flow.val_kernel hK hL

end QED.FourLoop.DressedLoop.Num

end
