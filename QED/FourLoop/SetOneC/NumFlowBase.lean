/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumDefs
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Group I(c), decimals: elementary facts about the roots and the logarithm

Bounds, derivatives in `s` and in `K`, and limits for `s → ∞` of the functions `r`, `w`, `q`, `l`
under the integrals over `s`, for `K, L > 0` and `s > 4`. The bounds rest on the two identities
`r² = s² + 2 s (K + L) + (K - L)²` and `r² = (s + K - L)² + 4 L s`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Flow

variable {K L s : ℝ}

/-! ### The roots -/

theorem radicand_eq (K L s : ℝ) :
    sumN K L s ^ 2 - 4 * K * L = s ^ 2 + 2 * s * (K + L) + (K - L) ^ 2 := by
  unfold sumN; ring

theorem rootR_sq (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 ≤ s) :
    rootR K L s ^ 2 = (s + K + L) ^ 2 - 4 * K * L := by
  unfold rootR
  rw [sq_sqrt]
  · rfl
  · rw [radicand_eq]; positivity

theorem le_rootR (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 ≤ s) : s ≤ rootR K L s := by
  refine le_sqrt_of_sq_le ?_
  rw [radicand_eq]
  nlinarith [mul_nonneg hs (add_nonneg hK hL), sq_nonneg (K - L)]

theorem rootR_pos (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) : 0 < rootR K L s :=
  hs.trans_le (le_rootR hK hL hs.le)

theorem rootR_le (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 ≤ s) : rootR K L s ≤ sumN K L s := by
  refine sqrt_le_iff.2 ⟨by unfold sumN; positivity, ?_⟩
  nlinarith [mul_nonneg hK hL]

theorem abs_sub_le_rootR (hL : 0 ≤ L) (hs : 0 ≤ s) : |s + K - L| ≤ rootR K L s := by
  refine abs_le_sqrt ?_
  rw [radicand_eq]
  nlinarith [mul_nonneg hs hL]

theorem abs_sub_le_rootR' (hK : 0 ≤ K) (hs : 0 ≤ s) : |s + L - K| ≤ rootR K L s := by
  refine abs_le_sqrt ?_
  rw [radicand_eq]
  nlinarith [mul_nonneg hs hK]

theorem rootW_sq (hs : 4 ≤ s) : rootW s ^ 2 = s * (s - 4) := by
  unfold rootW
  rw [sq_sqrt (mul_nonneg (by linarith) (by linarith))]

theorem rootW_pos (hs : 4 < s) : 0 < rootW s :=
  sqrt_pos.2 (mul_pos (by linarith) (by linarith))

theorem rootW_nonneg (s : ℝ) : 0 ≤ rootW s := sqrt_nonneg _

theorem rootW_le (hs : 0 ≤ s) : rootW s ≤ s := by
  refine sqrt_le_iff.2 ⟨hs, by nlinarith⟩

theorem rootW_four : rootW 4 = 0 := by simp [rootW]

theorem sq_le_denQ (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 ≤ s) : rootR K L s ^ 2 ≤ denQ K L s := by
  unfold denQ
  linarith [mul_nonneg (mul_nonneg hs hK) hL]

theorem denQ_pos (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) : 0 < denQ K L s :=
  (pow_pos (rootR_pos hK hL hs) 2).trans_le (sq_le_denQ hK hL hs.le)

theorem sumN_pos (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) : 0 < sumN K L s := by
  unfold sumN; positivity

theorem denQ_eq (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 ≤ s) :
    denQ K L s = (s + K + L) ^ 2 - 4 * K * L + s * K * L := by
  rw [denQ, rootR_sq hK hL hs]

/-! ### Symmetry -/

theorem sumN_comm (K L s : ℝ) : sumN K L s = sumN L K s := by unfold sumN; ring

theorem rootR_comm (K L s : ℝ) : rootR K L s = rootR L K s := by
  unfold rootR; rw [sumN_comm]; congr 1; ring

theorem denQ_comm (K L s : ℝ) : denQ K L s = denQ L K s := by
  unfold denQ; rw [rootR_comm]; ring

theorem logL_comm (K L s : ℝ) : logL K L s = logL L K s := by
  unfold logL; rw [sumN_comm, rootR_comm]

theorem funE_comm (K L : ℝ) : funE K L = funE L K := by
  unfold funE; simp only [rootR_comm K L]

theorem funN_comm (K L : ℝ) : funN K L = funN L K := by
  unfold funN; simp only [rootR_comm K L, sumN_comm K L]

theorem funF_comm (K L : ℝ) : funF K L = funF L K := by
  unfold funF; simp only [rootR_comm K L, sumN_comm K L]

theorem funQ_comm (K L : ℝ) : funQ K L = funQ L K := by
  unfold funQ; simp only [rootR_comm K L, denQ_comm K L]

theorem funA_comm (K L : ℝ) : funA K L = funA L K := by
  unfold funA; simp only [rootR_comm K L, sumN_comm K L, logL_comm K L]

/-! ### The logarithm -/

/-- The product of the two arguments of the logarithm. -/
theorem log_args (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    (sumN K L s + rootW s / s * rootR K L s) * (sumN K L s - rootW s / s * rootR K L s) =
      4 * denQ K L s / s := by
  have h0 : s ≠ 0 := by linarith
  have hr := rootR_sq hK hL (by linarith : 0 ≤ s)
  have hw := rootW_sq hs
  rw [eq_div_iff h0, denQ]
  have : (sumN K L s + rootW s / s * rootR K L s) * (sumN K L s - rootW s / s * rootR K L s) * s
      = sumN K L s ^ 2 * s - rootW s ^ 2 * rootR K L s ^ 2 / s := by
    field_simp; ring
  rw [this, hw, hr]
  unfold sumN
  field_simp
  ring

theorem arg_add_pos (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) :
    0 < sumN K L s + rootW s / s * rootR K L s :=
  add_pos_of_pos_of_nonneg (sumN_pos hK hL hs)
    (mul_nonneg (div_nonneg (rootW_nonneg s) hs.le) (rootR_pos hK hL hs).le)

theorem arg_sub_pos (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    0 < sumN K L s - rootW s / s * rootR K L s := by
  have h0 : 0 < s := by linarith
  have h := log_args hK hL hs
  have h1 : 0 < 4 * denQ K L s / s := by have := denQ_pos hK hL h0; positivity
  rw [← h] at h1
  exact (pos_iff_pos_of_mul_pos h1).1 (arg_add_pos hK hL h0)

theorem logL_nonneg (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 ≤ s) : 0 ≤ logL K L s := by
  have h0 : 0 < s := by linarith
  refine log_nonneg ((one_le_div (arg_sub_pos hK hL hs)).2 ?_)
  linarith [mul_nonneg (div_nonneg (rootW_nonneg s) h0.le) (rootR_pos hK hL h0).le]

/-- A crude bound of the logarithm, enough for all integrability questions. -/
theorem logL_le (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    logL K L s ≤ 2 * (1 + (K + L) / 4) * √s := by
  have h0 : 0 < s := by linarith
  have hp := arg_add_pos hK hL h0
  have hm := arg_sub_pos hK hL hs
  have hq := denQ_pos hK hL h0
  set c := 1 + (K + L) / 4 with hc
  have hc0 : 0 < c := by positivity
  have hβ : rootW s / s ≤ 1 := (div_le_one h0).2 (rootW_le h0.le)
  have hr := rootR_pos hK hL h0
  have hn : sumN K L s ≤ c * s := by unfold sumN; rw [hc]; nlinarith [add_nonneg hK hL]
  have h2 : sumN K L s + rootW s / s * rootR K L s ≤ 2 * (c * s) := by
    have := mul_le_mul_of_nonneg_right hβ hr.le
    linarith [rootR_le hK hL h0.le]
  have hsq : s ^ 2 ≤ denQ K L s :=
    (pow_le_pow_left₀ h0.le (le_rootR hK hL h0.le) 2).trans (sq_le_denQ hK hL h0.le)
  have h3 : (sumN K L s + rootW s / s * rootR K L s) / (sumN K L s - rootW s / s * rootR K L s)
      ≤ (c * √s) ^ 2 := by
    have he : sumN K L s - rootW s / s * rootR K L s =
        4 * denQ K L s / s / (sumN K L s + rootW s / s * rootR K L s) := by
      rw [← log_args hK hL hs, mul_div_cancel_left₀ _ hp.ne']
    rw [he, div_div_eq_mul_div, div_le_iff₀ (by positivity), mul_pow, sq_sqrt h0.le]
    calc (sumN K L s + rootW s / s * rootR K L s) * (sumN K L s + rootW s / s * rootR K L s)
        ≤ (2 * (c * s)) * (2 * (c * s)) := mul_le_mul h2 h2 hp.le (by positivity)
      _ = c ^ 2 * s * (4 * s ^ 2 / s) := by field_simp; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right (by linarith) h0.le
  have hx : 0 < c * √s := by positivity
  calc logL K L s ≤ log ((c * √s) ^ 2) := log_le_log (div_pos hp hm) h3
    _ = 2 * log (c * √s) := by rw [log_pow]; norm_num
    _ ≤ 2 * (c * √s) := by linarith [log_le_sub_one_of_pos hx]
    _ = _ := by ring

theorem logL_four (K L : ℝ) : logL K L 4 = 0 := by
  unfold logL
  rw [rootW_four]
  by_cases h : sumN K L 4 = 0 <;> simp [h]

/-! ### Derivatives in `s` -/

theorem hasDerivAt_rootR (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) :
    HasDerivAt (rootR K L) (sumN K L s / rootR K L s) s := by
  have h1 : HasDerivAt (fun s => sumN K L s ^ 2 - 4 * K * L) (2 * sumN K L s) s := by
    have h := ((((hasDerivAt_id s).add_const K).add_const L).pow 2).sub_const (4 * K * L)
    simpa [sumN] using h
  have hp := rootR_pos hK hL hs
  have h2 := h1.sqrt (sqrt_pos.1 hp).ne'
  refine h2.congr_deriv ?_
  change 2 * sumN K L s / (2 * rootR K L s) = _
  field_simp

theorem hasDerivAt_rootW (hs : 4 < s) : HasDerivAt rootW ((s - 2) / rootW s) s := by
  have h1 : HasDerivAt (fun s : ℝ => s * (s - 4)) (1 * (s - 4) + s * 1) s :=
    (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 4)
  have hp := rootW_pos hs
  refine (h1.sqrt (sqrt_pos.1 hp).ne').congr_deriv ?_
  change (1 * (s - 4) + s * 1) / (2 * rootW s) = _
  field_simp
  ring

theorem hasDerivAt_sumN (K L s : ℝ) : HasDerivAt (sumN K L) 1 s :=
  ((hasDerivAt_id s).add_const K).add_const L

/-- Derivative of `log ((n + b) / (n - b))` in any variable. -/
theorem hasDerivAt_logRatio {n b : ℝ → ℝ} {n' b' x : ℝ} (hn : HasDerivAt n n' x)
    (hb : HasDerivAt b b' x) (hp : 0 < n x + b x) (hm : 0 < n x - b x) :
    HasDerivAt (fun x => log ((n x + b x) / (n x - b x)))
      (2 * (b' * n x - n' * b x) / ((n x + b x) * (n x - b x))) x := by
  refine (((hn.add hb).div (hn.sub hb) hm.ne').log (div_pos hp hm).ne').congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  field_simp
  ring

theorem hasDerivAt_logL (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    HasDerivAt (logL K L)
      ((sumN K L s * rootR K L s ^ 2 + 2 * K * L * rootW s ^ 2) /
        (denQ K L s * rootR K L s * rootW s)) s := by
  have h0 : 0 < s := by linarith
  have hr := rootR_pos hK hL h0
  have hw := rootW_pos hs
  have hq := denQ_pos hK hL h0
  have hb := ((hasDerivAt_rootW hs).div (hasDerivAt_id s) h0.ne').mul (hasDerivAt_rootR hK hL h0)
  refine (hasDerivAt_logRatio (hasDerivAt_sumN K L s) hb (arg_add_pos hK hL h0)
    (arg_sub_pos hK hL hs.le)).congr_deriv ?_
  have ha := log_args hK hL hs.le
  simp only [Pi.div_apply, Pi.mul_apply, id_eq] at ha ⊢
  rw [ha]
  have hr2 := rootR_sq hK hL h0.le
  have hw2 := rootW_sq hs.le
  have hn : sumN K L s = s + K + L := rfl
  field_simp
  rw [hn]
  generalize rootR K L s = r at *
  generalize rootW s = w at *
  linear_combination -(2 * s * w ^ 2) * hr2 - 2 * (s + K + L) * r ^ 2 * hw2

/-! ### Derivatives in `K` -/

theorem hasDerivAt_rootR_left (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) :
    HasDerivAt (fun K => rootR K L s) ((s + K - L) / rootR K L s) K := by
  have h1 : HasDerivAt (fun K => sumN K L s ^ 2 - 4 * K * L) (2 * (s + K - L)) K := by
    have h := (((hasDerivAt_id K).const_add s).add_const L).pow 2
    have h' := h.sub (((hasDerivAt_id K).const_mul 4).mul_const L)
    refine h'.congr_deriv ?_
    simp; ring
  have hp := rootR_pos hK hL hs
  refine (h1.sqrt (sqrt_pos.1 hp).ne').congr_deriv ?_
  change 2 * (s + K - L) / (2 * rootR K L s) = _
  field_simp

theorem hasDerivAt_sumN_left (K L s : ℝ) : HasDerivAt (fun K => sumN K L s) 1 K :=
  ((hasDerivAt_id K).const_add s).add_const L

theorem hasDerivAt_denQ_left (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 0 < s) :
    HasDerivAt (fun K => denQ K L s) (2 * (s + K - L) + s * L) K := by
  have hp := rootR_pos hK hL hs
  have h := ((hasDerivAt_rootR_left hK hL hs).pow 2).add
    (((hasDerivAt_id K).const_mul s).mul_const L)
  refine h.congr_deriv ?_
  simp
  field_simp

theorem hasDerivAt_logL_left (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    HasDerivAt (fun K => logL K L s)
      (-(L * rootW s * (s + L - K)) / (denQ K L s * rootR K L s)) K := by
  have h0 : 0 < s := by linarith
  have hr := rootR_pos hK hL h0
  have hq := denQ_pos hK hL h0
  have hb := (hasDerivAt_rootR_left hK hL h0).const_mul (rootW s / s)
  refine (hasDerivAt_logRatio (hasDerivAt_sumN_left K L s) hb (arg_add_pos hK hL h0)
    (arg_sub_pos hK hL hs.le)).congr_deriv ?_
  rw [log_args hK hL hs.le]
  have hr2 := rootR_sq hK hL h0.le
  have hn : sumN K L s = s + K + L := rfl
  field_simp
  rw [hn]
  generalize rootR K L s = r at *
  linear_combination -(2 * rootW s) * hr2

end QED.FourLoop.DressedLoop.Num.Flow

end
