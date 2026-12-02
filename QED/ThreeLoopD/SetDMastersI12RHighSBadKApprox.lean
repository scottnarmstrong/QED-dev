/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKPoly
public import QED.ThreeLoopD.SetDMastersI12RHighSBadKCanonicalBound
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Set (d), master I₁₂: Taylor approximation from the scale system

On a compact scale interval the derivative of the error at the next
order is the regulator times the previous error. The second component
keeps one factor of the scale in each estimate.
-/

public section

open Set Filter Complex
open scoped Topology

namespace QED.ThreeLoopD

/-- Error of the (n)-term HPL polynomial for the first component. -/
@[expose] noncomputable def i12HSBadKFError (n : ℕ) (ε : ℂ) (x : ℝ) : ℂ :=
  i12HSBadKF ε x - i12HSBadKFPoly n ε x

/-- Error of the (n)-term HPL polynomial for the second component. -/
@[expose] noncomputable def i12HSBadKSError (n : ℕ) (ε : ℂ) (x : ℝ) : ℂ :=
  i12HSBadKS ε x - i12HSBadKSPoly n ε x

private noncomputable def i12HSBadKErrorD (n : ℕ) (ε : ℂ) (x : ℝ) : ℂ :=
  ε * (i12HSBadKSError n ε x + 6 * (x : ℂ) * i12HSBadKFError n ε x) /
    (i12HSBadKUnit x : ℂ)

private theorem hasDerivAt_i12HSBadKFError {ε : ℂ} (h0 : 0 < ε.re) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadKFError (n + 1) ε) (i12HSBadKErrorD n ε x) x := by
  refine ((hasDerivAt_i12HSBadKF h0 hx).sub (hasDerivAt_i12HSBadKFPoly ε n hx)).congr_deriv ?_
  unfold i12HSBadKErrorD i12HSBadKFError i12HSBadKSError
  ring

private theorem hasDerivAt_i12HSBadKSError {ε : ℂ} (h0 : 0 < ε.re) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadKSError (n + 1) ε) (-4 / (x : ℂ) * i12HSBadKErrorD n ε x) x := by
  refine ((hasDerivAt_i12HSBadKS h0 hx).sub (hasDerivAt_i12HSBadKSPoly ε n hx)).congr_deriv ?_
  unfold i12HSBadKErrorD i12HSBadKFError i12HSBadKSError
  ring

private theorem tendsto_i12HSBadKFError_zero {ε : ℂ} (h0 : 0 < ε.re) (n : ℕ) :
    Tendsto (i12HSBadKFError (n + 1) ε) (𝓝[>] 0) (𝓝 0) := by
  have hc := (hasDerivAt_i12HSBadKF_div h0 (x := 0) (by norm_num)).continuousAt
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [i12HSBadKF_zero h0] at h
  unfold i12HSBadKFError
  simpa only [sub_self] using h.sub (tendsto_i12HSBadKFPoly_succ_zero ε n)

private theorem tendsto_i12HSBadKSError_zero {ε : ℂ} (h0 : 0 < ε.re) (n : ℕ) :
    Tendsto (i12HSBadKSError n ε) (𝓝[>] 0) (𝓝 0) := by
  have h₁ := Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))
  have h₂ := continuousAt_i12HSBadKRatio h0 (x := 0) (by norm_num)
  have hc : ContinuousAt (i12HSBadKS ε) 0 := by
    conv => arg 1; intro x; rw [i12HSBadKS_eq_ratio h0]
    exact h₁.mul h₂
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [i12HSBadKS_zero] at h
  unfold i12HSBadKSError
  simpa only [sub_self] using h.sub (tendsto_i12HSBadKSPoly_zero ε n)

private theorem i12HSBadK_mean_bound {f d : ℝ → ℂ} {C T x : ℝ} (hT : 0 < T)
    (hx : x ∈ Ioo (0 : ℝ) T) (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hd : ∀ y ∈ Ioo (0 : ℝ) T, HasDerivAt f (d y) y)
    (hb : ∀ y ∈ Ioo (0 : ℝ) T, ‖d y‖ ≤ C) :
    ‖f x‖ ≤ C * x := by
  have hL : Tendsto (fun y => ‖f x - f y‖) (𝓝[>] 0) (𝓝 ‖f x‖) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub h0).norm
  have ht := continuousAt_id (x := (0 : ℝ)) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hR : Tendsto (fun y : ℝ => C * ‖x - y‖) (𝓝[>] 0) (𝓝 (C * x)) := by
    simpa only [id_eq, sub_zero, Real.norm_of_nonneg hx.1.le] using
      ((tendsto_const_nhds (x := x)).sub ht).norm.const_mul C
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with y hy
  exact (convex_Ioo (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt) hb hy hx

private theorem i12HSBadKErrorD_bound {n : ℕ} {e y C T : ℝ} (he : 0 < e)
    (hT : T < 1) (hy : y ∈ Ioo (0 : ℝ) T) (hC : 0 ≤ C)
    (hF : ‖i12HSBadKFError n (e : ℂ) y‖ ≤ C * e ^ n)
    (hS : ‖i12HSBadKSError n (e : ℂ) y‖ ≤ C * e ^ n * y) :
    ‖i12HSBadKErrorD n (e : ℂ) y‖ ≤ 7 * C * e ^ (n + 1) * y / (1 - T ^ 2) := by
  have hT₀ := hy.1.trans hy.2
  have hm : 0 < 1 - T ^ 2 := by nlinarith
  have hq : 1 - T ^ 2 ≤ i12HSBadKUnit y := by
    unfold i12HSBadKUnit
    nlinarith [sq_le_sq' (show -T ≤ y by linarith [hy.1]) hy.2.le]
  have hq₀ := hm.trans_le hq
  have hSum : ‖i12HSBadKSError n (e : ℂ) y + 6 * (y : ℂ) * i12HSBadKFError n (e : ℂ) y‖ ≤
      7 * C * e ^ n * y := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg hy.1.le]
    calc
      _ ≤ C * e ^ n * y + (6 * y) * (C * e ^ n) := by
        exact add_le_add hS (mul_le_mul_of_nonneg_left hF (by positivity [hy.1]))
      _ = _ := by ring
  unfold i12HSBadKErrorD
  rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg he.le, norm_real,
    Real.norm_of_nonneg hq₀.le]
  calc
    _ ≤ (e * (7 * C * e ^ n * y)) / i12HSBadKUnit y :=
      (div_le_div_iff_of_pos_right hq₀).2 (mul_le_mul_of_nonneg_left hSum he.le)
    _ ≤ (e * (7 * C * e ^ n * y)) / (1 - T ^ 2) := by
      exact div_le_div_of_nonneg_left (by positivity [hy.1]) hm hq
    _ = _ := by rw [pow_succ]; ring

/-- Uniform Taylor approximation to any finite order on a compact scale interval. -/
theorem i12HSBadK_hpl_approx (n : ℕ) {T : ℝ} (hT₀ : 0 < T) (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, 0 < e → e < 1 / 100 →
      ∀ x ∈ Ioo (0 : ℝ) T,
        ‖i12HSBadKFError n (e : ℂ) x‖ ≤ C * e ^ n ∧
        ‖i12HSBadKSError n (e : ℂ) x‖ ≤ C * e ^ n * x := by
  induction n with
  | zero =>
    let C := (1 - T ^ 2) ^ (-2 : ℝ)
    have hC : 0 ≤ C := Real.rpow_nonneg (by nlinarith) _
    refine ⟨12 * C, by positivity, fun e he hε x hx => ?_⟩
    have hX : |x| ≤ T := by rw [abs_of_pos hx.1]; exact hx.2.le
    obtain ⟨hF, hS⟩ := i12HSBadKCanonical_bound he hε hT hX
    unfold i12HSBadKFError i12HSBadKSError
    simp only [i12HSBadKFPoly_zero, i12HSBadKSPoly_zero, sub_zero, pow_zero, mul_one]
    rw [i12HSBadKS_eq_ratio (by simpa using he), norm_mul, norm_real, Real.norm_of_nonneg hx.1.le]
    refine ⟨hF.trans (by unfold C; nlinarith), ?_⟩
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hS hx.1.le
  | succ n ih =>
    obtain ⟨C, hC, hi⟩ := ih
    let B := 28 * C / (1 - T ^ 2)
    have hm : 0 < 1 - T ^ 2 := by nlinarith
    have hB : 0 ≤ B := by unfold B; positivity
    refine ⟨B, hB, fun e he hε x hx => ?_⟩
    have h0 : 0 < (e : ℂ).re := by simpa using he
    let M := B * e ^ (n + 1)
    have hM : 0 ≤ M := by unfold M; positivity
    have hF (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) T) :
        ‖i12HSBadKErrorD n (e : ℂ) y‖ ≤ M := by
      obtain ⟨h1, h2⟩ := hi e he hε y hy
      refine (i12HSBadKErrorD_bound he hT hy hC h1 h2).trans ?_
      dsimp [M, B]
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff_of_pos_right hm).2
      have hy₁ : y ≤ 1 := hy.2.le.trans hT.le
      nlinarith [mul_nonneg hC (pow_nonneg he.le (n + 1)),
        mul_nonneg (mul_nonneg hC (pow_nonneg he.le (n + 1))) (sub_nonneg.mpr hy₁)]
    have hS (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) T) :
        ‖-4 / (y : ℂ) * i12HSBadKErrorD n (e : ℂ) y‖ ≤ M := by
      obtain ⟨h1, h2⟩ := hi e he hε y hy
      rw [norm_mul, norm_div, norm_neg, norm_ofNat, norm_real, Real.norm_of_nonneg hy.1.le]
      calc
        _ ≤ (4 / y) * (7 * C * e ^ (n + 1) * y / (1 - T ^ 2)) :=
          mul_le_mul_of_nonneg_left (i12HSBadKErrorD_bound he hT hy hC h1 h2) (by positivity [hy.1])
        _ = _ := by unfold M B; field_simp [hy.1.ne']; ring
    have hdom (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) T) : y ∈ Ioo (0 : ℝ) 1 :=
      ⟨hy.1, hy.2.trans hT⟩
    have hf := i12HSBadK_mean_bound hT₀ hx (tendsto_i12HSBadKFError_zero h0 n)
      (fun y hy => hasDerivAt_i12HSBadKFError h0 n (hdom y hy)) hF
    have hs := i12HSBadK_mean_bound hT₀ hx (tendsto_i12HSBadKSError_zero h0 (n + 1))
      (fun y hy => hasDerivAt_i12HSBadKSError h0 n (hdom y hy)) hS
    exact ⟨hf.trans (mul_le_of_le_one_right hM (hx.2.trans hT).le), hs⟩

end QED.ThreeLoopD
