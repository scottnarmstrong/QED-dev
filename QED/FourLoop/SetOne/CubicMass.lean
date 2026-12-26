/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndSCMass.lean,
SetCRegBndSCMassBound.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicPlacements
public import QED.ChainProof.SetCRegBndSCMassBound
import all QED.ChainProof.SetCRegBndSCMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mass counterterm at fixed spectral mass
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit
theorem shell3_ae {p q T : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) :
    ∀ᵐ x : ℝ, x ∈ uIoc (0 : ℝ) 1 →
      ‖x * deriv (fun s => s * line3 1 p q T s) (shellArg 1 x)‖ ≤ 4 / T := by
  let R := line3 1 p q T
  filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
  rw [uIoc_of_le zero_le_one] at hx
  let s := shellArg 1 x
  have hs : 0 < s := by
    simpa only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul] using
      div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr (lt_of_le_of_ne hx.2 hx₁))
  have hdR := hasDerivAt_line3 one_pos hp (hp.trans_le hpq) hT hs
  have hd := (hasDerivAt_id s).mul (hdR.congr_deriv hdR.deriv.symm)
  change HasDerivAt (fun t => t * R t) (1 * R s + s * deriv R s) s at hd
  have hR := line3_nonneg hp (hp.trans_le hpq) hT one_pos hs.le
  change 0 ≤ R s at hR
  have hR' := line3_le_single one_pos hp hpq hT hs.le
  have hD := mul_abs_deriv_line3_le one_pos hp hpq hT hs
  rw [one_pow, mul_one] at hR' hD
  change ‖x * deriv (fun t => t * R t) s‖ ≤ _
  rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos hx.1, one_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans
  calc
    _ ≤ R s + s * |deriv R s| := by
      simpa only [abs_of_nonneg hR, abs_mul, abs_of_pos hs] using
        abs_add_le (R s) (s * deriv R s)
    _ ≤ 1 / (s + T) + 3 / (s + T) := add_le_add hR' hD
    _ = 4 / (s + T) := by ring
    _ ≤ 4 / T := div_le_div_of_nonneg_left (by norm_num) hT (le_add_of_nonneg_left hs.le)

theorem abs_shell3_le_four {p q T : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) :
    |shell3 T (p ^ 2) (q ^ 2)| ≤ 4 / T := by
  let R := line3 1 p q T
  let h := fun x => x * deriv (fun s => s * R s) (shellArg 1 x)
  rw [shell3_eq_dressed_deriv hp (hp.trans_le hpq) hT]
  change |∫ x in (0 : ℝ)..1, h x| ≤ _
  rw [← Real.norm_eq_abs]
  suffices hh : ∀ᵐ x : ℝ, x ∈ uIoc (0 : ℝ) 1 → ‖h x‖ ≤ 4 / T by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const_ae hh
  exact shell3_ae hp hpq hT

theorem tendsto_shell3_regulators {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    Tendsto (fun p : ℝ × ℝ => shell3 T ((p.1 / m) ^ 2) ((p.2 / m) ^ 2))
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (∫ x in (0 : ℝ)..1, x * (T / (shellArg 1 x + T) ^ 2))) := by
  simp_rw [shell3, restore]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 4 / T) (Eventually.of_forall fun p => ?_) ?_ intervalIntegrable_const ?_
  · exact (measurable_id.mul
      ((measurable_deriv _).comp (measurable_shellArg 1))).aestronglyMeasurable
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    exact shell3_ae (div_pos hp.1 hm)
      (div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le) hT
  · filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
    rw [uIoc_of_le zero_le_one] at hx
    let s := shellArg 1 x
    have hs : 0 < s := by
      simpa only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul] using
        div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr (lt_of_le_of_ne hx.2 hx₁))
    have h := (tendsto_line3_regulators hm hT hs tendsto_const_nhds).add
      ((tendsto_deriv_line3_regulators hm hT hs tendsto_const_nhds).const_mul s)
    rw [show 1 / (s + T) + s * (-1 / (s + T) ^ 2) = T / (s + T) ^ 2 by
      field_simp; ring] at h
    refine (h.const_mul x).congr' ?_
    filter_upwards [eventually_regRange one_pos 1] with p hp
    have hdR := hasDerivAt_line3 one_pos (div_pos hp.1 hm)
      (div_pos (one_pos.trans hp.2.2) hm) hT hs
    have hd := (hasDerivAt_id s).mul (hdR.congr_deriv hdR.deriv.symm)
    let R := line3 1 (p.1 / m) (p.2 / m) T
    change HasDerivAt (fun t => t * R t) (1 * R s + s * deriv R s) s at hd
    simpa only [one_mul] using congrArg (x * ·) hd.deriv.symm

theorem tendsto_cb01B_centered_mul_shell3 {P : Params} (he : P.e ≠ 0)
    (hm : 0 < P.m) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun p : ℝ × ℝ =>
      -(8 * π ^ 2 / P.e ^ 2 * cb01B P p.1 p.2 - 3 * Real.log (p.2 / P.m)) *
        shell3 T ((p.1 / P.m) ^ 2) ((p.2 / P.m) ^ 2))
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (-(3 / 4) * ∫ x in (0 : ℝ)..1, x * (T / (shellArg 1 x + T) ^ 2))) := by
  have hc := tendsto_scMassCt_sub_log hm
  rw [integral_scMass_heavy] at hc
  have e : -(7 / 4 : ℝ) + 5 / 2 = 3 / 4 := by norm_num
  rw [e] at hc
  refine (hc.neg.mul (tendsto_shell3_regulators hm hT)).congr' ?_
  filter_upwards [eventually_regRange one_pos 1] with p hp
  rw [normalized_cb01B_eq_scMassCt he hm hp.1 (one_pos.trans hp.2.2)]

theorem abs_scMassCt_mul_shell3_sub_le {a b T : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hT : 4 ≤ T) :
    |scMassCt a b * shell3 T (a ^ 2) (b ^ 2) -
      3 * Real.log b * shell3 T (a ^ 2) (b ^ 2)| ≤ 9 / 2 / √T := by
  have ht : 0 < T := by linarith only [hT]
  have hs : 0 < √T := Real.sqrt_pos.2 ht
  have hs2 : 2 ≤ √T := by
    have := Real.sq_sqrt ht.le
    nlinarith only [hT, this, hs]
  rw [← sub_mul, abs_mul]
  calc
    _ ≤ (9 / 4) * (4 / T) := mul_le_mul (abs_scMassCt_sub_log_le ha ha1 hb)
      (abs_shell3_le_four ha (ha1.trans hb) ht) (abs_nonneg _) (by norm_num)
    _ ≤ 9 / 2 / √T := by
      rw [← mul_div_assoc, div_le_div_iff₀ ht hs]
      calc
        _ ≤ 9 / 2 * (√T) ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hs2 hs.le]
        _ = _ := by rw [Real.sq_sqrt ht.le]

end
end QED.ChainPilot.Cubic
end
