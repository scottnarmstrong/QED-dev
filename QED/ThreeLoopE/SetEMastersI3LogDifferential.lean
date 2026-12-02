/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3Electron

/-!
# Logarithmic differential of the electron endpoint functions

The two real dilogarithm formulas for an affine endpoint difference have the
same differential. This gives logarithmic kernels in the third electron
parameter for either sign of the affine determinant.
-/

public section

open Real Filter Topology QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The nonconstant part of an affine endpoint difference, with endpoints 1 and q. -/
@[expose] noncomputable def i3eEndpointCore (m q : ℝ) : ℝ :=
  let n := 1 - m
  if 0 < n then
    log n * log q - dilogI (-m * q / n) + dilogI (-m / n)
  else
    log m * log q + log q ^ 2 / 2 + dilogI (-n / (m * q)) - dilogI (-n / m)

private theorem hasDerivAt_i3e_dilog_log {g : ℝ → ℝ} {a x : ℝ}
    (hg : HasDerivAt g (g x * a) x) (h₁ : g x < 1) (h₀ : g x ≠ 0) :
    HasDerivAt (fun y => dilogI (g y)) (-log (1 - g x) * a) x := by
  refine ((hasDerivAt_dilogI_of_ne h₁ h₀).comp x hg).congr_deriv ?_
  field_simp [h₀]

/-- The branch-independent logarithmic derivative of the endpoint difference. -/
theorem hasDerivAt_i3eEndpointCore {m q : ℝ → ℝ} {dm dq x : ℝ}
    (hm : HasDerivAt m dm x) (hq : HasDerivAt q dq x) (hq₀ : 0 < q x)
    (hp : 0 < 1 - m x + m x * q x) (hm₀ : m x ≠ 0) (hm₁ : m x ≠ 1) :
    HasDerivAt (fun y => i3eEndpointCore (m y) (q y))
      (log (1 - m x + m x * q x) * (dm / m x + dq / q x + dm / (1 - m x)) -
        log (q x) * (dm / (1 - m x))) x := by
  let n := fun y => 1 - m y
  let p := n x + m x * q x
  have hn : HasDerivAt n (-dm) x := hm.const_sub 1
  have hn₀ : n x ≠ 0 := sub_ne_zero.mpr (Ne.symm hm₁)
  have hp₀ : 0 < p := hp
  have hLq := hq.log hq₀.ne'
  by_cases hn_pos : 0 < n x
  · let z := fun y => -m y / n y
    let w := fun y => -m y * q y / n y
    have hz : HasDerivAt z (z x * (dm / m x + dm / n x)) x := by
      refine (hm.neg.div hn hn₀).congr_deriv ?_
      dsimp only [z]
      simp only [Pi.neg_apply]
      field_simp [hm₀, hn₀]
      ring
    have hw : HasDerivAt w (w x * (dm / m x + dq / q x + dm / n x)) x := by
      refine ((hm.neg.mul hq).div hn hn₀).congr_deriv ?_
      dsimp only [w]
      simp only [Pi.mul_apply, Pi.neg_apply]
      field_simp [hm₀, hn₀, hq₀.ne']
      ring
    have hzsub : 1 - z x = 1 / n x := by
      dsimp only [z]
      field_simp [hn₀]
      simp only [n]
      ring
    have hwsub : 1 - w x = p / n x := by
      dsimp only [w, p]
      field_simp [hn₀]
      ring
    have hzD := hasDerivAt_i3e_dilog_log hz (sub_pos.mp (hzsub ▸ one_div_pos.mpr hn_pos))
      (div_ne_zero (neg_ne_zero.mpr hm₀) hn₀)
    have hwD := hasDerivAt_i3e_dilog_log hw (sub_pos.mp (hwsub ▸ div_pos hp₀ hn_pos))
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hm₀) hq₀.ne') hn₀)
    have hh := ((((hn.log hn₀).mul hLq).sub hwD).add hzD)
    refine (hh.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hn.continuousAt.eventually (lt_mem_nhds hn_pos)] with y hy
      simp only [i3eEndpointCore, show 0 < 1 - m y from hy, ite_true, n, z, w,
        Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    · simp only [hzsub, hwsub, log_div hp₀.ne' hn₀, log_div one_ne_zero hn₀, log_one]
      change _ = log p * (dm / m x + dq / q x + dm / n x) - log (q x) * (dm / n x)
      ring
  · have hn_neg : n x < 0 := lt_of_le_of_ne (le_of_not_gt hn_pos) hn₀
    have hm_pos : 0 < m x := by dsimp [n] at hn_neg; linarith
    let z := fun y => -n y / m y
    let w := fun y => -n y / (m y * q y)
    have hz : HasDerivAt z (z x * (-dm / n x - dm / m x)) x := by
      refine (hn.neg.div hm hm₀).congr_deriv ?_
      dsimp only [z]
      simp only [Pi.neg_apply]
      field_simp [hm₀, hn₀]
      ring
    have hw : HasDerivAt w (w x * (-dm / n x - dm / m x - dq / q x)) x := by
      refine (hn.neg.div (hm.mul hq) (mul_ne_zero hm₀ hq₀.ne')).congr_deriv ?_
      dsimp only [w]
      simp only [Pi.mul_apply, Pi.neg_apply]
      field_simp [hm₀, hn₀, hq₀.ne']
      ring
    have hzsub : 1 - z x = 1 / m x := by
      dsimp only [z]
      field_simp [hm₀]
      simp only [n]
      ring
    have hwsub : 1 - w x = p / (m x * q x) := by
      dsimp only [w, p]
      field_simp [hm₀, hq₀.ne']
      ring
    have hzD := hasDerivAt_i3e_dilog_log hz (sub_pos.mp (hzsub ▸ one_div_pos.mpr hm_pos))
      (div_ne_zero (neg_ne_zero.mpr hn₀) hm₀)
    have hwD := hasDerivAt_i3e_dilog_log hw
      (sub_pos.mp (hwsub ▸ div_pos hp₀ (mul_pos hm_pos hq₀)))
      (div_ne_zero (neg_ne_zero.mpr hn₀) (mul_ne_zero hm₀ hq₀.ne'))
    have hh := (((((hm.log hm₀).mul hLq).add ((hLq.pow 2).div_const 2)).add hwD).sub hzD)
    refine (hh.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hn.continuousAt.eventually (gt_mem_nhds hn_neg)] with y hy
      have hy' : ¬ 0 < 1 - m y := not_lt_of_ge hy.le
      simp only [i3eEndpointCore, hy', ite_false, n, z, w, Pi.mul_apply, Pi.sub_apply,
        Pi.add_apply, Pi.pow_apply]
    · simp only [hzsub, hwsub, log_div hp₀.ne' (mul_ne_zero hm₀ hq₀.ne'),
        log_mul hm₀ hq₀.ne', log_div one_ne_zero hm₀, log_one, Nat.reduceSub, pow_one]
      change _ = log p * (dm / m x + dq / q x + dm / n x) - log (q x) * (dm / n x)
      ring

/-- The normalized affine endpoint function in the two slopes. -/
@[expose] noncomputable def i3eNormalizedEndpoint (s t : ℝ) : ℝ :=
  i3eEndpointCore (t / s) (1 + s)

/-- Differential of the normalized endpoint function in slope variables. -/
theorem hasDerivAt_i3eNormalizedEndpoint {s t : ℝ → ℝ} {ds dt x : ℝ}
    (hs : HasDerivAt s ds x) (ht : HasDerivAt t dt x) (hs₀ : s x ≠ 0) (ht₀ : t x ≠ 0)
    (hst : t x ≠ s x) (hp : 0 < 1 + t x) (hq : 0 < 1 + s x) :
    HasDerivAt (fun y => i3eNormalizedEndpoint (s y) (t y))
      (log (1 + t x) * (ds / (1 + s x) + dt / t x - (dt - ds) / (t x - s x)) +
        log (1 + s x) * ((dt - ds) / (t x - s x) - ds / s x)) x := by
  let m := t x / s x
  let dm := (dt * s x - t x * ds) / s x ^ 2
  have hn : m ≠ 1 := by
    intro he
    apply hst
    simpa only [one_mul] using (div_eq_iff hs₀).mp he
  have he : 1 - m + m * (1 + s x) = 1 + t x := by
    unfold m
    field_simp [hs₀]
    ring
  have h := hasDerivAt_i3eEndpointCore (ht.div hs hs₀) (hs.const_add 1)
    hq (he.symm ▸ hp) (div_ne_zero ht₀ hs₀) hn
  refine h.congr_deriv ?_
  change log (1 - m + m * (1 + s x)) * (dm / m + ds / (1 + s x) + dm / (1 - m)) -
    log (1 + s x) * (dm / (1 - m)) = _
  rw [he]
  have hsub : 1 - m = (s x - t x) / s x := by
    unfold m
    field_simp [hs₀]
  rw [hsub]
  unfold m dm
  field_simp [hs₀, ht₀, sub_ne_zero.mpr hst, sub_ne_zero.mpr hst.symm, hq.ne']
  ring

end QED.ThreeLoopE
