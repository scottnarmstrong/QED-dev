/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2AngClosed
import QED.ThreeLoopD.SetDMastersI5C2AngIBP
import QED.Polylog.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The closed diagonal angular correction

The integration-by-parts identity eliminates the second resolvent from
the parameter derivative. The remaining linear differential equation
has integrating factor `k²/(1+k²)`.
-/

public section

open Set Real Filter Topology
open QED.Polylog

namespace QED.ThreeLoopD

/-- The diagonal square angular moment divided by the normalization `π/2`. -/
@[expose] noncomputable def i5C2AngularDiagonal (k : ℝ) : ℝ :=
  i5C2AngularW20 + 8 + 8 * log 2 + (1 + k ^ 2) / k ^ 2 *
    (-(4 + 8 * log 2) * log (1 + k ^ 2) + (8 - 4 / (1 + k ^ 2)) * Li₂ (-k ^ 2) +
      8 * log (1 + k ^ 2) ^ 2)

private noncomputable def i5C2AngFactor (k : ℝ) : ℝ := k ^ 2 / (1 + k ^ 2)

private noncomputable def i5C2AngWeightedDiagonal (k : ℝ) : ℝ :=
  i5C2AngFactor k * (i5C2AngularW20 + 8 + 8 * log 2) -
    (4 + 8 * log 2) * log (1 + k ^ 2) +
    (8 - 4 / (1 + k ^ 2)) * Li₂ (-k ^ 2) + 8 * log (1 + k ^ 2) ^ 2

private theorem i5C2AngWeightedDiagonal_eq {k : ℝ} (hk : 0 < k) :
    i5C2AngWeightedDiagonal k = i5C2AngFactor k * i5C2AngularDiagonal k := by
  unfold i5C2AngWeightedDiagonal i5C2AngFactor i5C2AngularDiagonal
  have hc : 0 < 1 + k ^ 2 := by positivity
  field_simp
  ring

private theorem i5C2_hasDerivAt_AngFactor (k : ℝ) :
    HasDerivAt i5C2AngFactor (2 * k / (1 + k ^ 2) ^ 2) k := by
  have hq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * k) k := by
    simpa using (hasDerivAt_id k).fun_pow 2
  have h := hq.div (hq.const_add 1) (show (1 : ℝ) + k ^ 2 ≠ 0 by positivity)
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_i5C2AngularDiagonalCarrier {k : ℝ} (hk : k ∈ Ioo 0 1) :
    let c : ℂ := 1 + (k : ℂ) ^ 2
    HasDerivAt (fun x => i5C2AngularPower x 2 1)
      ((2 * i5C2AngularPower k 2 0 + 6 * i5C2AngularPower k 1 0 -
        2 * i5C2AngularPower k 2 1 +
        (-6 + 10 * (k : ℂ) ^ 2) * i5C2AngularPower k 1 1) / ((k : ℂ) * c)) k := by
  intro c
  have hk0 := hk.1
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have hc : c ≠ 0 := by
    have hc : 0 < (1 : ℝ) + k ^ 2 := by positivity
    unfold c
    exact_mod_cast hc.ne'
  refine (hasDerivAt_i5C2AngularPower hk 2 1 (by decide)).congr_deriv ?_
  have h := i5C2_angularPower_ibp hk
  dsimp only at h
  simp only [i5C2AngularPowerD, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, Nat.reduceAdd, one_mul]
  change ((2 : ℂ) * (i5C2AngularPower k 1 1 - c * i5C2AngularPower k 1 2) -
    (i5C2AngularPower k 2 1 - c * i5C2AngularPower k 2 2)) / (k : ℂ) = _
  field_simp [hkC, hc]
  unfold c
  linear_combination h

private theorem hasDerivAt_i5C2AngularWeightedCarrier {k : ℝ} (hk : k ∈ Ioo 0 1) :
    let c : ℂ := 1 + (k : ℂ) ^ 2
    HasDerivAt (fun x => (i5C2AngFactor x : ℂ) * i5C2AngularPower x 2 1)
      ((k : ℂ) / c ^ 2 * (2 * i5C2AngularPower k 2 0 + 6 * i5C2AngularPower k 1 0 +
        (-6 + 10 * (k : ℂ) ^ 2) * i5C2AngularPower k 1 1)) k := by
  intro c
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.1.ne'
  have hc : c ≠ 0 := by
    have hc : 0 < (1 : ℝ) + k ^ 2 := by positivity
    unfold c
    exact_mod_cast hc.ne'
  have h := (i5C2_hasDerivAt_AngFactor k).ofReal_comp.mul
    (hasDerivAt_i5C2AngularDiagonalCarrier hk)
  refine h.congr_deriv ?_
  unfold i5C2AngFactor
  push_cast
  change (2 * (k : ℂ) / c ^ 2) * i5C2AngularPower k 2 1 + (k : ℂ) ^ 2 / c *
    ((2 * i5C2AngularPower k 2 0 + 6 * i5C2AngularPower k 1 0 -
        2 * i5C2AngularPower k 2 1 +
        (-6 + 10 * (k : ℂ) ^ 2) * i5C2AngularPower k 1 1) / ((k : ℂ) * c)) = _
  field_simp [hkC, hc]
  ring

private theorem hasDerivAt_i5C2AngWeightedDiagonal {k : ℝ} (hk : k ∈ Ioo 0 1) :
    let c : ℂ := 1 + (k : ℂ) ^ 2
    HasDerivAt (fun x => (π : ℂ) / 2 * (i5C2AngWeightedDiagonal x : ℂ))
      ((k : ℂ) / c ^ 2 * (2 * i5C2AngularPower k 2 0 + 6 * i5C2AngularPower k 1 0 +
        (-6 + 10 * (k : ℂ) ^ 2) * i5C2AngularPower k 1 1)) k := by
  intro c
  have hk0 := hk.1
  have hq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * k) k := by
    simpa using (hasDerivAt_id k).fun_pow 2
  have hc0 : (1 : ℝ) + k ^ 2 ≠ 0 := by positivity
  have hInv := (hq.const_add 1).fun_inv hc0
  have hD := ((hInv.const_mul 4).const_sub 8).mul (i5C2_hasDerivAt_Li₂_neg_sq hk)
  have hL := i5C2_hasDerivAt_log_one_add_sq k
  have h0 := (i5C2_hasDerivAt_AngFactor k).mul_const (i5C2AngularW20 + 8 + 8 * log 2)
  have h := (((h0.sub (hL.const_mul (4 + 8 * log 2))).add hD).add
    ((hL.fun_pow 2).const_mul 8)).ofReal_comp.const_mul ((π : ℂ) / 2)
  have he : (fun x => (π : ℂ) / 2 * (i5C2AngWeightedDiagonal x : ℂ)) =
      (fun x => (π : ℂ) / 2 * ((i5C2AngFactor x * (i5C2AngularW20 + 8 + 8 * log 2) -
        (4 + 8 * log 2) * log (1 + x ^ 2) +
        (8 - 4 * (1 + x ^ 2)⁻¹) * Li₂ (-x ^ 2) + 8 * log (1 + x ^ 2) ^ 2 : ℝ) : ℂ)) := by
    funext x
    unfold i5C2AngWeightedDiagonal
    rw [div_eq_mul_inv 4]
  rw [he]
  refine h.congr_deriv ?_
  rw [i5C2_angularPower_one_closed hk, i5C2_angularPower_two_closed hk,
    i5C2_angularPower_one_carrier hk]
  unfold i5C2AngF1 i5C2AngF2 c
  simp only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide, pow_one]
  push_cast
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have hcC : (1 : ℂ) + (k : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hc0
  field_simp [hkC, hcC]
  ring

theorem i5C2_angularPower_two_carrier_closed {k : ℝ} (hk : k ∈ Ioo 0 1) :
    i5C2AngularPower k 2 1 = (π : ℂ) / 2 * (i5C2AngularDiagonal k : ℂ) := by
  have hf : ContinuousAt i5C2AngFactor 0 := (i5C2_hasDerivAt_AngFactor 0).continuousAt
  have hF := (Filter.tendsto_ofReal_iff.2 (hf.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).mul
    ((continuousAt_i5C2AngularPower_zero 2 1 (by decide)).tendsto.mono_left nhdsWithin_le_nhds)
  have hF0 : (i5C2AngFactor 0 : ℂ) * i5C2AngularPower 0 2 1 = 0 := by simp [i5C2AngFactor]
  rw [hF0] at hF
  have hD : ContinuousAt (fun x => Li₂ (-x ^ 2)) 0 := by
    have h : ContinuousAt (fun x : ℝ => -(x ^ 2)) 0 := by fun_prop
    exact hasDerivAt_Li₂_zero.continuousAt.comp_of_eq h (by norm_num)
  have hL : ContinuousAt (fun x => log (1 + x ^ 2)) 0 :=
    (i5C2_hasDerivAt_log_one_add_sq 0).continuousAt
  have hh : ContinuousAt i5C2AngWeightedDiagonal 0 := by
    unfold i5C2AngWeightedDiagonal
    refine (((hf.mul continuousAt_const).sub (continuousAt_const.mul hL)).add
      ((continuousAt_const.sub (continuousAt_const.div (by fun_prop) (by norm_num))).mul hD)).add
      (continuousAt_const.mul (hL.pow 2))
  have hg := (Filter.tendsto_ofReal_iff.2
    (hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).const_mul ((π : ℂ) / 2)
  have hg0 : (π : ℂ) / 2 * (i5C2AngWeightedDiagonal 0 : ℂ) = 0 := by
    simp [i5C2AngWeightedDiagonal, i5C2AngFactor]
  rw [hg0] at hg
  have e := i5C2_eq_of_deriv_eq_of_tendsto_zero
    (fun s hs => ⟨_, hasDerivAt_i5C2AngularWeightedCarrier hs,
      hasDerivAt_i5C2AngWeightedDiagonal hs⟩) hF hg hk
  rw [i5C2AngWeightedDiagonal_eq hk.1, Complex.ofReal_mul, mul_left_comm] at e
  have h0 : (i5C2AngFactor k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (pow_ne_zero _ hk.1.ne') (by positivity))
  exact mul_left_cancel₀ h0 e

end QED.ThreeLoopD
