/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEJetUnit
public import QED.ThreeLoopE.SetEMastersUnitShared

/-!
# Common steps for the values of the families of set (e)

* `certVal_of_normalized`: a master that is the normalized unit value gives the value of the label.
* `eventually_eval_ne_zero`: the common denominator of a certificate near four dimensions.
* `near_zero`: the range of the theorems on `I₆` and `I₇`.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

theorem certVal_of_normalized {v M ε : ℂ} (hd : Irr (4 - 2 * ε)) {n : List ℤ}
    {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} (h : M = f3cNormalized I n ε)
    (hv : I (toVec f3c.nProp n) (4 - 2 * ε) = v := by rfl) :
    v = (-1) ^ n.sum * (Gamma (1 + ε) ^ 3 * M) := by
  have hΓ : Gamma (1 + ε) ≠ 0 := Gamma_ne_zero fun m hm => hd (4 + 2 * (1 + m)) <| by
    push_cast
    linear_combination -2 * hm
  have h1 : ((-1 : ℂ) ^ n.sum) * (-1) ^ n.sum = 1 := by
    rw [← mul_zpow]
    norm_num
  rw [h, f3cNormalized, hv, mul_div_cancel₀ _ (pow_ne_zero 3 hΓ), ← mul_assoc, h1, one_mul]

theorem eventually_eval_ne_zero {q : Poly} (hq : Poly.isZero q = false) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Poly.eval (4 - 2 * ε) q ≠ 0 := by
  obtain ⟨s, hs⟩ := Poly.exists_finset_eval_ne_zero (K := ℂ) hq
  have hT : ((fun ε : ℂ => 4 - 2 * ε) ⁻¹' (s : Set ℂ)).Finite :=
    s.finite_toSet.preimage fun a _ b _ hab => by
      have h2 : (2 : ℂ) * a = 2 * b := by linear_combination -hab
      exact mul_left_cancel₀ two_ne_zero h2
  exact (hT.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0)).mono
    fun ε hε => hs _ hε

theorem near_zero : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), |ε.re| < 1 / 40 := by
  filter_upwards [nhdsWithin_le_nhds
    (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 40))] with ε hε
  exact (abs_re_le_norm ε).trans_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hε)

end QED.ThreeLoopE
