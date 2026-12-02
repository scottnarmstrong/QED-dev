/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UUShape
public import QED.Polylog.HPLLowWeight
import QED.Polylog.ExtraIntegrals
import QED.Polylog.LiLimits
import QED.Polylog.LiCalculus

/-!
# The boundary-variable moments for the squared log-𝒰 moment

For fixed (p), the logarithm (log(1-z)-log z) supplies three
moments with measure (dz/(1-z)) on (0<z<p).
Shuffle identities express the corresponding primitives using words
starting in zero and powers of the elementary logarithms.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter
open scoped ENNReal Interval

namespace QED.ThreeLoopD

/-- The order-zero boundary-variable moment. -/
noncomputable def i2P2UUB0 (p : ℝ) : ℝ := -log (1 - p)

/-- The order-one boundary-variable moment. -/
noncomputable def i2P2UUB1 (p : ℝ) : ℝ :=
  hpl [zero, one] p - log p * i2P2UUB0 p - i2P2UUB0 p ^ 2 / 2

/-- The order-two boundary-variable moment. -/
noncomputable def i2P2UUB2 (p : ℝ) : ℝ :=
  i2P2UUB0 p ^ 3 / 3 + log p * i2P2UUB0 p ^ 2 + log p ^ 2 * i2P2UUB0 p -
    2 * log p * hpl [zero, one] p + 2 * hpl [zero, zero, one] p - 2 * hpl [zero, one, one] p

/-- Polynomial in the line logarithm after integrating out the boundary variable. -/
noncomputable def i2P2UU_zResult (a p : ℝ) : ℝ :=
  (4 * log a ^ 2 + 12 * log a + 14) * i2P2UUB0 p +
    (4 * log a + 6) * i2P2UUB1 p + i2P2UUB2 p

private theorem i2P2UUB0_deriv {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i2P2UUB0 (1 / (1 - p)) p := by
  unfold i2P2UUB0
  have hp1 := (sub_pos.mpr hp.2).ne'
  have h := (((hasDerivAt_id' p).const_sub 1).log hp1).neg
  rw [neg_div, neg_neg] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

private theorem i2P2UUB1_deriv {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i2P2UUB1 ((log (1 - p) - log p) / (1 - p)) p := by
  have hM := i2P2UUB0_deriv hp
  have hL := hasDerivAt_log hp.1.ne'
  have hH := hasDerivAt_hpl_cons zero [one] hp
  unfold i2P2UUB1
  refine ((hH.sub (hL.mul hM)).sub ((hM.pow 2).div_const 2)).congr_deriv ?_
  simp only [kernel_zero, hpl_one hp, i2P2UUB0]
  field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne']
  ring

private theorem i2P2UUB2_deriv {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i2P2UUB2 ((log (1 - p) - log p) ^ 2 / (1 - p)) p := by
  have hM := i2P2UUB0_deriv hp
  have hL := hasDerivAt_log hp.1.ne'
  have hH := hasDerivAt_hpl_cons zero [one] hp
  have hD := hasDerivAt_hpl_cons zero [zero, one] hp
  have hE := hasDerivAt_hpl_cons zero [one, one] hp
  unfold i2P2UUB2
  refine ((((((hM.pow 3).div_const 3).add (hL.mul (hM.pow 2))).add
    ((hL.pow 2).mul hM)).sub ((hL.const_mul 2).mul hH)).add
    (hD.const_mul 2) |>.sub (hE.const_mul 2)).congr_deriv ?_
  simp only [kernel_zero, hpl_one hp, hpl_one_one hp, Pi.pow_apply, i2P2UUB0]
  field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne']
  ring

private theorem i2P2UU_zResult_deriv {a z : ℝ} (ha : 0 < a) (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i2P2UU_zResult a) (i2P2UUPoly a z / (1 - z)) z := by
  unfold i2P2UU_zResult
  refine (((i2P2UUB0_deriv hz).const_mul _).add ((i2P2UUB1_deriv hz).const_mul _)
    |>.add (i2P2UUB2_deriv hz)).congr_deriv ?_
  have h1z := sub_pos.mpr hz.2
  simp only [i2P2UUPoly, log_div (mul_pos (pow_pos ha 2) h1z).ne' hz.1.ne',
    log_mul (pow_pos ha 2).ne' h1z.ne', log_pow, Nat.cast_ofNat]
  ring

private theorem i2P2UU_zResult_tendsto_zero (a : ℝ) :
    Tendsto (i2P2UU_zResult a) (𝓝[>] 0) (𝓝 0) := by
  have hM : Tendsto i2P2UUB0 (𝓝[>] 0) (𝓝 0) := by
    exact (by simpa only [neg_zero] using tendsto_log_one_sub_zero.neg :
      Tendsto (fun p : ℝ => -log (1 - p)) (𝓝[>] 0) (𝓝 0))
  have hML : Tendsto (fun p : ℝ => log p * i2P2UUB0 p) (𝓝[>] 0) (𝓝 0) := by
    simpa only [i2P2UUB0, mul_neg, neg_zero] using tendsto_log_mul_log_one_sub_zero.neg
  have hML2 : Tendsto (fun p : ℝ => log p ^ 2 * i2P2UUB0 p) (𝓝[>] 0) (𝓝 0) := by
    refine (by simpa only [neg_zero] using tendsto_log_one_sub_mul_log_sq.neg :
      Tendsto (fun p : ℝ => -(log (1 - p) * log p ^ 2)) (𝓝[>] 0) (𝓝 0)).congr fun p => ?_
    unfold i2P2UUB0
    ring
  have hH := tendsto_hpl_zero (w := [zero, one]) (by decide)
  have hJ := tendsto_hpl_zero (w := [zero, zero, one]) (by decide)
  have hK := tendsto_hpl_zero (w := [zero, one, one]) (by decide)
  have hHL : Tendsto (fun p : ℝ => log p * hpl [zero, one] p) (𝓝[>] 0) (𝓝 0) := by
    simpa only [hpl_zero] using
      tendsto_hpl_mul_hpl_zero (u := [zero]) (v := [zero, one]) (by decide)
  have h1 := (hH.sub hML).sub ((hM.pow 2).div_const 2)
  have h2' : Tendsto (fun p : ℝ => log p * i2P2UUB0 p ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_assoc, ← pow_two, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hML.mul hM
  have h2 := (((((hM.pow 3).div_const 3).add h2').add hML2).sub
    (hHL.const_mul 2)).add (hJ.const_mul 2) |>.sub (hK.const_mul 2)
  have h := ((hM.const_mul (4 * log a ^ 2 + 12 * log a + 14)).add
    (h1.const_mul (4 * log a + 6))).add h2
  simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
    zero_div, sub_zero, add_zero] at h
  refine h.congr fun p => ?_
  unfold i2P2UU_zResult i2P2UUB1 i2P2UUB2
  ring

/-- Integration in the boundary variable gives a quadratic combination of the moments. -/
theorem i2P2UU_lintegral_z {a p : ℝ} (ha : 0 < a) (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ z in Ioo 0 p, ENNReal.ofReal (i2P2UUPoly a z / (1 - z))) =
      ENNReal.ofReal (i2P2UU_zResult a p) := by
  have hn : ∀ z ∈ Ioo 0 p, 0 ≤ i2P2UUPoly a z / (1 - z) := by
    intro z hz
    refine div_nonneg ?_ (sub_nonneg.mpr (hz.2.trans hp.2).le)
    unfold i2P2UUPoly
    nlinarith [sq_nonneg (log (a ^ 2 * (1 - z) / z) + 3)]
  have h := intervalIntegrable_and_integral_eq_of_nonneg' hp.1
    (fun z hz => i2P2UU_zResult_deriv ha ⟨hz.1, hz.2.trans hp.2⟩) hn
    (i2P2UU_zResult_tendsto_zero a)
    ((i2P2UU_zResult_deriv ha hp).continuousAt.continuousWithinAt.tendsto)
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hp.1.le).1 h.1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioo hn),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.1.le, h.2, sub_zero]

end QED.ThreeLoopD
