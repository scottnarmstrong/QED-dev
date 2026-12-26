/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetCRegDispPV, at general loop count.
-/
module


public import QED.FourLoop.SetTwo.SamePositive

/-!
# Uniform decoupling of two regulator fermions in a squared insertion
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

def cost (s x : ℝ) := |euclidean 1 s x|
def tailMass (s : ℝ) := ∫ x, cost s x ∂μ
theorem cost_eq (hs : 1 ≤ s) (hx : x ∈ Ioo (0:ℝ) 1) :
    cost s x = |setCLambda x| * setCDeltaAlpha x * bubble s x := by
  have hb := bounded hs hx
  have h : bubble 1 x = setCDeltaAlpha x := by simp [bubble,setCDeltaAlpha,setCKQ]
  rw [cost,euclidean,h,abs_mul,abs_mul,abs_of_nonneg hb.1,
    abs_of_nonneg (hb.1.trans hb.2),mul_assoc]

theorem tail_zero : Tendsto tailMass atTop (𝓝 0) := by
  rw [show 𝓝 (0:ℝ) = 𝓝 (∫ _, (0:ℝ) ∂μ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=cost) (fun x => ‖scalar x‖) ?_ ?_ scalar_formula.1.norm ?_
  · filter_upwards [eventually_ge_atTop 1] with s hs
    exact (product_int le_rfl hs).abs.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hb := bounded hs hx
    rw [Real.norm_of_nonneg (show 0 ≤ cost s x from abs_nonneg _),cost_eq hs hx,
      scalar,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (setCDeltaAlpha x)),sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hb.2 (mul_nonneg (abs_nonneg _) (hb.1.trans hb.2))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hc : Tendsto (fun s : ℝ => setCKQ x / s / 4) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x:=setCKQ x)).div_atTop tendsto_id).div_const 4
    have h : Tendsto (fun s => bubble s x) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with s hs using (bounded hs hx).1
      · filter_upwards [eventually_gt_atTop 0] with s hs using
          piHat_le_quarter (div_nonneg (qnn hx) hs.le)
    rw [← mul_zero (|setCLambda x| * setCDeltaAlpha x)]
    exact (h.const_mul _).congr' ((eventually_ge_atTop (1:ℝ)).mono fun s hs => (cost_eq hs hx).symm)

namespace PV
variable (R : PV)
theorem remainder (hx : x ∈ Ioo (0:ℝ) 1) :
    ‖R.physical x - scalar x‖ ≤ 2 * (cost R.a x + cost R.b x) := by
  obtain ⟨hn,hp⟩ := R.pol_bounds hx
  have h := abs_pvComb_piHat (qnn hx) R.ha R.hb R.charge R.mass
  have he : |R.pol x - setCDeltaAlpha x| ≤ bubble R.a x + bubble R.b x := by
    rw [R.pol_eq,add_sub_cancel_left]
    exact h
  rw [physical,scalar,← mul_sub,Real.norm_eq_abs,abs_mul,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg hn (hn.trans hp)),cost_eq R.ha hx,cost_eq R.hb hx]
  have hw : R.pol x + setCDeltaAlpha x ≤ 2 * setCDeltaAlpha x := by linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hw he (abs_nonneg _) (by linarith))
    (abs_nonneg (setCLambda x))).trans_eq ?_
  ring

theorem full_bound : |R.full - value| ≤ 2 * (tailMass R.a + tailMass R.b) := by
  have ha : Integrable (cost R.a) μ := (product_int le_rfl R.ha).abs
  have hb : Integrable (cost R.b) μ := (product_int le_rfl R.hb).abs
  have hi : Integrable (fun x => cost R.a x + cost R.b x) μ := ha.add hb
  rw [full_eq,← scalar_formula.2,← integral_sub R.integrable_physical scalar_formula.1,
    ← Real.norm_eq_abs,tailMass,tailMass,← integral_add ha hb,← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ hx => R.remainder hx)

theorem decoupling {ε : ℝ} (he : 0 < ε) :
    ∃ K ≥ (1:ℝ), ∀ R : PV, K ≤ R.a → K ≤ R.b → |R.full - value| < ε := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.mp tail_zero).2 (ε/4) (by positivity))
  refine ⟨max 1 K,le_max_left _ _,fun R ha hb => R.full_bound.trans_lt ?_⟩
  linarith [hK R.a ((le_max_right _ _).trans ha),hK R.b ((le_max_right _ _).trans hb)]
end PV

end
end QED.ChainPilot.Same
end
