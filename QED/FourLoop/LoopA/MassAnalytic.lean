/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.MassIntegral
public import Mathlib.Analysis.Analytic.Basic
import QED.DimReg.LPLiftAnalytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Positivity

/-!
# The integral with one massive photon is analytic in the squared mass

`analyticOnNhd_heavyLbl`: `heavyLbl` is analytic for `T > 0`. The function `s / (s + z)` is
holomorphic and at most `1` in absolute value for `Re z > 0`, so that the integral with a complex
squared mass is dominated by the integral with massless photons.
-/

public section

open MeasureTheory Set Filter Topology
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopA

/-- The factor `s / (s + z)` at a complex squared mass. -/
private noncomputable def massC (z : ℂ) (s : ℝ) : ℂ := (s : ℂ) / ((s : ℂ) + z)

private theorem massC_ofReal (T s : ℝ) : massC (T : ℂ) s = ((massPhoton T s : ℝ) : ℂ) := by
  unfold massC massPhoton; push_cast; rfl

private theorem add_ne_zero' {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) : (s : ℂ) + z ≠ 0 :=
  fun h => by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith

private theorem norm_massC_le {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) : ‖massC z s‖ ≤ 1 := by
  have h : s ≤ ‖(s : ℂ) + z‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  unfold massC
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
  exact (div_le_one (hs.trans_le h)).2 h

private theorem analyticAt_massC {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) :
    AnalyticAt ℂ (fun z => massC z s) z :=
  analyticAt_const.div (analyticAt_const.add analyticAt_id) (add_ne_zero' hz hs)

/-- The integrand at a complex squared mass. -/
private noncomputable def termC (z : ℂ) (q : ℝ × ℝ × ℝ) : ℂ := (integrand 1 q : ℂ) *
  (massC z (q.1 ^ 2) + massC z (q.2.1 ^ 2) + massC z (thirdSq q.1 q.2.1 q.2.2))

private theorem analytic_integral :
    AnalyticOnNhd ℂ (fun z => ∫ q in domain, termC z q) {z | 0 < z.re} := by
  refine QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated
    (isOpen_lt continuous_const Complex.continuous_re) (fun z _ => ?_) ?_ fun z₀ hz₀ => ?_
  · have h1 : AEStronglyMeasurable (fun q => (integrand 1 q : ℂ)) (volume.restrict domain) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (integrableOn_lblMaster one_pos).aestronglyMeasurable
    have h2 : Measurable (massC z) := by unfold massC; fun_prop
    exact h1.mul (((h2.comp (by fun_prop)).add (h2.comp (by fun_prop))).add
      (h2.comp measurable_thirdSq)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_domain fun q hq z hz => ?_
    exact analyticAt_const.mul (((analyticAt_massC hz (pow_pos hq.1 2)).add
      (analyticAt_massC hz (pow_pos hq.2.1 2))).add
        (analyticAt_massC hz (thirdSq_pos hq.1 hq.2.1 hq.2.2.1)))
  · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1
      (isOpen_lt continuous_const Complex.continuous_re) z₀ hz₀
    refine ⟨r, hr, fun q => |integrand 1 q| * 3,
      (integrableOn_lblMaster one_pos).norm.mul_const 3, fun z hz => ?_⟩
    have hz' : 0 < z.re := h hz
    refine ae_restrict_of_forall_mem measurableSet_domain fun q hq => ?_
    rw [termC, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (norm_add₃_le.trans ?_) (abs_nonneg _)
    linarith [norm_massC_le hz' (pow_pos hq.1 2), norm_massC_le hz' (pow_pos hq.2.1 2),
      norm_massC_le hz' (thirdSq_pos hq.1 hq.2.1 hq.2.2.1)]

/-- **The integral with one massive photon is analytic in the squared mass** `T > 0`. -/
theorem analyticOnNhd_heavyLbl : AnalyticOnNhd ℝ heavyLbl (Ioi 0) := by
  intro T hT
  have h : AnalyticAt ℂ (fun z => ∫ q in domain, termC z q) (T : ℂ) := analytic_integral _ (by
    simpa using hT)
  refine ((analyticAt_const (v := 1 / (24 * Real.pi))).mul h.re_ofReal).congr
    (Eventually.of_forall fun x => ?_)
  change 1 / (24 * Real.pi) * (∫ q in domain, termC x q).re = heavyLbl x
  have e : ∫ q in domain, termC x q =
      ((∫ q in domain, integrand 1 q * photonSum (massPhoton x) q : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [termC, massC_ofReal, photonSum]
    push_cast
    rfl
  rw [e, Complex.ofReal_re, heavyLbl]

end QED.FourLoop.LoopA
end
