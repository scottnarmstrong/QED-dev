/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowMarginal
public import QED.Polylog.LiN
import QED.Polylog.DilogPM
import QED.Polylog.ExtraIntegrals

/-!
# The scalar lower length moment

Factor the residual simplex length at the two roots of the threshold.
Its logarithm splits into two dilogarithmic primitives and one logarithm
constant in the angular coordinate.
-/

public section

open Set Real MeasureTheory QED.Polylog
open scoped Interval

namespace QED.ThreeLoopD

private theorem i2P2Ul_low_logDiv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntegrableOn (fun u => log (1-u)/u) (Ioo a b) ∧
      (∫ u in Ioo a b, log (1-u)/u) = Li₂ a-Li₂ b := by
  have hU : Ioo a b ⊆ Ioo (0 : ℝ) 1 :=
    fun _ h => ⟨ha.trans h.1,h.2.trans_le hb⟩
  have hi := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    intervalIntegrable_and_integral_log_one_sub_div.1).mono_set hU
  have hc : ContinuousOn (fun u => -Li₂ u) (Icc a b) :=
    continuousOn_Li₂.neg.mono (fun _ h =>
      ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (ha.le.trans h.1),h.2.trans hb⟩)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
    (fun u hu => (hasDerivAt_Li₂' (hU hu)).neg.congr_deriv (by ring))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hi)
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at h
  exact ⟨hi,h.trans (by ring)⟩

private theorem i2P2Ul_low_logDiv_scale {l r : ℝ} (hl : 0 < l) (hlr : l < r) :
    IntegrableOn (fun u => log (1-u/r)/u) (Ioo l r) ∧
      (∫ u in Ioo l r, log (1-u/r)/u) = Li₂ (l/r)-π^2/6 := by
  have hr := hl.trans hlr
  have ha := div_pos hl hr
  have hb := (div_lt_one hr).2 hlr
  obtain ⟨hi,hv⟩ := i2P2Ul_low_logDiv ha hb.le (le_refl 1)
  let f (u : ℝ) := log (1-u)/u
  have hg (u : ℝ) : r⁻¹*f (u/r) = log (1-u/r)/u := by
    unfold f
    rw [div_div_eq_mul_div, ← mul_div_assoc, mul_comm (log (1-u/r)) r, inv_mul_cancel_left₀ hr.ne']
  have hi' := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).2 hi).comp_mul_left
    (c := r⁻¹)
  have ei : (l/r)/r⁻¹ = l := by field_simp
  have ej : (1:ℝ)/r⁻¹ = r := by simp
  rw [ei,ej] at hi'
  have hv' := intervalIntegral.integral_comp_div (a := l) (b := r) f hr.ne'
  rw [div_self hr.ne', intervalIntegral.integral_of_le hlr.le,
    intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at hv'
  simp only [smul_eq_mul] at hv'
  refine ⟨?_,?_⟩
  · have hi'' : IntegrableOn (fun u => f (u/r)) (Ioo l r) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlr.le).1 (by
        simpa only [f, div_eq_mul_inv, mul_comm] using hi')
    exact (integrableOn_congr_fun (fun u _ => hg u) measurableSet_Ioo).1
      (hi''.const_mul (r⁻¹))
  · simp_rw [← hg]
    rw [integral_const_mul, hv', inv_mul_cancel_left₀ hr.ne']
    exact hv.trans (by rw [Li₂_one])

private theorem i2P2Ul_low_logR {l r u : ℝ} (hl : 0 < l) (hs : l+r = 1)
    (hu : u ∈ Ioo l r) :
    log (1-u-l*r/u) = log r+log (1-l/u)+log (1-u/r) := by
  have hu0 := hl.trans hu.1
  have hr := hu0.trans hu.2
  have ha := sub_pos.mpr ((div_lt_one hu0).2 hu.1)
  have hb := sub_pos.mpr ((div_lt_one hr).2 hu.2)
  have he : 1-u-l*r/u = r*(1-l/u)*(1-u/r) := by
    conv_lhs => rw [← hs]
    field_simp [hu0.ne', hr.ne']
    ring
  rw [he, log_mul (mul_pos hr ha).ne' hb.ne', log_mul hr.ne' ha.ne']

private theorem i2P2Ul_lowA_roots {l r : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < 1)
    (hs : l+r = 1) :
    (∫ u in Ioo l r, i2P2Ul_lowWeightZero u (l*r/u)/u) =
      3*(Li₂ l-Li₂ r)-log r*log (r/l)-2*(Li₂ (l/r)-π^2/6) := by
  have hr0 := hl.trans hlr
  let B (u : ℝ) := log (1-u)
  let C (u : ℝ) := log (1-l*r/u)
  let D (u : ℝ) := log (1-u/r)
  let E (u : ℝ) := log (1-l/u)
  have ei (u : ℝ) (hu : u ∈ Ioo l r) : D (l*r/u)/u = E u/u := by
    dsimp only [D,E]
    congr 3
    field_simp [hr0.ne',(hl.trans hu.1).ne']
  obtain ⟨hB,vB⟩ := i2P2Ul_low_logDiv hl hlr.le hr.le
  obtain ⟨hD,vD⟩ := i2P2Ul_low_logDiv_scale hl hlr
  have hC := (integrableOn_i2P2Ul_low_involution hl B).1 hB
  have hE := (integrableOn_congr_fun ei measurableSet_Ioo).1
    ((integrableOn_i2P2Ul_low_involution hl D).1 hD)
  have vC := (i2P2Ul_low_involution hl B).symm.trans vB
  have vE := (setIntegral_congr_fun measurableSet_Ioo ei).symm.trans
    ((i2P2Ul_low_involution hl D).symm.trans vD)
  have hi : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo l r) := by
    have hc : ContinuousOn (fun u : ℝ => u⁻¹) (Icc l r) :=
      continuousOn_id.inv₀ (fun u hu => (hl.trans_le hu.1).ne')
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hv : (∫ u in Ioo l r, u⁻¹) = log (r/l) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlr.le]
    exact integral_inv_of_pos hl hr0
  have hf (u : ℝ) (hu : u ∈ Ioo l r) : i2P2Ul_lowWeightZero u (l*r/u)/u =
      3/2*(B u/u+C u/u)-log r*u⁻¹-(D u/u+E u/u) := by
    unfold i2P2Ul_lowWeightZero
    rw [i2P2Ul_low_logR hl hs hu]
    dsimp only [B,C,D,E]
    ring
  change IntegrableOn (fun u => B u/u) (Ioo l r) at hB
  change IntegrableOn (fun u => C u/u) (Ioo l r) at hC
  change IntegrableOn (fun u => D u/u) (Ioo l r) at hD
  change IntegrableOn (fun u => E u/u) (Ioo l r) at hE
  change (∫ u in Ioo l r, B u/u) = _ at vB
  change (∫ u in Ioo l r, C u/u) = _ at vC
  change (∫ u in Ioo l r, D u/u) = _ at vD
  change (∫ u in Ioo l r, E u/u) = _ at vE
  have hBC : IntegrableOn (fun u => B u/u+C u/u) (Ioo l r) := hB.add hC
  have hDE : IntegrableOn (fun u => D u/u+E u/u) (Ioo l r) := hD.add hE
  have hP : IntegrableOn (fun u => 3/2*(B u/u+C u/u)) (Ioo l r) := hBC.const_mul _
  have hR : IntegrableOn (fun u => log r*u⁻¹) (Ioo l r) := hi.const_mul _
  have hPR : IntegrableOn (fun u => 3/2*(B u/u+C u/u)-log r*u⁻¹) (Ioo l r) := hP.sub hR
  rw [setIntegral_congr_fun measurableSet_Ioo hf, integral_sub hPR hDE,
    integral_sub hP hR, integral_const_mul, integral_const_mul,
    integral_add hB hC, integral_add hD hE, vB,vC,hv,vD,vE]
  ring

/-- Closed form of the lower length moment. -/
theorem i2P2Ul_lowA_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    i2P2Ul_lowA t = -(π^2/6)-2*Li₂ t-6*Li₂ (-t)-4*log t*log (1+t) := by
  obtain ⟨hl,hlr,hr,hs,hq⟩ := i2P2Ul_low_endpoints ht
  rw [i2P2Ul_lowA, ← hq, i2P2Ul_lowA_roots hl hlr hr hs]
  have h1 : 0 < 1+t := by linarith [ht.1]
  have e1 : i2P2Ul_lowL t/i2P2Ul_lowR t = t := by
    unfold i2P2Ul_lowL i2P2Ul_lowR
    field_simp
  have e2 : i2P2Ul_lowR t/i2P2Ul_lowL t = t⁻¹ := by
    unfold i2P2Ul_lowL i2P2Ul_lowR
    field_simp [ht.1.ne',h1.ne']
  rw [e1,e2, log_inv, i2P2Ul_lowL, i2P2Ul_lowR, ← Li_two,
    Li_two_div_one_add ht, Li_two_inv_one_add ht,
    one_div, log_inv]
  ring

end QED.ThreeLoopD
