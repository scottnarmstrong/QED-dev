/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndLadderLimIn.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicCenter
public import QED.ChainProof.SetCRegBndLadderLimIn
import all QED.ChainProof.SetCRegBndLadderLimIn
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving cutoffs, Pauli projections and heavy arguments
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink QED.TwoLoop.VPUnit
private theorem abs_photonTail_diff_le {a b T s t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hT : 0 < T) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let R := line3 1 a b T
    |photonTail R s - photonTail R t| ≤ (1 / T) * |s - t| := by
  intro R
  have h {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
      |photonTail R u - photonTail R v| ≤ (1 / T) * (v - u) := by
    have hi : IntegrableOn R (Ioi u) := by
      have hh := integrableOn_line3_shift ha (ha.trans_le hab) hT one_pos hu
      exact ((measurePreserving_add_left volume u).integrableOn_comp_preimage
        (measurableEmbedding_addLeft u) (s := Ioi u) (f := R)).1 (by
          rw [show (fun x : ℝ => u + x) ⁻¹' Ioi u = Ioi 0 by ext x; simp]
          exact hh)
    rw [photonTail_eq_Ioi, photonTail_eq_Ioi, intervalIntegral.integral_Ioi_sub_Ioi hi huv,
      ← Real.norm_eq_abs]
    rw [← abs_of_nonneg (sub_nonneg.mpr huv)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (f := R) fun x hx => ?_
    rw [uIoc_of_le huv] at hx
    have hx₀ := hu.trans hx.1.le
    rw [Real.norm_of_nonneg (line3_nonneg ha (ha.trans_le hab) hT one_pos hx₀)]
    have hb := line3_le_single one_pos ha hab hT hx₀
    rw [one_pow, mul_one] at hb
    exact hb.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hx₀))
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h hs hst
  · rw [abs_sub_comm (photonTail R s), abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h ht hts

/-- The subtracted tail converges at a nonnegative moving cutoff with a finite limit. -/
theorem tendsto_tail3_diff_moving {m T s₀ : ℝ}
    (hm : 0 < m) (hT : 0 < T) (hs₀ : 0 ≤ s₀) {s : ℝ × ℝ → ℝ}
    (hs : Tendsto s (𝓝[>] 0 ×ˢ atTop) (𝓝 s₀))
    (hsn : ∀ᶠ p in 𝓝[>] 0 ×ˢ atTop, 0 ≤ s p) :
    Tendsto (fun p : ℝ × ℝ =>
      photonTail (line3 1 (p.1 / m) (p.2 / m) T) 0 -
        photonTail (line3 1 (p.1 / m) (p.2 / m) T) (s p))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Real.log (1 + s₀ / T))) := by
  let R := fun p : ℝ × ℝ => line3 1 (p.1 / m) (p.2 / m) T
  have hsmall : Tendsto (fun p => photonTail (R p) s₀ - photonTail (R p) (s p))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
    have hb := ((tendsto_const_nhds (x := s₀)).sub hs).abs.const_mul (1 / T)
    rw [sub_self, abs_zero, mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_regRange one_pos 1, hsn] with p hp hsp
    rw [Real.norm_eq_abs]
    exact abs_photonTail_diff_le (div_pos hp.1 hm)
      (div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le) hT hs₀ hsp
  have h := (tendsto_tail3_diff_regulators hm hT hs₀).add hsmall
  rw [add_zero] at h
  refine h.congr fun p => ?_
  dsimp only [R]
  ring

/-- The dressed Pauli integral converges to the ordinary one at the spectral mass. -/
theorem tendsto_integral_reg3_regulators {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    Tendsto (fun p : ℝ × ℝ =>
      ∫ x in (0 : ℝ)..1, reg3 T ((p.1 / m) ^ 2) ((p.2 / m) ^ 2) x)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (oneLoopF2 1 √T)) := by
  simp_rw [← integral_ladderSoft_coefficient_eq]
  have hs : (∫ x in (0 : ℝ)..1, x ^ 2 / (shellArg 1 x + T)) = oneLoopF2 1 √T := by
    unfold oneLoopF2
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ _
    simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, ladderInnerMass,
      one_pow, mul_one, one_mul, Real.sq_sqrt hT.le]
    have hn : 1 - x ≠ 0 := sub_ne_zero.mpr hx₁.symm
    rw [div_add' _ _ _ hn, div_div_eq_mul_div]
    ring
  rw [← hs]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 1 / T) (Eventually.of_forall fun p => ?_) ?_ intervalIntegrable_const ?_
  · have hR : Measurable (fun x =>
        line3 1 (p.1 / m) (p.2 / m) T (shellArg 1 x)) :=
      (measurable_line3 1 (p.1 / m) (p.2 / m)).comp
        (measurable_const.prodMk (measurable_shellArg 1))
    exact ((measurable_id.pow_const (2 : ℕ)).mul hR).aestronglyMeasurable
  · filter_upwards [eventually_regRange one_pos 1] with p hp
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have ha := div_pos hp.1 hm
    have hb := div_pos (one_pos.trans hp.2.2) hm
    have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
    have hx' := shellArg_nonneg 1 (Ioc_subset_Icc_self hx)
    have hR := line3_nonneg ha hb hT one_pos hx'
    have hR' := line3_le_single one_pos ha hab hT hx'
    rw [one_pow, mul_one] at hR'
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hR)]
    exact (mul_le_of_le_one_left hR (pow_le_one₀ hx.1.le hx.2)).trans
      (hR'.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hx')))
  · filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx' : 0 < shellArg 1 x := by
      simp only [shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul]
      exact div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr (lt_of_le_of_ne hx.2 hx₁))
    simpa only [mul_one_div] using
      (tendsto_line3_regulators hm hT hx' tendsto_const_nhds).const_mul (x ^ 2)

/-- The photon and its derivative vanish at an argument escaping to infinity. -/
theorem tendsto_line3_and_deriv_atTop {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {s : ℝ × ℝ → ℝ} (hs : Tendsto s (𝓝[>] 0 ×ˢ atTop) atTop) :
    Tendsto (fun p => line3 1 (p.1 / m) (p.2 / m) T (s p))
        (𝓝[>] 0 ×ˢ atTop) (𝓝 0) ∧
      Tendsto (fun p => deriv (line3 1 (p.1 / m) (p.2 / m) T) (s p))
        (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  have he := (eventually_regRange one_pos 1).and (hs (Ioi_mem_atTop (0 : ℝ)))
  constructor
  · have h := (tendsto_const_div_sq 1).comp (tendsto_sqrt_atTop.comp hs)
    have h' : Tendsto (fun p => 1 / s p) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
      refine h.congr' ?_
      filter_upwards [he] with p hp
      dsimp only [Function.comp_def]
      rw [Real.sq_sqrt hp.2.le]
    refine squeeze_zero' ?_ ?_ h'
    · filter_upwards [he] with p hp
      exact line3_nonneg (div_pos hp.1.1 hm) (div_pos (one_pos.trans hp.1.2.2) hm)
        hT one_pos hp.2.le
    · filter_upwards [he] with p hp
      have hb := line3_le_single one_pos (div_pos hp.1.1 hm)
        (div_le_div_of_nonneg_right (hp.1.2.1.le.trans hp.1.2.2.le) hm.le) hT hp.2.le
      rw [one_pow, mul_one] at hb
      exact hb.trans (one_div_le_one_div_of_le hp.2 (le_add_of_nonneg_right hT.le))
  · refine squeeze_zero_norm' ?_ ((tendsto_const_div_sq 3).comp hs)
    filter_upwards [he] with p hp
    have hb := mul_abs_deriv_line3_le one_pos (div_pos hp.1.1 hm)
      (div_le_div_of_nonneg_right (hp.1.2.1.le.trans hp.1.2.2.le) hm.le) hT hp.2
    rw [one_pow, mul_one] at hb
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (3 / (s p + T)) / s p := (le_div_iff₀ hp.2).2 (by simpa only [mul_comm] using hb)
      _ ≤ (3 / s p) / s p := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hp.2 (le_add_of_nonneg_right hT.le)) hp.2.le
      _ = _ := by rw [div_div]; simp only [Function.comp_apply, pow_two]

end
end QED.ChainPilot.Cubic
end
