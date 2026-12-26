/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndLadderLim.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicShare
public import QED.FourLoop.SetOne.CubicLadEquality
public import QED.FourLoop.SetOne.CubicLadHeavy
public import QED.FourLoop.SetOne.CubicLadLight
public import QED.FourLoop.SetOne.CubicLadLead
public import QED.ChainProof.SetCRegXFixedT
public import QED.ChainProof.SetCKRegLIn
public import QED.ChainProof.SetCRegBndLadderLim
import all QED.ChainProof.SetCRegBndLadderLim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The subtracted ladder converges to the same spectral function
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink
open QED.ChainProof.SetCUnitM (ladderDressedRadial)
open QED.TwoLoop.VPUnit
/-- At fixed spectral mass the radial ladder and slope share converge to the Stage K ladder pair. -/
theorem tendsto_ladder3_share (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    {T : ℝ} (hT : 4 ≤ T) :
    Tendsto (fun p : ℝ × ℝ => ladder3 P₀ p.1 p.2 T +
        (oneLoopF2 P₀.m p.1 - oneLoopF2 P₀.m p.2) *
          seShellSlope (line3 P₀.m p.1 p.2 T) P₀.m / 2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (lPair T)) := by
  have h1 : 1 ≤ T := by linarith only [hT]
  have ht := zero_lt_one.trans_le h1
  have hO := tendsto_ladderOuterLeadingCentered hm ht
  have hOl := tendsto_ladderOuterRemainder hm ht false
  have hOb := tendsto_ladderOuterRemainder hm ht true
  have hIl := tendsto_ladder_inner_leading_centered hm ht false
  have hIb := tendsto_ladder_inner_leading_centered hm ht true
  have hEl := tendsto_ladderInnerCenteredRemainder hm ht false
  have hEb := tendsto_ladderInnerCenteredRemainder hm ht true
  have hCt := (tendsto_ladder_charge_soft_centered hm).mul
    (tendsto_integral_reg3_regulators hm ht)
  have hS := ((tendsto_oneLoopF2_diff hm).mul (tendsto_seShellSlope_centered hm hT)).div_const 2
  have h := ((((hO.add (hOl.sub hOb)).add ((hIl.sub hIb).add (hEl.sub hEb))).add hCt).add hS)
  simp only [Bool.false_eq_true, ↓reduceIte, integral_zero, sub_zero] at h
  rw [outer_ladder_model_integral ht, inner_ladder_model_integral h1] at h
  have hl : lOuter T + 9 / 8 * oneLoopF2 1 √T +
        ((∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, lInR T 0 Y x) +
          ∫ Y in (0 : ℝ)..1, Y / 4 * log ((1 - Y) * T)) +
        17 / 24 * oneLoopF2 1 √T + (1 / 2) * shareSlopeLim T / 2 = lPair T := by
    rw [lPair, ladder_inner_stage_value ht]
    linarith only [ladder_slope_ct_identity ht]
  rw [hl] at h
  refine h.congr' ?_
  filter_upwards [eventually_xExact_mass_separation hm hT, eventually_regRange hm P₀.m]
    with p hp hp'
  have hpT : (p.1 / P₀.m) ^ 2 ≠ T := by linarith only [hp.2.2.1, ht]
  have hqT : (p.2 / P₀.m) ^ 2 ≠ T := by linarith only [hp.2.2.2, ht]
  have eO := main3_ladder_outer_eq_centered P₀ he hm hp.1 hp.2.1 h1
    ((div_le_one hm).2 hp'.2.1.le) ((one_le_div hm).2 hp'.2.2.le) hpT hqT
  have eI := main3_ladder_inner_eq_centered P₀ he hm hp.1 hp.2.1 h1 hpT hqT
  have eC := normalized_vertex3_eq_ladderDeltaOne he hm hp.1 hp.2.1 ht hpT hqT
  have eF := oneLoopF2_eq_one_div (μ := p.1) hm
  have eG := oneLoopF2_eq_one_div (μ := p.2) hm
  have eTail := photonTail_line3_scale_zero hm hp.1 (hp.1.trans hp.2.1) ht
  dsimp only at eO eI
  simp only [ladder3, kerNorm, mul_add, Complex.add_re, eF, eG, eTail]
  rw [← eO, eC]
  linarith only [eI]

end
end QED.ChainPilot.Cubic
end
