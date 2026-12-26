/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisCombine
public import QED.FourLoop.SetTwo.CenterAxisScale
public import QED.FourLoop.SetTwo.CenterAxisPair
public import QED.FourLoop.SetTwo.CenterAxisSelfInner
public import QED.FourLoop.SetTwo.CenterAxisSelfOuter
public import QED.FourLoop.SetTwo.CenterAxisCornerInner
public import QED.FourLoop.SetTwo.CenterAxisCornerOuter
public import QED.FourLoop.SetTwo.CenterAxisMove
public import QED.FourLoop.SetTwo.DampedLineCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform signed bound for the renormalized host
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Centered
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

variable {ψ : ℝ → ℝ}
open QED.TwoLoop.UnitLLink

open QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose

open SpectralLift

/-- Every placement except the crossed pair, after the common logarithms and
tails have been removed. This estimate does not divide by the regulator gap. -/
theorem away (h : Ready T R) (hT : 4 ≤ T) (hm : 0 < P.m) (ha : 0 < lo P)
    (ha1 : lo P ≤ 1) (hb : 1 ≤ hi P) :
    |Frame.host P (restore P R) - Damped.crossedValue (lo P) (hi P) R| ≤ (2389/2)/√T := by
  have ht : 1 ≤ T := le_trans (by norm_num) hT
  have hab := ha1.trans hb
  have hL := ladder h ht ha ha1 hb
  have hSo := self_outer h ht ha ha1 hb
  have hSi := self_inner h ht ha (one_pos.trans_le hb)
  have hCo := corner_outer P h ht ha ha1 hb
  have hCi := corner_inner P h ha hab
  have hM := mass_error h ha ha1 hb hT
  have hU := slope_error h ht (lo P) (hi P)
  have hB := val_error h (lo P) (hi P)
  have hc := combine hL hSo hSi hCo hCi hM hU hB
  dsimp only [Frame.host]
  rw [normalize_restore hm,restored_val hm,restored_slope hm,value_as_val,mass_as_val,
      oneLoopF2_eq_one_div hm, oneLoopF2_eq_one_div (μ := P.Λ) hm]
  dsimp only [Frame.openTerms]
  rw [ladder_move P h ha hab true, ladder_move P h ha hab false,
      self_move P h ha hab true, self_move P h ha hab false,
      (corner_move P h ha hab true).2.2,(corner_move P h ha hab false).2.2]
  convert hc using 1
  congr 1
  unfold Damped.crossedValue dVm lo hi
  ring

/-- Include both crossed placements via the integrable simplex majorant. -/
theorem host_bound (h : Ready T R) (hT : 4 ≤ T) (hm : 0 < P.m) (ha : 0 < lo P)
    (ha1 : lo P ≤ 1) (hb : 1 ≤ hi P) :
    |Frame.host P (restore P R)| ≤ ((2389 + Damped.crossCost)/2) / √T := by
  have hc := (Damped.pair h.meas h.mild (lo P) (hi P)).2
  have he := away h hT hm ha ha1 hb
  have hall := (abs_add_le _ _).trans (add_le_add he hc)
  rw [sub_add_cancel] at hall
  exact hall.trans_eq (by ring)
end
end QED.ChainPilot.Centered
end
