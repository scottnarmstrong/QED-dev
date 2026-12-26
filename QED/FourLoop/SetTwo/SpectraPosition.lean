/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.ResolveSquare
public import QED.FourLoop.SetTwo.PanelCombine
public import QED.FourLoop.Statement.KsPhoton
public import QED.FourLoop.SetTwo.SameFoldCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Every polarization virtuality on the tilted energy strip belongs to the common domain
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}

def scale (P : Params) (k : CVec) := dotC k k / (P.m:ℂ)^2

theorem diagonal (t : ℂ) (y : Space) :
    height (dotC (mk t y) (mk t y)) =
      sq3 y + 5*t.im^2 - Tube.transverse t ^ 2 := by
  rw [dotC_mk]
  simp only [height,Tube.transverse,add_re,add_im,neg_re,neg_im,
    ofReal_re,ofReal_im,pow_two,mul_re,mul_im]
  ring

theorem valid (hm : 0 < P.m) (hz : z ∈ strip P.m) (y : Space) :
    scale P (mk z y) ∈ region := by
  change -1 < height _
  have he (v : ℂ) : height (v/(P.m:ℂ)^2) = height v/P.m^2 := by
    rw [← ofReal_pow,height,height,div_ofReal_re,div_ofReal_im]
    ring
  rw [scale,he,diagonal,lt_div_iff₀ (sq_pos_of_pos hm)]
  have h : |Tube.transverse z| < P.m/2 := hz
  have h' := pow_lt_pow_left₀ (h.trans (half_lt_self hm)) (abs_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_abs] at h'
  linarith [sq3_nonneg y,sq_nonneg z.im]

theorem scale_analytic (P : Params) (y : Space) :
    AnalyticOnNhd ℂ (fun z => scale P (mk z y)) (strip P.m) := by
  simp only [scale,dotC_mk]
  intro z _
  exact ((analyticAt_id.pow 2).neg.add analyticAt_const).div_const
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
