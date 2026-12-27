/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLineAxis
public import QED.FourLoop.SetTwoB.TwinLineMaps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The signed response is a linear function on regular photon lines
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open QED.ChainPilot.Marked.Coil.Panel.Ports
open Share (locus one two one_deriv two_deriv)
open Ward.Host (bareValue)
variable {a b c C K T s t x y p q N M A B U : ℝ} {P : Params}
variable {R S V : ℝ → ℝ}

theorem correction_map (V : ℝ → ℝ) : Map (fun R => Share.correction R V) := by
  have hc (R : ℝ → ℝ) : Share.correction R V = Share.correction V R := add_comm _ _
  refine ⟨fun {R S} hr hs => ?_,fun {R} hr c => ?_,fun he => local_same he _⟩
  · rw [hc,hc R,hc S,Share.add hr.good hs.good]
  rw [hc,hc R,Share.scale hr.good]

theorem ordered (ha : 0 < a) (hb : a ≤ b) : Map (fun R => bareValue a b R) := by
  have hx := sq_pos_of_pos ha
  have hy := pow_le_pow_left₀ ha.le hb 2
  have hL := fun o => chart_map (Frame.chartL OrderNine.unit hx hy o)
  have hS := fun o => chart_map (Frame.chartS OrderNine.unit hx hy o)
  have hC := fun o => chart_map (Frame.chartC OrderNine.unit hx hy o)
  have hX := chart_map (cross_chart a b)
  exact (((hL true).sum (hL false)).sum
    (((((hC true).sum (hC false)).sum (hS true)).sum (hS false)).mult 2)).sum (hX.mult 2)

theorem reverse_bare (R : ℝ → ℝ) (a b : ℝ) :
    bareValue a b R = -bareValue b a R := by
  have hl (o : Bool) : Frame.ladder o (a^2) (b^2) R = - Frame.ladder o (b^2) (a^2) R := by
    funext w; exact (neg_sub ..).symm
  have hs (o : Bool) : Frame.self o (a^2) (b^2) R = - Frame.self o (b^2) (a^2) R := by
    funext w; exact (neg_sub ..).symm
  have hc (o : Bool) : Frame.corner o (a^2) (b^2) R = - Frame.corner o (b^2) (a^2) R := by
    funext w; exact (neg_sub ..).symm
  have hx : cross a b R = - cross b a R := by funext w; exact (neg_sub ..).symm
  simp only [bareValue,Frame.openTerms,Frame.onSimplex,hl,hs,hc,hx,Pi.neg_apply,integral_neg]
  ring

theorem response (ha : 0 < a) (hb : 0 < b) : Map (fun R => locus R a b) := by
  have h : Map (fun R => bareValue a b R) := by
    rcases le_total a b with he|he
    · exact ordered ha he
    rw [show (fun R => bareValue a b R) = fun R => (-1:ℝ) * bareValue b a R from
      funext (fun R => by rw [reverse_bare,neg_one_mul])]
    exact (ordered hb he).mult _
  exact h.sum (correction_map _)
end
end QED.ChainPilot.Twin.Line
end
