/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLineOrdinary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exchanging the resolved and ordinary photon at a common radial node
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Line.Exchange
noncomputable section
open QED.ChainPilot.Marked.Coil.Panel.Ports
open Share (locus one two one_deriv two_deriv)
open Ward.Host (bareValue)
variable {a b c C K T s t x y p q N M A B U : ℝ} {P : Params}
variable {R S V : ℝ → ℝ}

open Frame
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.UnitLGraphReduce (ae_simplexPoint_pos)
open QED.TwoLoop.UnitLGraph QED.TwoLoop.UnitSCGraph QED.TwoLoop.UnitXGraph
open Cubic (crossAt)
variable {u v W H F G E : ℝ}

def ordinaryPart (F G E W H p x : ℝ) :=
  F / (E+x*H+p*W)^2 + G / (E+x*H+p*W)

theorem ordinary_swap (F G E W H p x : ℝ) :
    ordinaryPart F G E W H p x = ordinaryPart F G E H W x p := by
  rw [ordinaryPart,ordinaryPart,add_right_comm E]

theorem single_node (hw : 0 < W) (hp : 0 < p) (ht : 0 < t) :
    -(F/W^2) * (-one p (t/W) * one p (t/W)) + G/W * one p (t/W) =
    F / (t+p*W)^2 + G / (t+p*W) := by
  rw [one,show t/W+p=(t+p*W)/W by field_simp,inv_div]
  field_simp

theorem double_node (F G : ℝ) (he : 0 ≤ E) (hw : 0 < W) (hh : 0 < H)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    node F G E W H x (diff p q) =
      ordinaryPart F G E W H p x - ordinaryPart F G E W H q x := by
  have ht := add_pos_of_nonneg_of_pos he (mul_pos hx hh)
  have hs := div_pos ht hw
  simp only [Frame.node,diff_eq hp hq,Pi.sub_apply,
    deriv_sub (one_deriv hp hs.le).differentiableAt (one_deriv hq hs.le).differentiableAt,
    (one_deriv hp hs.le).deriv,(one_deriv hq hs.le).deriv,ordinaryPart]
  rw [← single_node hw hp ht,← single_node hw hq ht]
  ring

theorem span_swap (F G : ℝ) (he : 0 ≤ E) (hw : 0 < W) (hh : 0 < H)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    span F G E W H x y (diff p q) = span F G E H W p q (diff x y) := by
  rw [span,span,double_node F G he hw hh hp hq hx,double_node F G he hw hh hp hq hy,
    double_node F G he hh hw hx hy hp,double_node F G he hh hw hx hy hq,
    ordinary_swap F G E W H p x,ordinary_swap F G E W H q x,
    ordinary_swap F G E W H p y,ordinary_swap F G E W H q y]
  ring
end
end QED.ChainPilot.Twin.Line.Exchange
end
