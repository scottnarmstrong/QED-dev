/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinMirrorOpen
public import QED.FourLoop.SetTwoB.TwinMirrorCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact symmetry of the full bilinear response on two ordinary photon differences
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

theorem mirror (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    locus (diff p q) (√x) (√y) = locus (diff x y) (√p) (√q) := by
  have hl : Share.correction (diff p q) (photonD (√x) (√y)) =
      Share.correction (diff x y) (photonD (√p) (√q)) := add_comm _ _
  rw [locus,locus,bareValue,bareValue,hl,open_swap hp hq hx hy,
    cross_value hp hq hx hy,cross_value hx hy hp hq,crossUnit_mirror x p,crossUnit_mirror x q,
    crossUnit_mirror y p,crossUnit_mirror y q]
  ring
end
end QED.ChainPilot.Twin.Line.Exchange
end
