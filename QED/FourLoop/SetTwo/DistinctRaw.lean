/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SoftPhysical
public import QED.FourLoop.SetTwo.DistinctPauli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform on-shell evaluation of the six raw II(b) diagrams at fixed regulators
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)
open QED.ChainPilot.Mixed (basis Ends)
open QED.OrderNine.Campaign
variable {r : ℕ} {p' p : Vec} {S : Outer r}

open QFT.Corner (one_has)
open QED.ChainProof.SetALinkV QED.ChainProof.SetANest QED.PowerCounting.Detour
open QED.OrderNine.Campaign.Ledger
variable {N : ℕ} {H : Host}
variable {q : ℂ} {u : ℝ} {i : Fin 6}
open Ports
variable {n a : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB

open Metric
variable {v : ℝ × ℝ}

def rawIIb (P : Params) (D : Ct) := Soft.reading P (∫ v, response P D v ∂square)

theorem raw_curve (hp : Physical P) (hd : OrderNine.lower P D) :
    PiecePauli P.m (Soft.value (Campaign.raw (lookup roster) .IIb) P D)
      (∫ v, response P D v ∂square) := by
  refine Soft.near (pauli hp hd).2 ?_
  filter_upwards [Unity.nearby hp.toRegulated] with u h
  exact (resolved hp hd h.1).2

theorem physical (hp : Physical P) (hd : OrderNine.lower P D)
    {η : ℝ} (hη : 0 < η) :
    OrderNine.At (Campaign.raw (lookup roster) .IIb) (rawIIb P D) η P D :=
  (Soft.job hp.toRegulated hd (j:=.IIb) (by decide) (by decide)).at_reading
    hp.toRegulated (raw_curve hp hd) hη
end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end
