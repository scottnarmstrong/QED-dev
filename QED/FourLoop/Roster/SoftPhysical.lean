/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.MirrorAll
public import QED.FourLoop.Roster.SoftSelected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform on-shell evaluation of the actual raw II(c) sum
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.Conj QED.TwoLoop.Relabel QED.GradedProof.VP2
namespace QED.OrderNine.Campaign.Soft
noncomputable section
open Ledger
variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D : Ct} {p' p : Momentum}
open QED.PowerCounting QED.ChainProof.SetEFixed QED.Dirac QED.Graded
open QED.ChainProof.SetCMainB QED.ChainProof.SetCPauli QED.OneLoop
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit QED.TwoLoop.LimitCovariance
open Matrix QED.ChainProof.RepsIntBB
variable {Y : Amplitude} {Z : ℂ}
open QED.ChainPilot.Marked.Coil.Panel.Ports

theorem job (hp : Regulated P) (hd : OrderNine.lower P D) {j : Job}
    (hj : j ≠ .unassigned) (hv : j ≠ .V) : Law (raw (lookup roster) j) P D :=
  rows hp hd Mirror.checked hj hv

theorem physical (hp : QED.ChainPilot.KS.Physical P) (hd : OrderNine.lower P D)
    {η : ℝ} (hη : 0 < η) :
    At (raw (lookup roster) .IIc) (rawIIc P) η P D :=
  (job hp.toRegulated hd (j:=.IIc) (by decide) (by decide)).at_reading
    hp.toRegulated (raw_curve hp hd) hη
end
end QED.OrderNine.Campaign.Soft
end
