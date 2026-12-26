/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryPair
public import QED.FourLoop.Results.NineteenResidual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# II(b) including all level-one transfers as a two-mass integral at fixed regulators
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil.Panel.Solitary
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}
open OrderNine.Campaign OrderNine.Campaign.Ledger
open Tube (oneLoop)
variable {r : ℕ}
open QED.OrderNine.VertexReduction (Core)
open QED.OrderNine.Campaign.Spectator (up bills price)
variable {c : Core}
open Photon (plain vp feed_eq)
open QED.ChainPilot.KS (Physical)
variable {i : Fin 5} {S : Outer 1}
open QFT.Corner (J μ inside)
open Photon.Distinct (part density)
open QED.ChainPilot.Same.Folded (mass profileAt)
open QFT.Fold.Extension (region)
open QFT.Fold.Extension QFT.Fold
open QED.ChainPilot.Same.Folded
open Photon (scale scalar)
open Photon.Distinct (weight_int part_eq)
open QED.ChainProof.SetANest
variable {u T : ℝ}
open Ports
variable {n a : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.Cubic (charge)
open QED.ChainProof.SetCRegDisp
open QED.TwoLoop.VPHalf QED.ChainProof.HCSide
open scoped Real
open Donor (Slice)
variable {s : Slice}
open QED.ChainProof.SetCK
open QFT.Corner (square)
variable {v : ℝ × ℝ}

def deduct : Change := fun P => shift (portion P)
def Sends (g : Scheme) := g.spectator = deduct

def scheme : Scheme := {Balance.scheme with spectator := deduct}

theorem sends : Sends scheme ∧ Balance.Sends scheme := ⟨rfl,rfl⟩

def contribution (g : Scheme) := routed (lookup roster) g .IIb

theorem rewrite_wire {X Y : Amplitude} {x : ℂ} {η : ℝ} {f g : Change}
    (he : f P D = g P D)
    (h : OrderNine.At (X + (Y - alter Y f)) x η P D) :
    OrderNine.At (X + (Y - alter Y g)) x η P D := by
  simp only [OrderNine.At,Pi.add_apply,Pi.sub_apply,alter,he] at h ⊢
  exact h

theorem at_fixed (hp : Physical P) (hd : OrderNine.lower P D) {g : Scheme}
    (hg : Sends g) {η : ℝ} (hη : 0 < η) :
    OrderNine.At (contribution g) (full P) η P D := by
  have h := (Photon.Distinct.physical hp hd (half_pos hη)).add
    (share hp (compatible hd) (portion P) (half_pos hη))
  rw [add_halves,←ofReal_add,←(add_parts hp hd).2] at h
  rw [contribution,Campaign.charge_pair,show g.spectator = _ from hg]
  exact rewrite_wire (f:=fun _ => shift (portion P)) rfl h

theorem collection (hp : Physical P) (hd : OrderNine.lower P D)
    {η : ℝ} (hη : 0 < η) :
    OrderNine.At (contribution scheme) (full P) η P D ∧
    Integrable (summand P) square ∧
    OrderNine.Block (OrderNine.Nineteen.amplitude scheme) OrderNine.Nineteen.coefficient :=
  ⟨at_fixed hp hd sends.1 hη,(add_parts hp hd).1,OrderNine.Nineteen.closed sends.2⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
