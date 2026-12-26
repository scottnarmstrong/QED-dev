/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryFixed
public import QED.FourLoop.Statement.OnShellScalar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A necessary and sufficient error test for the six bare II(b) diagrams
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

variable {A ρ : ℝ} {g : Scheme}

theorem evaluates (hg : Sends g) : Evaluates (contribution g) full := by
  intro P he hm
  apply Cutoffs.zip (Balance.reference he hm) (regulated he hm)
  exact fun _ _ _ h hx => ⟨hx,fun _ hd _ hη => at_fixed h.1 hd.lower hg hη⟩

theorem approximate (hg : Sends g) : Band (contribution g) A ρ ↔ ScalarBand full A ρ :=
  (evaluates hg).band

theorem exact (hg : Sends g) : Block (contribution g) A ↔ ScalarBand full A 0 :=
  (evaluates hg).block

theorem counts :
    ((Campaign.only roster .IIb).rows 9).length = 6 ∧ gradedCount roster .IIb = 54 ∧
    Spectator.targets.length = 15 := by
  have h : (((Campaign.only roster .IIb).rows 9).length,gradedCount roster .IIb) = (6,54) :=
    congrArg (fun x : List (ℕ × ℕ) => x[3]?.getD (0,0)) Ledger.counts
  exact ⟨(Prod.mk.inj h).1,(Prod.mk.inj h).2,Spectator.fifteen⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
