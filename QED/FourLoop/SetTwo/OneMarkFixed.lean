/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# II(a), II(b) and II(c) in a single allocation of counterterms
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open QED.ChainPilot.Dispersion.Continuation (exists_expansion)
open QED.ChainProof.SetANestedAt QED.ChainProof.SetAPauli
open QED.GradedProof.RPi4 QED.ChainProof.SetCRegDisp
open scoped Real

variable {A ρ : ℝ} {g : Scheme}

theorem evaluates (hg : Sends g) : Evaluates (contribution g) full := by
  intro P he hm
  apply Cutoffs.zip (Balance.reference he hm) (regulated he hm)
  exact fun _ _ _ h hx => ⟨hx,fun _ hd _ hη => at_fixed h.1 hd.lower hg hη⟩

theorem approximate (hg : Sends g) : Band (contribution g) A ρ ↔ ScalarBand full A ρ :=
  (evaluates hg).band

theorem exact (hg : Sends g) : Block (contribution g) A ↔ ScalarBand full A 0 :=
  (evaluates hg).block

theorem counts : ((Campaign.only roster .IIa).rows 9).length = 36 ∧ gradedCount roster .IIa = 153 := by
  have h : (((Campaign.only roster .IIa).rows 9).length,gradedCount roster .IIa) = (36,153) :=
    congrArg (fun x : List (ℕ × ℕ) => x[2]?.getD (0,0)) Ledger.counts
  exact Prod.mk.inj h

theorem together :
    Evaluates (contribution scheme) full ∧ Evaluates (Solitary.contribution scheme) Solitary.full ∧
    Block (Balance.contribution scheme) QED.ChainPilot.Same.value ∧
    Block (OrderNine.Nineteen.amplitude scheme) OrderNine.Nineteen.coefficient :=
  ⟨evaluates sends.1,Solitary.evaluates sends.2.1,Balance.physical sends.2.2,
    OrderNine.Nineteen.closed sends.2.2⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
