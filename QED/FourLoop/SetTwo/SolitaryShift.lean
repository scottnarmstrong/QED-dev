/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryPauli
public import QED.FourLoop.Roster.DonorChange
public import QED.FourLoop.Roster.SoftDifference
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Vary level one independently of the level-two transfer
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

def shift (s : Slice) (D : Ct) : Ct where
  d₁ f k := D.d₁ f k - if k = 1 then s.charge else 0
  d₂ f k := D.d₂ f k - if k = 1 then s.kinetic else 0
  dm f k := D.dm f k - if k = 1 then s.mass else 0
  d₃ := D.d₃

theorem only (s : Slice) (D : Ct) : Spectator.Only D (shift s D) := by
  refine ⟨rfl,fun f n hn => ?_⟩
  simp [shift,hn]

theorem shifted (s : Slice) (hd : Compatible P D) : Compatible P (shift s D) := by
  refine ⟨fun f j h => ?_, hd.photon⟩
  obtain ⟨h₁,h₂,h₃⟩ := hd.shared f j h
  simp only [shift,h₁,h₂,h₃,and_self]

def wire (s : Slice) := Campaign.raw (lookup roster) .III -
  alter (Campaign.raw (lookup roster) .III) (fun _ => shift s)

theorem alter_law {Y : Amplitude} (f : Change) (h : Soft.Law Y P (f P D)) :
    Soft.Law (alter Y f) P D := ⟨h.cov,h.mirror,h.fixed⟩

theorem holds (hp : Physical P) (hd : Compatible P D) (s : Slice) :
    Soft.Law (wire s) P D := by
  have h (E : Ct) (he : Compatible P E) :=
    Soft.on_job hp.toRegulated he.shared (j:=.III) (by decide) (by decide)
  exact (h D hd).sub (alter_law (fun _ => shift s) (h _ (shifted s hd)))

theorem charged (s : Slice) (P : Params) (D : Ct) :
    wire s P D = Spectator.borrowed P D - Spectator.borrowed P (shift s D) :=
  Spectator.exact_sub (only s D) P
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
