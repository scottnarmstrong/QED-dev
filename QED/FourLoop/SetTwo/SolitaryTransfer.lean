/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryResponse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact change in III with the normalized magnetic projection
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

def total (P : Params) (D : Ct) := ∫ u, response P (Spectator.offset P D) u ∂μ

theorem sub_limit {F G : SetCMainB.Piece} {x y : ℂ} {m : ℝ}
    (hf : PiecePauli m F x) (hg : PiecePauli m G y) :
    PiecePauli m (F - G) (x - y) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact hf.add hg.neg

theorem curve (hp : Physical P) (hd : Compatible P D) (s : Slice) :
    PiecePauli P.m (Soft.value (wire s) P D) (total P D - total P (shift s D)) := by
  refine Soft.near (sub_limit (pauli hp hd).2 (pauli hp (shifted s hd)).2) ?_
  filter_upwards [Unity.nearby hp.toRegulated] with u hu
  unfold Soft.relation
  rw [charged]
  exact fun μ i j => ((resolved hp hd hu.1).2 μ i j).sub
    ((resolved hp (shifted s hd) hu.1).2 μ i j)

theorem share (hp : Physical P) (hd : Compatible P D) (s : Slice)
    {η : ℝ} (hη : 0 < η) :
    OrderNine.At (wire s) (amount P s) η P D := by
  have h := (holds hp hd s).at_reading hp.toRegulated (curve hp hd s) hη
  rw [total,total,integrated hp hd,normalize hp.toRegulated] at h
  exact h
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
