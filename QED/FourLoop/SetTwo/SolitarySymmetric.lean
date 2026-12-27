/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryEquivalent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Symmetrize after attaching both charge and mass terms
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

def symmetric (P : Params) (a b : ℝ) :=
  (pairValue P a b + localPart P a b + (pairValue P b a + localPart P b a)) / 2

theorem symmetric_swap (P : Params) (a b : ℝ) : symmetric P a b = symmetric P b a := by
  rw [symmetric,symmetric,add_comm (pairValue P a b + _)]

def balanced (P : Params) (v : ℝ × ℝ) :=
  Photon.Distinct.weight P v * symmetric P (mass v.1) (mass v.2)

theorem split (P : Params) : balanced P =
    fun v => (summand P v + summand P v.swap) / 2 := by
  funext v
  simp only [balanced,symmetric,summand,Photon.Distinct.weight,Prod.fst_swap,Prod.snd_swap]
  ring

theorem balanced_int (hp : Physical P) :
    Integrable (balanced P) square ∧ (∫ v, balanced P v ∂square) = full P := by
  obtain ⟨D,hd⟩ := hp.toRegulated.lower_exists
  have h : Integrable (summand P) (μ.prod μ) := (add_parts hp hd).1
  rw [split,square]
  refine ⟨(h.add h.swap).div_const _,?_⟩
  have hs : Integrable (fun v => summand P v.swap) (μ.prod μ) := h.swap
  rw [integral_div,integral_add h hs,integral_prod_swap,full,square]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
