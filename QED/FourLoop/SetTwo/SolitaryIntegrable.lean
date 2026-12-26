/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryShell
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Extract separate absolute bounds for the charge and mass pieces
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

theorem measure_int (hp : Physical P) (hd : Compatible P D) (s : Slice) :
    Integrable (measureTerm P s) μ := by
  have he := hp.he
  have hπ := Real.pi_ne_zero
  have hc : Unity.divisor P * (factor P:ℂ) ≠ 0 :=
    mul_ne_zero (Unity.divisor_ne hp.toRegulated) (ofReal_ne_zero.mpr
      (div_ne_zero (pow_ne_zero _ he) (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))))
  have hh := ((pauli hp hd).1.sub (pauli hp (shifted s hd)).1).const_mul
    (Unity.divisor P * (factor P:ℂ))⁻¹
  refine hh.re.congr (Eventually.of_forall fun u => ?_)
  change ((Unity.divisor P * (factor P:ℂ))⁻¹ *
    (response P (Spectator.offset P D) u - response P (Spectator.offset P (shift s D)) u)).re = _
  rw [reduced,inv_mul_cancel_left₀ hc,ofReal_re]

theorem charge_int (hp : Physical P) (hd : Compatible P D) :
    Integrable (massBand P (chargeKernel P)) μ := by
  refine (measure_int hp hd ⟨1,1,1⟩).congr (Eventually.of_forall fun u => ?_)
  unfold measureTerm massBand kernel
  ring

theorem mass_int (hp : Physical P) (hd : Compatible P D) :
    Integrable (massBand P (massKernel P)) μ := by
  refine (measure_int hp hd ⟨0,0,1/2⟩).congr (Eventually.of_forall fun u => ?_)
  unfold measureTerm massBand kernel
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
