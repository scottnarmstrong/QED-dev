/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryShift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The complete Pauli response to the level-one shift on the marked host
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

def kernel (P : Params) (s : Slice) (T : ℝ) :=
  (3*s.charge - 2*s.kinetic) * chargeKernel P T +
    2*(s.mass - s.kinetic) * massKernel P T

def measureTerm (P : Params) (s : Slice) (u : ℝ) :=
  Photon.Distinct.density P u * kernel P s (mass u)

def amount (P : Params) (s : Slice) := 16*π^4 * ∫ u, measureTerm P s u ∂μ

def factor (P : Params) := P.e^8/(16*π^4)

theorem difference (s : Slice) (P : Params) (D : Ct) (T : ℝ) :
    size P (Spectator.offset P D) T - size P (Spectator.offset P (shift s D)) T =
      factor P * kernel P s T := by
  simp only [size,Local.d₁,Local.d₂,Local.dm,Spectator.offset,shift,ite_true,factor,kernel]
  ring

theorem reduced (s : Slice) (P : Params) (D : Ct) (u : ℝ) :
    response P (Spectator.offset P D) u - response P (Spectator.offset P (shift s D)) u =
      Unity.divisor P * (factor P:ℂ) * (measureTerm P s u:ℂ) := by
  rw [response,response,←mul_sub,←mul_sub,←ofReal_sub,difference,measureTerm]
  push_cast
  ring

theorem integrated (hp : Physical P) (hd : Compatible P D) (s : Slice) :
    (∫ u, response P (Spectator.offset P D) u ∂μ) -
    (∫ u, response P (Spectator.offset P (shift s D)) u ∂μ) =
      Unity.divisor P * (factor P:ℂ) * ((∫ u, measureTerm P s u ∂μ : ℝ):ℂ) := by
  rw [← integral_sub (pauli hp hd).1 (pauli hp (shifted s hd)).1]
  simp_rw [reduced]
  rw [integral_const_mul,integral_complex_ofReal]

theorem normalize (hp : Regulated P) (s : Slice) :
    Soft.reading P
      (Unity.divisor P * (factor P:ℂ) * ((∫ u, measureTerm P s u ∂μ : ℝ):ℂ)) =
    amount P s := by
  rw [Soft.reading,mul_assoc,mul_div_cancel_left₀ _ (Unity.divisor_ne hp),←ofReal_mul,
    ofReal_re,amount,factor]
  have hπ := Real.pi_ne_zero
  have he := hp.he
  field_simp
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
