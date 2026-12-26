/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SoftAt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A local limit suffices for the symmetry and projection argument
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

theorem rows (hp : Regulated P) (hd : OrderNine.lower P D)
    (h : ∀ N, Mirror.closed (roster.rows N) (roster.rows N) = true) {j : Job}
    (hj : j ≠ .unassigned) (hv : j ≠ .V) : Law (raw (lookup roster) j) P D := by
  rw [raw,ite_eq_right hv,add_zero,assigned _ _ hj]
  exact law hp hd _ (fun _ _ hs => Mirror.grade (T:=roster) h hs)
    (fun _ _ hs => (included _ hs).1.1.1.1)

theorem near {F : Piece} (h : PiecePauli P.m F Z)
    (hv : ∀ᶠ u in 𝓝 (0:ℝ), relation Y P D (curveMomentum P.m u) (restMomentum P.m)
      (F (curveMomentum P.m u) (restMomentum P.m))) :
    PiecePauli P.m (value Y P D) Z :=
  Unity.congr_near h (hv.mono fun _ hu => (value_eq hu).symm)

open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QFT.Corner (square)

def rawIIc (P : Params) := reading P (∫ v, Uniform.response P v ∂square)

theorem raw_curve (hp : Physical P) (hd : OrderNine.lower P D) :
    PiecePauli P.m (value (raw (lookup roster) .IIc) P D)
      (∫ v, Uniform.response P v ∂square) := by
  refine near (Uniform.exchange hp hd).2 ?_
  filter_upwards [Unity.nearby hp.toRegulated] with u h
  exact (Photon.resolved hp hd h.1).2
end
end QED.OrderNine.Campaign.Soft
end
