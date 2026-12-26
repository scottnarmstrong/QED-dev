/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryWire
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two electron and three vertex placements at one resolved spectral mass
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

def prepare (S : Outer 1) : Outer 1 := {S with
  rule := tab S.rule
  start := tab S.start
  stop := tab S.stop
  electron := tab (fun i => literal (S.electron i))
  light := tab (fun i => literal (S.light i))
  feed := tab (fun i => literal (S.feed i))}

theorem certified {m : ℕ} {S U : Fin m → Outer 1} (h : ∀ i, prepare (S i) = prepare (U i)) :
    ∀ i, S i = U i := by simpa only [prepare,tab_eq,literal_eq] using h

theorem currents : ∀ i, shapes (finSumFinEquiv (m:=3) (n:=2) (.inl i)) = expand (current i) := by
  apply certified
  decide +kernel

theorem kinetics : ∀ i, shapes (finSumFinEquiv (m:=3) (n:=2) (.inr i)) = expand (kinetic i) := by
  apply certified
  decide +kernel

theorem collect (f : Outer 1 → ℂ) :
    ∑ i, f (shapes i) = (∑ i, f (expand (current i))) + ∑ i, f (expand (kinetic i)) := by
  rw [← (finSumFinEquiv (m:=3) (n:=2)).sum_comp,Fintype.sum_sum_type]
  simp only [currents,kinetics]

def site (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (S : Outer 1) (u : ℝ) :=
  zeta^S.s * ∫ x, integrand P D p' p t S x u

theorem identify (P : Params) (D : Ct) (p' p : Vec) (t : Ends)
    (C : Plate n a 0) (hu : u ∈ J) :
    site P D p' p t (expand C) u =
    (Photon.Distinct.density P u:ℂ) * C.value P D p' p t (mass u) := by
  rw [site,Plate.value,mul_left_comm,← integral_const_mul (Photon.Distinct.density P u:ℂ)]
  refine congrArg (zeta^1 * ·) (integral_congr_ae (.of_forall fun x => ?_))
  have hk : mark P (expand C).plain p' p x 0 = mainLine P 1 x C.j :=
    Photon.feed_eq (S:=expand C) (j:=C.j) P p' p x 0 rfl
  dsimp only
  erw [integrand,part_eq _ _ hu,argument,hk,compress C P D p' p t x]
  exact (mul_left_comm _ _ _).trans rfl
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
