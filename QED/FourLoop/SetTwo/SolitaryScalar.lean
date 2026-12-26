/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryCombined
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two scalar functions measuring the fifteen-term counterterm share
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

def chargeKernel (P : Params) (T : ℝ) := charge (P.mγ/P.m) (P.Λ/P.m) T
def massKernel (P : Params) (T : ℝ) := vpInsertW T (Photon.small P) (Photon.large P)

def size (P : Params) (D : Ct) (T : ℝ) :=
  (P.e^2/(4*π^2))^2 * ((3*Local.d₁ P D - 2*Local.d₂ P D) * chargeKernel P T +
    2*(Local.dm P D - Local.d₂ P D) * massKernel P T)

def cg (P : Params) (D : Ct) (T : ℝ) := (Local.d₁ P D:ℂ) * Local.cg P T
def ck (P : Params) (D : Ct) (T : ℝ) := -(Local.d₂ P D:ℂ) * Local.cg P T +
  ((Local.dm P D - Local.d₂ P D : ℝ):ℂ) * Local.cm P T

theorem gauge (hp : Regulated P) (ht : Photon.admits P T) (D : Ct) (i : Fin 3) :
    PiecePauli P.m (Unity.read (current i) P D T) (Unity.divisor P * cg P D T) := by
  have h := Local.current_limit hp ht D i
  rw [mul_right_comm,Local.unit_g hp ht] at h
  convert h using 1
  rw [cg]
  ring

theorem line (hp : Regulated P) (ht : Photon.admits P T) (D : Ct) (i : Fin 2) :
    PiecePauli P.m (Unity.read (kinetic i) P D T) (Unity.divisor P * ck P D T) := by
  have h := Local.kinetic_limit hp ht D i
  rw [mul_add,mul_left_comm _ (Local.w P D),mul_left_comm (Local.base P) (Local.b P D),
    Local.unit_g hp ht,Local.unit_m hp ht] at h
  convert h using 1
  unfold ck Local.w Local.b
  push_cast
  have hm := ofReal_ne_zero.mpr hp.hm.ne'
  field_simp

theorem evaluate (hp : Regulated P) (ht : Photon.admits P T) (D : Ct) :
    PiecePauli P.m (fun p' p => sample P D p' p T) (Unity.divisor P * size P D T) := by
  have hc := PiecePauli.sum (gauge hp ht D)
  have hk := PiecePauli.sum (line hp ht D)
  have he := (hc.add hk).smul (1/I)
  convert he using 1
  · funext p' p m
    simp only [sample,Pi.smul_apply,Pi.add_apply,Finset.sum_apply]
  simp only [Fin.sum_univ_three,Fin.sum_univ_two,cg,ck,Local.cg,Local.cm,Photon.alpha,size,
    chargeKernel,massKernel]
  push_cast
  field_simp
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
