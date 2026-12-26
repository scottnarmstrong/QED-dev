/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarWords
public import QED.FourLoop.Roster.SourceSheet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite evidence tying a cyclic list to a Wick contraction
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}

open QED.OrderNine.Campaign.Source
open scoped QED.TwoLoop.Enumeration

def Match (v : FermionVertex κ) (a : Port G → PhotonSlot κ) :
    Option (Port G) → Prop
  | some p => κ v.1 = .gauge ∧ (a p).1 = v.1
  | none => κ v.1 = .fermionCt

instance (v : FermionVertex κ) (a : Port G → PhotonSlot κ) (p : Option (Port G)) :
    Decidable (Match v a p) := by cases p <;> unfold Match <;> infer_instance

structure Layout (C : Contraction 0 2 κ) (G d s l : ℕ) where
  v : Slot l s → FermionVertex κ
  z : Fin d → Fin N
  a : Port G → PhotonSlot κ
  e : Slot l s → FermionLine C
  p : Fin G → PhotonLine C
  rev : Fin G → Bool

def Layout.lines (X : Layout C G d s l) : Arc l G s → Line C := Sum.map X.e X.p
def Layout.ends (X : Layout C G d s l) (i : Arc l G s) := (X.lines i).ends

structure Valid (B : Env t G d s) (w : Word t G) (X : Layout C G d s w.length)
    (g : Grading κ) : Prop where
  vertices : Function.Bijective (Sum.elim (fun i => (X.v i).1) X.z)
  fermions : Function.Bijective X.v
  slots : Function.Bijective X.a
  electrons : Function.Bijective X.e
  photons : Function.Bijective X.p
  on_loop : ∀ i, Match (X.v i) X.a (rule B w i)
  grade : ∀ i, g i = 0
  kind : ∀ i, κ (X.z i) = .photonCt
  ct : ∀ i j, (X.a (B.tree i j)).1 = X.z i ∧ (X.a (B.tree i j)).2.val = j.val
  input : ∀ i, ∃ j, ((X.p j).head = X.a (B.tree i 0) ∧
      ∀ k, sense (X.rev j) (B.wire j k) = B.transfer i k) ∨
    ((X.p j).1 = X.a (B.tree i 0) ∧ ∀ k, -sense (X.rev j) (B.wire j k) = B.transfer i k)
  src : ∀ j, (X.p j).1 = X.a (if X.rev j then take j else send j)
  dst : ∀ j, (X.p j).head = X.a (if X.rev j then send j else take j)
  heads : ∀ j, (X.e j).1 = X.v j
  tails : ∀ j, (X.e j).tail = X.v (nextSlot j)
  probe : ∀ i, C.1.2 (.inl i) = .inr (X.a (.inl i))
  pivots : Pivots (flow B w X.rev)
  balanced : Conserved X.ends (flow B w X.rev)

def Represents (R : Entry 0 2 6 N) (B : Env t G d s) (w : Word t G) :=
  R.loops = t+1 ∧ R.sign = (-1:ℤ)^(s+1) ∧
    ∃ X : Layout R.rep G d s w.length, Valid B w X R.grad

end
end QED.PowerCounting.Polarization
end
