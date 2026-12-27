/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardAlphabet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Electron routings for the six distinct placements
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Photon.Distinct
open QED.ChainProof.SetECtLine (lineProd)
variable {u : ℝ}

def route {M : Type*} (a A b B c C : M) : Fin 6 → Fin 4 → M :=
  ![![a,A,C,B], ![a,A,C,A], ![a,c,C,B], ![a,c,C,A], ![a,c,b,B], ![a,c,a,A]]

def start (z : Bool) : Linear 2 := basis (.inr z) + basis (.inl 0)
def finish (z : Bool) : Linear 2 := basis (.inr z) + basis (.inl 1)
def overlap (z : Bool) : Linear 2 := start z + basis (.inl 1)

theorem table : ∀ i : Fin 6, ∀ j : Fin 4, ∀ s,
    (bare (id₀ i)).row j s = route (start false) (start true) (finish false)
      (finish true) (overlap false) (overlap true) i j s := by decide +kernel

theorem travels (m : ℝ) (p' p : Vec) (w : CLoops 2) (i : Fin 6) :
    (fun j => S m (applyRow p' p w ((bare (id₀ i)).row j))) =
    route (S m (cv p + w 0)) (S m (cv p' + w 0))
      (S m (cv p + w 1)) (S m (cv p' + w 1))
      (S m (cv p + w 1 + w 0)) (S m (cv p' + w 1 + w 0)) i := by
  have f : applyRow p' p w (basis (.inr false)) = cv p := by simp [applyRow,basis]
  have g : applyRow p' p w (basis (.inr true)) = cv p' := by simp [applyRow,basis]
  have swap (v : CVec) : v + w 0 + w 1 = v + w 1 + w 0 := add_right_comm ..
  funext j
  rw [show (bare (id₀ i)).row j = _ from funext (table i j)]
  fin_cases i <;> fin_cases j <;>
    simp [route,overlap,start,finish,map_add,f,g,Drive.apply_basis,swap]
end
end QED.ChainPilot.Twin.Ward
end
