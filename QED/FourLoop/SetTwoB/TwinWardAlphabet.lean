/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardCurve
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Tracking the two photon ends through the six distinct placements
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

abbrev Quad := Id × Id × Id × Id

/-- Coordinates ordered by photon, with the incoming vertex of each pair first. -/
def order (i : Fin 6) (q : Quad) : Fin 4 → Id :=
  if stopK (id₀ i) 0 = 2 then ![q.1,q.2.2.1,q.2.1,q.2.2.2]
  else ![q.1,q.2.2.1,q.2.2.2,q.2.1]

theorem diagram_data : ∀ i : Fin 6,
    (bare (id₀ i)).j = 0 ∧ ((bare (id₀ i)).other 0).1 = 1 ∧
    (bare (id₀ i)).a = 0 ∧ (bare (id₀ i)).b = stopK (id₀ i) 0 ∧
    ((bare (id₀ i)).other 0).2.1 = 1 ∧
    ((bare (id₀ i)).other 0).2.2 = stopK (id₀ i) 1 := by decide +kernel

def arrange (i : Fin 6) : Quad ≃ (Fin 4 → Id) where
  toFun := order i
  invFun l := (l 0,l (stopK (id₀ i) 0),l 1,l (stopK (id₀ i) 1))
  left_inv q := by fin_cases i <;> rfl
  right_inv l := by fin_cases i <;> funext j <;> fin_cases j <;> rfl

theorem pair_at (i : Fin 6) (q : Quad) :
    let l := arrange i q
    let C := bare (id₀ i)
    l C.a = q.1 ∧ l C.b = q.2.1 ∧
      l (C.other 0).2.1 = q.2.2.1 ∧ l (C.other 0).2.2 = q.2.2.2 := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩

def colors {M : Type*} (x X y Y g : M) : Fin 6 → Fin 5 → M :=
  ![![x,g,y,X,Y], ![x,g,y,Y,X], ![x,y,g,X,Y], ![x,y,g,Y,X],
    ![x,y,X,g,Y], ![x,y,Y,g,X]]

theorem colors_eq (i : Fin 6) (q : Quad) (μ : Id) :
    (fun j => gamma (Unity.paint (id₀ i) μ (arrange i q) j)) =
    colors (gamma q.1) (gamma q.2.1) (gamma q.2.2.1) (gamma q.2.2.2) (gamma μ) i := by
  fin_cases i <;> funext j <;> fin_cases j <;> rfl
end
end QED.ChainPilot.Twin.Ward
end
