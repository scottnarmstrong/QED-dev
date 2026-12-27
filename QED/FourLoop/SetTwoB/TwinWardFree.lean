/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardProduct
public import QED.FourLoop.SetTwoB.TwinWardOccupied
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two weighted open terms vanish after Pauli projection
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

open Tube (turn strip)
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

def weighted (P : Params) (T U : ℝ) (f : CVec → CVec → ℂ) (x : Vec × Vec) :=
  radial P T (shifted P x.1) * radial P U (shifted P x.2) *
    f (shifted P x.1) (shifted P x.2)

theorem free_zero (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U)
    (hb : band P p' p) (μ i j : Id) :
    Vanishes (weighted P T U (fun k l => free P.m p' p k l μ i j)) := by
  unfold weighted
  simp only [free,Matrix.add_apply,Matrix.mul_apply,mul_add,Finset.sum_mul,Finset.mul_sum]
  apply Vanishes.add
  · apply Vanishes.sum
    intro a
    apply Vanishes.sum
    intro b
    convert (separable (first_zero hp ht i b) (occupied_int hp hu hb.2 b a)).smul
      (gamma μ a j) using 1
    funext x
    dsimp [first,occupied]
    ring
  · apply Vanishes.sum
    intro a
    apply Vanishes.sum
    intro b
    convert (separable (first_zero hp ht b j) (occupied_int hp hu hb.1 a b)).smul
      (gamma μ i a) using 1
    funext x
    dsimp [first,occupied]
    ring

theorem pauli_zero (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U)
    (hb : band P p' p) :
    Vanishes (weighted P T U (fun k l => pauliNum P.m p' p (free P.m p' p k l))) := by
  unfold weighted
  simp only [pauliNum_eq_sum_idx,Finset.mul_sum]
  apply Vanishes.sum
  intro j
  convert (free_zero hp ht hu hb j.1 j.2.1 j.2.2).smul
    (pauliWt P.m p' p j.1 j.2.1 j.2.2) using 1
  funext x
  dsimp [weighted]
  ring
end
end QED.ChainPilot.Twin.Ward
end
