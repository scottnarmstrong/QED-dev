/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisLine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Gradient of the Minkowski square along a translated contour
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Axial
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

variable {f g : Vec → ℂ} {n a : ℤ} {i j : Id}

theorem Tracks.sum {ι : Type*} [Fintype ι] {F G : ι → Vec → ℂ}
    (h : ∀ j, Tracks i (F j) (G j)) :
    Tracks i (fun x => ∑ j, F j x) (fun x => ∑ j, G j x) := by
  classical
  have H (s : Finset ι) : Tracks i (fun x => ∑ j ∈ s, F j x) (fun x => ∑ j ∈ s, G j x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Tracks.const _ _
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (h j).add ih
  exact H _

def Q (P : Params) (q : CVec) (x : Vec) :=
  dotC (q + shifted P x) (q + shifted P x)

theorem grad (P : Params) (q : CVec) (i : Id) :
    Tracks i (Q P q) (fun x => 2 * cov (q + shifted P x) i) := by
  have h (j : Id) : Tracks i (fun x => (q + shifted P x) j)
      (fun _ => if j = i then 1 else 0) := by
    simpa only [zero_add,Pi.add_apply] using (Tracks.const i (q j)).add (entry P i j)
  unfold Q
  simp only [Ports.dot_sum,cov]
  refine (Tracks.sum (F:=fun j x => signAt j * (q+shifted P x) j * (q+shifted P x) j)
    (fun j => ((h j).left (signAt j)).mul (h j))).eq ?_
  intro x
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    ring
  · intro j _ hn
    simp [hn]
  simp
end
end QED.ChainPilot.Twin.Ward.Axial
end
