/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Coordinate derivatives in the Wick-rotated variables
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

def speed (i : Id) : ℂ := if i = 0 then zeta else 1
def step (i : Id) : Vec := Pi.single i 1

theorem speed_ne (i : Id) : speed i ≠ 0 := by
  have h : zeta ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    norm_num [zeta] at hh
  unfold speed
  split <;> simp_all

def Tracks (i : Id) (f g : Vec → ℂ) : Prop :=
  ∀ (x : Vec) (t : ℝ),
    HasDerivAt (fun u : ℝ => f (x + u • step i)) (speed i * g (x + t • step i)) t

variable {f' g' : Vec → ℂ}

theorem Tracks.add (hf : Tracks i f f') (hg : Tracks i g g') :
    Tracks i (fun x => f x + g x) (fun x => f' x + g' x) := by
  intro x t
  rw [mul_add]
  exact (hf x t).add (hg x t)

theorem Tracks.const (i : Id) (c : ℂ) : Tracks i (fun _ => c) (fun _ => 0) := by
  intro x t
  rw [mul_zero]
  exact hasDerivAt_const _ _

theorem Tracks.mul (hf : Tracks i f f') (hg : Tracks i g g') :
    Tracks i (fun x => f x * g x) (fun x => f' x * g x + f x * g' x) := by
  intro x t
  convert (hf x t).mul (hg x t) using 1
  ring

theorem Tracks.inv (hf : Tracks i f f') (h : ∀ x, f x ≠ 0) :
    Tracks i (fun x => (f x)⁻¹) (fun x => -((f x)⁻¹*(f x)⁻¹) * f' x) := by
  intro x t
  convert (hf x t).inv (h _) using 1
  ring

theorem Tracks.left (hf : Tracks i f f') (c : ℂ) :
    Tracks i (fun x => c*f x) (fun x => c*f' x) := by
  simpa only [zero_mul,zero_add] using (Tracks.const _ c).mul hf

theorem Tracks.eq (hf : Tracks i f f') (h : ∀ x, g' x = f' x) :
    Tracks i f g' := (funext h).symm ▸ hf

theorem entry (P : Params) (i j : Id) :
    Tracks i (fun x => shifted P x j) (fun _ => if j = i then 1 else 0) := by
  have he (x : Vec) (u : ℝ) : shifted P (x + u • step i) j =
      shifted P x j + u * (speed i * if j = i then 1 else 0) := by
    fin_cases i <;> fin_cases j <;>
      norm_num [shifted,turn,Fin.tail,step,speed,Pi.single_apply]
    ring
  intro x t
  simp_rw [he]
  have h : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x:=t))
  simpa only [one_mul] using
    (h.mul_const
      (speed i * if j = i then 1 else 0)).const_add (shifted P x j)
end
end QED.ChainPilot.Twin.Ward.Axial
end
