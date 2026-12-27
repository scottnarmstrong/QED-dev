/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisFlux
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The first moment is parallel to the on-shell momentum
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

variable {A B : Vec → ℂ}

theorem Density.angular (h : Density P p f A B) (hp : Regulated P)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (h0 : p j = 0) :
    NullIntegral (fun x => cv p 0 * (shifted P x i * f x) -
      cv p i * (shifted P x 0 * f x)) := by
  have h₁ := ((h.test hp j j i).left (cv p 0)).sub ((h.test hp j j 0).left (cv p i))
  have h₂ := ((h.test hp i j j).left (cv p 0)).add ((h.test hp 0 j j).left (cv p i))
  refine (h₁.sub h₂).eq ?_
  intro x
  have hs (a : Id) (ha : a ≠ 0) : signAt a = 1 := by
    simp [signAt,Ports.eta,QED.Minkowski.metric,ha]
  have hz : signAt 0 = -1 := by simp [signAt,Ports.eta,QED.Minkowski.metric]
  have hv : cv p j = 0 := by simp [cv,h0]
  simp only [ite_true,ite_eq_right hij,ite_eq_right hj.symm,ite_eq_right hij.symm,ite_eq_right hj,
    component,cov,hs i hi,hs j hj,hz,Pi.add_apply,hv]
  ring

def Plane (p : Vec) := p 0 ≠ 0 ∧ p 2 = 0 ∧ p 3 = 0

theorem Density.moment (h : Density P p f A B) (hp : Regulated P)
    (hs : Plane p) : ∃ z : ℂ, ∀ i : Id,
      (∫ x, shifted P x i * f x) = z * cv p i := by
  have hat (i : Id) := ((coordinate hp i).mul h.size).int (by decide)
  have hz : cv p 0 ≠ 0 := ofReal_ne_zero.mpr hs.1
  refine ⟨(∫ x, shifted P x 0 * f x) / cv p 0,fun i => ?_⟩
  by_cases hi : i = 0
  · rw [hi,div_mul_cancel₀ _ hz]
  obtain ⟨j,hj,hij,h0⟩ : ∃ j : Id, j ≠ 0 ∧ i ≠ j ∧ p j = 0 := by
    by_cases h2 : i = 2
    · exact ⟨3,by decide,by rw [h2];decide,hs.2.2⟩
    exact ⟨2,by decide,h2,hs.2.1⟩
  have eqn := (h.angular hp hi hj hij h0).2
  rw [integral_sub ((hat i).const_mul _) ((hat 0).const_mul _),
    integral_const_mul,integral_const_mul,sub_eq_zero] at eqn
  rw [div_mul_eq_mul_div,eq_div_iff hz,mul_comm,eqn,mul_comm]
end
end QED.ChainPilot.Twin.Ward.Axial
end
