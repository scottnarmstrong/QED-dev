/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisExternal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two external products have no Pauli projection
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

structure External (m : ℝ) (p' p : Vec) : Prop where
  mass : 0 < m
  outgoing : Plane p'
  incoming : Plane p
  left : QED.Minkowski.dot p' p' = -m^2
  right : QED.Minkowski.dot p p = -m^2
  transfer : 0 < QED.Minkowski.dot (p'-p) (p'-p)

theorem External.ends (h : External m p' p) {M N X Y : Mat}
    (hM : Shape p' M) (hN : Shape p' N) (hX : Shape p X) (hY : Shape p Y) :
    pauliNum m p' p (fun μ => M * N * gamma μ + gamma μ * X * Y) = 0 := by
  obtain ⟨a,ha,_⟩ := hM.actions h.left
  obtain ⟨b,hb,_⟩ := hN.actions h.left
  obtain ⟨c,_,hc⟩ := hX.actions h.right
  obtain ⟨d,_,hd⟩ := hY.actions h.right
  have h₁ (μ : Id) : electronNumerator m p' * (M * N * gamma μ) =
      (a*b) • (electronNumerator m p' * gamma μ) := by
    rw [← mul_assoc,← mul_assoc,ha,Matrix.smul_mul,hb,smul_smul,Matrix.smul_mul]
  have h₂ (μ : Id) : (gamma μ * X * Y) * electronNumerator m p =
      (d*c) • (gamma μ * electronNumerator m p) := by
    rw [mul_assoc,hd,Matrix.mul_smul,mul_assoc,hc,Matrix.mul_smul,smul_smul]
  have he : pauliNum m p' p (fun μ => M*N*gamma μ + gamma μ*X*Y) =
      pauliNum m p' p (fun μ => (a*b + d*c) • gamma μ) := by
    apply pauliNum_congr_sandwich
    intro μ
    rw [Matrix.mul_add,Matrix.add_mul,h₁,mul_assoc (electronNumerator m p') (_ * _ * _),
      h₂,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,add_smul,mul_assoc]
  rw [he,pauliNum_smul,pauliNum_gamma h.mass.ne' h.left h.right h.transfer,mul_zero]

theorem wrap_scale (c : ℂ) (M : Mat) : wrap (c • M) = c • wrap M := by
  simp only [wrap,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,smul_comm c]

def tip (m : ℝ) (p' p : Vec) (k l : CVec) (μ : Id) :=
  wrap (S m (cv p'+l)) * S m (cv p'+k) * gamma μ +
    gamma μ * S m (cv p+k) * wrap (S m (cv p+l))

def scaled (P : Params) (T U : ℝ) (V : CVec → CVec → Id → Mat) (x : E 2) (μ : Id) :=
  let k := mainLine P 2 x 0
  let l := mainLine P 2 x 1
  (radial P T k * metric P U l) • V k l μ
end
end QED.ChainPilot.Twin.Ward.Axial
end
