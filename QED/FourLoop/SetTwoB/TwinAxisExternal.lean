/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisShape
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Scalar action of the two possible integrated electron ends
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

variable {M : Mat}

def wrap (M : Mat) := ∑ a : Id, signAt a • (gamma a * M * gamma a)

theorem lowered (a : Id) : gammaLower a = signAt a • gamma a := by
  simp [gammaLower,as_eta,Ports.diagonal]

theorem wrapped (M : Mat) : wrap M = ∑ a, gamma a * M * gammaLower a := by
  simp only [wrap,lowered,Matrix.mul_smul]

theorem Shape.wrap (h : Shape p M) : Shape p (Axial.wrap M) := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨a*(-4),b*2,?_⟩
  rw [wrapped]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Finset.sum_add_distrib,← Finset.smul_sum,QED.Dirac.contract_one,QED.Dirac.contract_slash,
    smul_smul]

theorem Gives.wrap {α : Type*} [MeasureSpace α] {F : α → Mat} (h : Gives F M) :
    Gives (fun x => Axial.wrap (F x)) (Axial.wrap M) := by
  unfold Axial.wrap
  refine Gives.sum (F:=fun a x => signAt a • (gamma a * F x * gamma a)) ?_
  intro a
  exact ((h.left _).right _).smul _

theorem Shape.actions (h : Shape p M) (hs : QED.Minkowski.dot p p = -m^2) :
    ∃ z : ℂ, electronNumerator m p * M = z • electronNumerator m p ∧
      M * electronNumerator m p = z • electronNumerator m p := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨a+b*(-m:ℂ),?_⟩
  have hh : slash p * ((m:ℂ) • (1:Mat) - slash p) =
      (-(m:ℂ)) • ((m:ℂ) • (1:Mat) - slash p) := by
    rw [← mass_sub_slash_mul_slash m p hs,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul]
  simp only [electronNumerator,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,mass_sub_slash_mul_slash m p hs,hh,
    smul_smul,add_smul,true_and]
end
end QED.ChainPilot.Twin.Ward.Axial
end
