/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardBoth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Contracting the individual endpoints in a twelve-term matrix sum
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

theorem slash_form (v : CVec) : slashC v = ∑ a, cov v a • gamma a := by
  simp only [slashC,as_eta,Ports.diagonal,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,cov]

theorem contract_one (m : ℝ) (p' p : Vec) (k l v : CVec) (X y Y g : Mat) :
    (∑ a : Id, cov v a • common m p' p k l (gamma a) X y Y g) =
      common m p' p k l (slashC v) X y Y g := by
  simp only [slash_form,common,twelve,six,three,Finset.mul_sum,Finset.sum_mul,
    smul_add,Finset.sum_add_distrib,Matrix.mul_smul,Matrix.smul_mul]

theorem contract_two (m : ℝ) (p' p : Vec) (k l v : CVec) (x y Y g : Mat) :
    (∑ a : Id, cov v a • common m p' p k l x (gamma a) y Y g) =
      common m p' p k l x (slashC v) y Y g := by
  simp only [slash_form,common,twelve,six,three,Finset.mul_sum,Finset.sum_mul,
    smul_add,Finset.sum_add_distrib,Matrix.mul_smul,Matrix.smul_mul]

theorem contract_three (m : ℝ) (p' p : Vec) (k l v : CVec) (x X Y g : Mat) :
    (∑ a : Id, cov v a • common m p' p k l x X (gamma a) Y g) =
      common m p' p k l x X (slashC v) Y g := by
  simp only [slash_form,common,twelve,six,three,Finset.mul_sum,Finset.sum_mul,
    smul_add,Finset.sum_add_distrib,Matrix.mul_smul,Matrix.smul_mul]

theorem contract_four (m : ℝ) (p' p : Vec) (k l v : CVec) (x X y g : Mat) :
    (∑ a : Id, cov v a • common m p' p k l x X y (gamma a) g) =
      common m p' p k l x X y (slashC v) g := by
  simp only [slash_form,common,twelve,six,three,Finset.mul_sum,Finset.sum_mul,
    smul_add,Finset.sum_add_distrib,Matrix.mul_smul,Matrix.smul_mul]
end
end QED.ChainPilot.Twin.Ward
end
