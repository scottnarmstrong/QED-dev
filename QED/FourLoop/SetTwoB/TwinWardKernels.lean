/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardVertices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact polarized tensors for the two longitudinal contributions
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

def halfK (m : ℝ) (p' p : Vec) (k l : CVec) (μ : Id) :=
  dotC l l • ∑ a : Id, signAt a •
    common m p' p k l (slashC k) (slashC k) (gamma a) (gamma a) (gamma μ)

theorem double_eq (m : ℝ) (p' p : Vec) (k l : CVec) (μ : Id) :
    coupled m p' p k l (pureK k) (pureK l) μ = long m p' p k l μ := by
  simp only [coupled,Fintype.sum_prod_type,link,pureK,mul_smul,← Finset.smul_sum,
    contract_four,contract_three,contract_two,contract_one,long]

theorem mixed_eq (m : ℝ) (p' p : Vec) (k l : CVec) (μ : Id) :
    coupled m p' p k l (pureK k) (pureG l) μ = halfK m p' p k l μ := by
  simp only [coupled,Fintype.sum_prod_type,link,pureK,pureG,Ports.diagonal,
    mul_ite,mul_zero,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  conv_lhs => enter [2,a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [halfK,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_comm (_ * _) (dotC l l * _),mul_smul,← Finset.smul_sum,
    contract_two,contract_one]
end
end QED.ChainPilot.Twin.Ward
end
