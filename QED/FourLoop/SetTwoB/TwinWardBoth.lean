/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardTensor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exchange the two ordered contractions and isolate the double longitudinal part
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

def coupled (m : ℝ) (p' p : Vec) (k l : CVec) (F G : Tensor) (μ : Id) :=
  ∑ q : Quad, link F G q • common m p' p k l
    (gamma q.1) (gamma q.2.1) (gamma q.2.2.1) (gamma q.2.2.2) (gamma μ)

def hop : Quad ≃ Quad where
  toFun q := (q.2.2.1,q.2.2.2,q.1,q.2.1)
  invFun q := (q.2.2.1,q.2.2.2,q.1,q.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem ordered_add (m : ℝ) (p' p : Vec) (k l : CVec) (x X y Y g : Mat) :
    common m p' p k l x X y Y g =
    ordered m p' p k l x X y Y g + ordered m p' p l k y Y x X g := by
  unfold common ordered twelve
  rw [add_right_comm (cv p) k l,add_right_comm (cv p') k l]

theorem series_pair (m : ℝ) (p' p : Vec) (k l : CVec) (F G : Tensor) (μ : Id) :
    coupled m p' p k l F G μ =
      series m p' p k l F G μ + series m p' p l k G F μ := by
  simp only [coupled,ordered_add,smul_add,Finset.sum_add_distrib,series]
  congr 1
  refine Fintype.sum_equiv hop _ _ fun q => ?_
  simp only [link,hop,Equiv.coe_fn_mk]
  rw [mul_comm]

theorem swap (m : ℝ) (p' p : Vec) (k l : CVec) (F G : Tensor) (μ : Id) :
    coupled m p' p k l F G μ = coupled m p' p l k G F μ := by
  rw [series_pair,series_pair,add_comm]

def pureK (k : CVec) : Tensor := fun a b => cov k a * cov k b
def pureG (k : CVec) : Tensor := fun a b => dotC k k * Ports.eta a b

theorem split (m : ℝ) (p' p : Vec) (k l : CVec) (μ : Id) :
    coupled m p' p k l (transverse k) (transverse l) μ =
      coupled m p' p k l (pureG k) (pureG l) μ -
        coupled m p' p k l (pureK k) (pureG l) μ -
        coupled m p' p l k (pureK l) (pureG k) μ +
        coupled m p' p k l (pureK k) (pureK l) μ := by
  rw [swap _ _ _ l k (pureK l)]
  simp only [coupled,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  simp only [link,transverse,pureK,pureG,← sub_smul,← add_smul]
  congr 1
  ring
end
end QED.ChainPilot.Twin.Ward
end
