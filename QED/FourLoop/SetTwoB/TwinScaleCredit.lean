/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinScaleFactor
public import QED.FourLoop.SetTwoB.TwinScaleVertex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Explicit charge credit for each of the two mixed terms
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Link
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

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open QED.OrderNine.Campaign

def credit (P : Params) (T U : ℝ) := factor P T * (Unity.divisor P * Local.cg P U)

def negative (P : Params) (T U u : ℝ) :=
  (constant P) * (Axial.tail P T * simple P U u)

theorem credit_limit (hp : Regulated P) (hlt : P.mγ < P.Λ) (ht : 4 ≤ T) (hu : 4 ≤ U) :
    Tendsto (evenQuot (negative P T U)) (𝓝[≠] 0) (𝓝 (credit P T U)) := by
  refine ((vertex_limit hp hu).const_mul (factor P T)).congr ?_
  intro u
  simp only [negative,evenQuot,← mul_assoc,overall hp hlt ht]
  ring

def core (P : Params) (T U : ℝ) :=
  (1/2 : ℝ) * (Solitary.chargeKernel P T * seShellSlope (Balance.single P U) P.m -
    2*(Solitary.massKernel P T * Solitary.valueShift P U))

theorem local_eq (hp : Regulated P) (T U : ℝ) :
    Solitary.localPart P T U = core P T U + Soft.reading P (credit P U T) := by
  rw [credit,reading hp,Solitary.localPart,core,Solitary.slope,Balance.derivative,tailValue]
  ring

theorem read_add (P : Params) (z w : ℂ) :
    Soft.reading P (z+w) = Soft.reading P z + Soft.reading P w := by
  rw [Soft.reading,Soft.reading,Soft.reading,add_div,add_re,mul_add]

def mean (P : Params) (T U : ℝ) :=
  Photon.Distinct.image P Source.Reduction.off (T,U) +
  Photon.Distinct.image P Source.Reduction.off (U,T)

def normalized (P : Params) (T U : ℝ) :=
  mean P T U + credit P T U + credit P U T

theorem symmetric (hp : Regulated P) (T U : ℝ) :
    Solitary.symmetric P T U =
      (Soft.reading P (normalized P T U) + core P T U + core P U T) / 2 := by
  simp only [Solitary.symmetric,local_eq hp,normalized,mean,read_add,Solitary.pairValue]
  ring
end
end QED.ChainPilot.Twin.Ward.Link
end
