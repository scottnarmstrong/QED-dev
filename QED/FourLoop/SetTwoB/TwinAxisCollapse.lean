/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisBracket
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One longitudinal photon leaves a vertex, two ends and two odd contributions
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

def joined (m : ℝ) (p' p : Vec) (k l : CVec) (μ : Id) :=
  ∑ a : Id, signAt a •
    common m p' p k l (slashC k) (slashC k) (gamma a) (gamma a) (gamma μ)

def remaining (m : ℝ) (p' p : Vec) (l : CVec) (μ : Id) :=
  wrap (S m (cv p'+l) * gamma μ * S m (cv p+l))

theorem pointwise (h : External m p' p) (ha : Clear m p k l) (hb : Clear m p' k l) :
    pauliNum m p' p (joined m p' p k l) =
      pauliNum m p' p (remaining m p' p l) + pauliNum m p' p (tip m p' p k l) +
      pauliNum m p' p (skew m p' p k l) := by
  rw [← PauliZeroLimit.pauliNum_add,← PauliZeroLimit.pauliNum_add]
  apply pauliNum_congr_sandwich
  intro μ
  have g := gap hb.second hb.both
  have g' := gap ha.second ha.both
  simp only [joined,common,remaining,tip,skew,wrap,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_add]
  rw [collapse _ _ _ (external h.left hb.first).1 (external h.right ha.first).2
    g.1 g.2 g'.1 g'.2]
  simp only [mul_assoc,add_assoc]

def mixed (P : Params) (T U : ℝ) (p' p : Vec) (x : E 2) :=
  let k := mainLine P 2 x 0
  let l := mainLine P 2 x 1
  radial P T k * radial P U l * pauliNum P.m p' p (halfK P.m p' p k l)

theorem projected (P : Params) (T U : ℝ) (V : CVec → CVec → Id → Mat) (x : E 2) :
    pauliNum P.m p' p (scaled P T U V x) =
    (radial P T (mainLine P 2 x 0) * metric P U (mainLine P 2 x 1)) *
      pauliNum P.m p' p (V (mainLine P 2 x 0) (mainLine P 2 x 1)) :=
  pauliNum_smul ..
end
end QED.ChainPilot.Twin.Ward.Axial
end
