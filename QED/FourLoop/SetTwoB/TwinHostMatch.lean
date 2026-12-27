/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Matching the metric numerator at a real prescription
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host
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
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical
open Drive
variable {n r s L : ℕ} {C : Plate n r s} {A : Factor (s+1)}
variable {f g : ℂ → ℂ}

open QED.ChainProof.SetCLink QED.ChainProof.SetCUnitM QED.ChainProof.SetCMain
open QED.ChainProof.SetCUnit
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open Unity (twin baseG baseG_eq move numG pairG pairS sq denVal radial_eq cG)
variable {v : CVec}

theorem pure_as (P : Params) (ε : ℝ) (a b : Id)
    (h : diff P ε v = Drive.jump P * twin P ε v) :
    pure P ε v a b =
      -2 * Photon.alpha P * (wD P 1 * pvEta P a b * dotC v v) * twin P ε v ^ 2 := by
  rw [pure,h,wD,pvEta,Ports.eta,Drive.jump]
  push_cast
  field_simp

variable (i : Fin 12) (P : Params) (p p' : Vec) (x : E 2) (t : Ends) (ε : ℝ)

theorem first_eq (D : Ct) (he : 0 < ε) :
    first (bare i) P D p' p t ε (cv ∘ x) =
      -2 * Photon.alpha P * (wD P 1 * baseG i P p p' t ε (move i x)) := by
  have hm (j : Fin 2) : diff P ε (cv (x j)) = Drive.jump P * twin P ε (cv (x j)) :=
    by simpa only [twin] using Drive.resolvent (L:=2) j (Drive.safe_real P he x)
  rw [first,baseG_eq]
  simp only [Unity.spin,Plate.spectators,Function.comp_apply,Fintype.prod_unique,
    show (default : Fin 1) = 0 from rfl,
    Unity.light_as P ε _ _ (hm _),pure_as P ε _ _ (hm _),
    numG,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change ClassLimit.twoLoopNorm * _ = _
  unfold pairG pairS Unity.sq Unity.cost denVal
  ring

theorem dressed_eq (D : Ct) (T : ℝ) (he : 0 < ε) :
    first (bare i) P D p' p t ε (cv ∘ x) * spectral P T 4 ε (cv (x (bare i).j)) =
      cG P * Unity.g i P p p' t T ε (move i x) := by
  rw [first_eq _ _ _ _ _ _ _ _ he,Unity.g_def,radial_eq,cG,Unity.cst]
  ring
end
end QED.ChainPilot.Twin.Ward.Host
end
