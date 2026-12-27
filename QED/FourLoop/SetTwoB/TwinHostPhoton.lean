/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The compensation ratio acts on the marked slot alone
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

open QED.ChainPilot.KS (Physical)
open Photon.Distinct (id₀ id₁)
variable {b : ℝ}

theorem weighted_pure (hp : Physical P) (hb : Single.Resolvent.floorMass P ≤ b^2)
    (T : ℝ) (x : E L) (j : Fin L) (a c : Id) :
    let k := mainLine P L x j
    pure P 0 k a c * Single.weight P (adjust P b T) k =
      1/I * Photon.alpha P ^ 2 * metric (high P b) T k * Ports.eta a c := by
  intro k
  have ha : Single.weight P (adjust P b T) k =
      ratio P b (Single.sampled P j x)^2 * Single.weight P (Single.signal P T) k := by
    rw [Single.weight,Single.weight,adjust,mul_div_assoc]
    rfl
  rw [ha,Single.weight_signal hp.toRegulated,pure,metric,Ward.radial,← ratio_diff hp hb x j]
  have hs : Photon.scale (high P b) k = Photon.scale P k := rfl
  rw [hs]
  unfold k
  ring
end
end QED.ChainPilot.Twin.Ward.Host
end
