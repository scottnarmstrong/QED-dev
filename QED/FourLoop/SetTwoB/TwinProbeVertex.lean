/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeWindow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Pauli numerator has a uniform complex disk for every bounded spectator
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host.Probe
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

variable {n r s L : ℕ} {C : Plate n r s}
variable {f g : ℂ → ℂ}

open QED.ChainPilot.KS (Physical)
open Photon.Distinct (id₀ id₁)
variable {b : ℝ}

open QED.OrderNine.Campaign
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open Single.Resolvent (floorMass)
variable {d : ℝ}

open Ports.Uniform (Cover)
variable {G H : CVec → ℂ} {c : ℝ}

def integrand (P : Params) (T u : ℝ) :=
  density P T (diff P 0) (curveMomentum P.m u) (restMomentum P.m)

def form (P : Params) (T u : ℝ) (F : CVec → ℂ) :=
  ∫ x, integrand P T u x * F (mainLine P 2 x 1)

def kernel (P : Params) (T u : ℝ) (F : CVec → ℂ) (μ : Id) := Matrix.of fun i j =>
  (1/I)*(zeta^2 * (window P T (i,j,μ) true u F + window P T (i,j,μ) false u F))

theorem identity (hp : Physical P) (hb : 2*P.m ≤ P.Λ) (ht : 4 ≤ T)
    (hu : band P (curveMomentum P.m u) (restMomentum P.m))
    (hF : Bounded P B F) :
    form P T u F = pauliNum P.m (curveMomentum P.m u) (restMomentum P.m) (kernel P T u F) := by
  have h := Gives.project (M:=kernel P T u F)
    (F:=changed P T F (curveMomentum P.m u) (restMomentum P.m))
    (average hp hb ht hu hF) P.m (curveMomentum P.m u) (restMomentum P.m)
  apply Eq.trans _ h.2
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  unfold changed joint
  simp only [integrand,density,scalar,idx,Bool.not_true,pauliNum_smul]
  have he : high P P.Λ = P := rfl
  rw [he]
  ring

theorem cover (hp : Physical P) (hb : 2*P.m ≤ P.Λ) (ht : 4 ≤ T) (B : ℝ) :
    Cover (Bounded P B) (form P T) := by
  have hf := (adjusted hp (eligible_cut hp.toRegulated hb)
    (eligible_mass hp.toRegulated ht) Source.Reduction.off).1.1
  have h (j : Idx) : Cover (Bounded P B)
      (fun u F => kernel P T u F j.1 j.2.1 j.2.2) := by
    let t : Ends := (j.2.1,j.2.2,j.1)
    exact (((window_cover hp.toRegulated hf t true B).add
      (window_cover hp.toRegulated hf t false B)).scalar (zeta^2)).scalar (1/I)
  refine extend (Cover.sum fun j => (Ports.Uniform.weight P.m j).mul (h j)) ?_
  filter_upwards [Unity.nearby hp.toRegulated] with u hu
  intro F hF
  rw [identity hp hb ht hu.1 hF,pauliNum_eq_sum_idx]
  rfl

theorem rest (P : Params) (T : ℝ) (F : CVec → ℂ) : form P T 0 F = 0 := by
  simp only [form,integrand,density,curveMomentum_zero,pauliNum_self _ _ dot_restMomentum,
    mul_zero,zero_mul,integral_zero]
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
