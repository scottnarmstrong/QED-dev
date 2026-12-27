/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostCommon
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Real metric formula at an independent spectator cutoff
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

open QED.OrderNine.Campaign
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open Single.Resolvent (floorMass)
variable {d : ℝ}

def sampleCurve (P : Params) (T : ℝ) (F : CVec → ℂ) (u : ℝ) :=
  ∫ x, density P T F (curveMomentum P.m u) (restMomentum P.m) x

def observe (P : Params) (T : ℝ) (F : CVec → ℂ) (u : ℝ) :=
  Soft.reading P (evenQuot (sampleCurve P T F) u)

def bareValue (a b : ℝ) (Q : ℝ → ℝ) :=
  Frame.openTerms a b Q + 2 * ∫ y, cross a b Q y ∂Frame.Δ 4

def line (P : Params) (T : ℝ) := Single.radial P (Single.signal P T)

def reference (P : Params) (T d : ℝ) :=
  bareValue (lo P) (d/P.m) (Frame.normalize P (line P T))

theorem common (hp : Physical P) (hd : P.mγ < d) (hb : 2*P.m ≤ P.Λ) (ht : 4 ≤ T) :
    Tendsto (observe P T (diff (high P d) 0)) (𝓝[≠] 0) (𝓝 (reference P T d)) := by
  let D := Source.Reduction.off
  let Q := high P d
  let f := compensate P d T
  have h := valid_high hp hd
  have hb' := eligible_cut h.toRegulated (b:=P.Λ) hb
  have ht' := eligible_mass h.toRegulated ht
  have he : reading Q D f = reference P T d := by
    dsimp only [Q,f,compensate]
    rw [equality h hb' ht' D,real_line h,real_eq h hb']
    rfl
  have hj : Tendsto (evenQuot (fun u => numerator Q D u f))
      (𝓝[≠] 0) (𝓝 (response Q D f)) :=
    limit h.toRegulated D (adjusted h hb' ht' D).1.1
  have hc : Continuous (Soft.reading P) := by unfold Soft.reading; fun_prop
  have hu : ∀ᶠ u in 𝓝[≠] (0:ℝ),
      sampleCurve P T (diff (high P d) 0) u = numerator Q D u f := by
    filter_upwards [nhdsWithin_le_nhds (Unity.nearby hp.toRegulated)] with u hx
    exact (applies hp hd hb ht D hx.1).2
  rw [← he]
  refine (hc.continuousAt.tendsto.comp hj).congr' ?_
  filter_upwards [hu,Axial.reverse.eventually hu] with u ha hk
  simp only [Function.comp_apply,observe,evenQuot,ha,hk]
end
end QED.ChainPilot.Twin.Ward.Host
end
