/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform analytic bound when the spectator varies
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

theorem through (hp : Regulated P) (hc : Drive.Sound C) (D : Ct) (t : Ends)
    (hf : Single.Test P b f) (j : Fin (s+1)) (B : ℝ) :
    Cover (Bounded P B) (fun u F => ∫ x, Host.test C P D (curveMomentum P.m u)
      (restMomentum P.m) t f x * F (mainLine P (s+1) x j)) := by
  have h := (bigger D t hc hp).vary (Unity.at_curve P.m) (Unity.at_rest P.m)
    (by rw [curveMomentum_zero]; exact Unity.rest_band hp)
  let w (F : CVec → ℂ) (x : E (s+1)) := Single.probe P C.j f x * F (mainLine P (s+1) x j)
  have ha (F) (hF : Bounded P B F) : Continuous (w F) ∧
      ∀ x, ‖w F x‖ ≤ Single.cost P b * B := by
    obtain ⟨hm,hn⟩ := hf.probe_ok hp C.j
    obtain ⟨hc,hd⟩ := hF.through j
    refine ⟨hm.mul hc,fun x => ?_⟩
    unfold w
    rw [norm_mul]
    exact mul_le_mul (hn x) (hd x) (norm_nonneg _) ((norm_nonneg _).trans (hn x))
  refine (Ports.Uniform.integrate (A:=Bounded P B) (ψ:=w) h ha).congr ?_
  intro u F _
  rw [Host.split hp]
  simp only [w,mul_assoc,amplified]
  rfl

theorem extend {X : Type} {A : X → Prop} {f g : ℝ → X → ℂ} (h : Cover A f)
    (e : ∀ᶠ u in 𝓝 (0:ℝ), ∀ x, A x → f u x = g u x) : Cover A g := by
  obtain ⟨G,c,hc,hg,he⟩ := h
  refine ⟨G,c,hc,hg,?_⟩
  filter_upwards [he,e] with u hu hv
  exact fun x hx => (hu x hx).trans (hv x hx)

def window (P : Params) (T : ℝ) (t : Ends) (d : Bool) (u : ℝ) (F : CVec → ℂ) :=
  ∫ x, sampleAt P P.Λ T Source.Reduction.off (curveMomentum P.m u) (restMomentum P.m) t d x *
    F (mainLine P 2 x (idx (!d)))

theorem sample_int (hp : Regulated P) (hh : band P p' p) (t : Ends) (D : Ct)
    (hf : Single.Acts P (adjust P P.Λ T)) (d : Bool) :
    Integrable (sampleAt P P.Λ T D p' p t d) := by
  obtain ⟨_,hf⟩ := hf
  exact integrable_finsetSum _ fun i _ => node hp (Drive.raw _) D t hh hf
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
