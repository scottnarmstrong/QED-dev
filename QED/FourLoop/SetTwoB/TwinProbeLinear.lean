/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeStable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Linearity and recognition by a spectator propagator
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

theorem add (h : Setup P T) (hf : Allowed P F) (hg : Allowed P G) :
    apply P T (fun v => F v + G v) = apply P T F + apply P T G := by
  have he : ∀ᶠ u in 𝓝[≠] (0:ℝ),
      form P T u (fun v => F v + G v) = form P T u F + form P T u G := by
    filter_upwards [nhdsWithin_le_nhds (Unity.nearby h.toRegulated)] with u hu
    simp only [form,mul_add]
    exact integral_add (weighted_int h hu.1 hf) (weighted_int h hu.1 hg)
  unfold apply
  rw [← Link.read_add]
  apply congrArg
  refine tendsto_nhds_unique (limit h (hf.add hg)) (((limit h hf).add (limit h hg)).congr' ?_)
  filter_upwards [he,Axial.reverse.eventually he] with u ha hb
  simp only [evenQuot,ha,hb]
  ring

theorem smul (h : Setup P T) (hf : Allowed P F) (c : ℝ) :
    apply P T (fun v => (c:ℂ) * F v) = c * apply P T F := by
  have he (u : ℝ) : form P T u (fun v => (c:ℂ) * F v) = c * form P T u F := by
    simp only [form,← integral_const_mul,mul_left_comm (c:ℂ)]
  have hh : image P T (fun v => (c:ℂ) * F v) = (c:ℂ) * image P T F := by
    refine tendsto_nhds_unique (limit h (hf.smul _)) (((limit h hf).const_mul (c:ℂ)).congr ?_)
    intro u
    simp only [evenQuot,he]
    ring
  have re_mul (z : ℂ) : ((c:ℂ) * z).re = c * z.re := by simp [Complex.mul_re]
  simp only [apply,hh,Soft.reading,mul_div_assoc,re_mul]
  ring

theorem sub (h : Setup P T) (hf : Allowed P F) (hg : Allowed P G) :
    apply P T (fun v => F v - G v) = apply P T F - apply P T G := by
  have he := add h hf (hg.smul ((-1:ℝ):ℂ))
  rw [smul h hg] at he
  simpa only [ofReal_neg,ofReal_one,neg_one_mul,sub_eq_add_neg] using he

theorem step (h : Setup P T) (hf : Allowed P F)
    (he : ∀ x, diff P 0 (shifted P x) * F (shifted P x) = G (shifted P x)) :
    Tendsto (observe P T G) (𝓝[≠] 0) (𝓝 (apply P T F)) := by
  have hc : Continuous (Soft.reading P) := by unfold Soft.reading; fun_prop
  have e (u : ℝ) : form P T u F = sampleCurve P T G u := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hh : diff P 0 (mainLine P 2 x 1) * F (mainLine P 2 x 1) = G (mainLine P 2 x 1) :=
      he (x 1)
    simp only [integrand,density,← hh]
    ring
  refine (hc.continuousAt.tendsto.comp (limit h hf)).congr ?_
  intro u
  simp only [observe,Function.comp_apply,e]
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
