/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeVertex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The spectator limit commutes with the even transfer quotient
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

structure Setup (P : Params) (T : ℝ) : Prop extends Physical P where
  cutoff : 2*P.m ≤ P.Λ
  mass : 4 ≤ T

def image (P : Params) (T : ℝ) (F : CVec → ℂ) :=
  Ports.Uniform.second fun u => form P T u F

def apply (P : Params) (T : ℝ) (F : CVec → ℂ) := Soft.reading P (image P T F)

theorem limit (h : Setup P T) (hf : Allowed P F) :
    Tendsto (evenQuot (fun u => form P T u F)) (𝓝[≠] 0) (𝓝 (image P T F)) := by
  obtain ⟨_,hf⟩ := hf
  exact (cover h.toPhysical h.cutoff h.mass _).limit hf (rest P T F)

theorem integrable (h : Setup P T) (hu : band P (curveMomentum P.m u) (restMomentum P.m)) :
    Integrable (integrand P T u) :=
  (applies h.toPhysical h.hL h.cutoff h.mass Source.Reduction.off hu).1

theorem weighted_int (h : Setup P T) (hu : band P (curveMomentum P.m u) (restMomentum P.m))
    (hf : Allowed P F) :
    Integrable fun x => integrand P T u x * F (mainLine P 2 x 1) := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨hc,hd⟩ := hf.through (1 : Fin 2)
  exact (integrable h hu).mul_bdd hc.aestronglyMeasurable (.of_forall hd)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {S : ι → CVec → ℂ}

theorem stable (h : Setup P T) (hf : Bounded P B F)
    (hs : ∀ᶠ i in l, Bounded P B (S i))
    (ht : ∀ x, Tendsto (fun i => S i (shifted P x)) l (𝓝 (F (shifted P x)))) :
    Tendsto (fun i => apply P T (S i)) l (𝓝 (apply P T F)) := by
  have hc : Continuous (Soft.reading P) := by unfold Soft.reading; fun_prop
  refine hc.continuousAt.tendsto.comp ((cover h.toPhysical h.cutoff h.mass B).stable
    (fun y _ => rest P T y) hf hs ?_)
  filter_upwards [Unity.nearby h.toRegulated] with u hu
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖integrand P T u x‖ * B) ?_ ?_ ((integrable h hu.1).norm.mul_const _) ?_
  · filter_upwards [hs] with i hi
    exact (weighted_int h hu.1 ⟨_,hi⟩).aestronglyMeasurable
  · filter_upwards [hs] with i hi
    refine .of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hi.through (1:Fin 2)).2 x) (norm_nonneg _)
  exact .of_forall fun x => (ht (x 1)).const_mul _
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
