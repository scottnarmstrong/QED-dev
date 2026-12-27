/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeCover
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Varying the spectator on both orders of the vertex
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

theorem window_cover (hp : Regulated P) (hf : Single.Acts P (adjust P P.Λ T))
    (t : Ends) (d : Bool) (B : ℝ) : Cover (Bounded P B) (window P T t d) := by
  obtain ⟨_,hf⟩ := hf
  let D := Source.Reduction.off
  refine extend (Cover.sum fun i => through hp (Drive.raw (slot d i)) D t hf (idx (!d)) B) ?_
  filter_upwards [Unity.nearby hp] with u hu
  intro F hF
  obtain ⟨ha,hb⟩ := hF.through (idx (!d))
  have he (i : Fin 6) (_ : i ∈ Finset.univ) :=
    (node hp (Drive.raw (slot d i)) D t hu.1 hf).mul_bdd ha.aestronglyMeasurable (.of_forall hb)
  simp only [window,sampleAt,Finset.sum_mul]
  exact (integral_finsetSum _ he).symm

def changed (P : Params) (T : ℝ) (F : CVec → ℂ) (p' p : Vec) (x : E 2) (μ : Id) :=
  F (mainLine P 2 x 1) • joint P P.Λ T p' p x μ

theorem average (hp : Physical P) (hb : 2*P.m ≤ P.Λ) (ht : 4 ≤ T)
    (hu : band P (curveMomentum P.m u) (restMomentum P.m))
    (hF : Bounded P B F) (μ : Id) :
    Gives (fun x => changed P T F (curveMomentum P.m u) (restMomentum P.m) x μ)
      (Matrix.of fun i j => (1/I)*(zeta^2 * (window P T (i,j,μ) true u F +
        window P T (i,j,μ) false u F))) := by
  intro i j
  let t : Ends := (i,j,μ)
  let D := Source.Reduction.off
  let p' := curveMomentum P.m u
  let p := restMomentum P.m
  have hb' := eligible_cut hp.toRegulated hb
  have hf := (adjusted hp hb' (eligible_mass hp.toRegulated ht) D).1.1
  let r (d : Bool) (x : E 2) :=
    sampleAt P P.Λ T D p' p t d x * F (mainLine P 2 x (idx (!d)))
  have ha (d : Bool) : Average (r d) (window P T t d u F) := by
    obtain ⟨hm,hn⟩ := hF.through (idx (!d))
    exact ⟨(sample_int hp.toRegulated hu t D hf d).mul_bdd hm.aestronglyMeasurable
      (.of_forall hn),rfl⟩
  have hw : Average (fun x => r false (perm x)) (window P T t false u F) :=
    ⟨perm_measure.integrable_comp_of_integrable (ha false).1,
      (perm_measure.integral_comp' _).trans (ha false).2⟩
  refine ((((ha true).add hw).left (zeta^2)).left (1/I)).eq ?_
  intro x
  change F (mainLine P 2 x 1) * joint P P.Λ T p' p x t.2.2 t.1 t.2.1 = _
  rw [Host.pointwise hp hb' D p' p t T]
  simp only [r,idx,Bool.not_true,Bool.not_false,(perm_at P x).1]
  ring
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
