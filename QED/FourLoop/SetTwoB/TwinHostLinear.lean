/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostPauli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Linearity of the response of the metric terms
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

open Single (Test Acts Converges bridge sampled sampled_mem probe cost away_ne)
open Ports.Uniform (Cover)

theorem value_add (hp : Regulated P) (hc : Drive.Sound C) (D : Ct) (t : Ends)
    (hb : band P p' p) (hf : Acts P f) (hg : Acts P g) :
    value C P D p' p t (fun z => f z + g z) = value C P D p' p t f + value C P D p' p t g := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  have he : test C P D p' p t (fun z => f z + g z) =
      fun x => test C P D p' p t f x + test C P D p' p t g x := by
    funext x
    simp only [test,Single.weight,add_div,mul_add]
  rw [value,value,value,he,integral_add (node hp hc D t hb hf) (node hp hc D t hb hg),mul_add]

theorem value_scale (C : Plate n r s) (P : Params) (D : Ct) (t : Ends) (c : ℂ) :
    value C P D p' p t (fun z => c * f z) = c * value C P D p' p t f := by
  have he : test C P D p' p t (fun z => c * f z) =
      fun x => c * test C P D p' p t f x := by
    funext x
    simp only [test,Single.weight,mul_div_assoc,mul_left_comm c]
  rw [value,value,he,integral_const_mul,mul_left_comm c]

theorem response_scale (hp : Regulated P) (D : Ct) (hf : Acts P f) (c : ℂ) :
    response P D (fun z => c * f z) = c * response P D f := by
  refine tendsto_nhds_unique (limit hp D (hf.scale c))
    (Unity.congr_near ((limit hp D hf).smul c) ?_)
  refine .of_forall fun _ => ?_
  funext μ
  ext i j
  simp only [total,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,value_scale,← Finset.mul_sum]
  ring

theorem response_add (hp : Regulated P) (D : Ct) (hf : Acts P f) (hg : Acts P g) :
    response P D (fun z => f z + g z) = response P D f + response P D g := by
  refine tendsto_nhds_unique (limit hp D (hf.add hg))
    (Unity.congr_near ((limit hp D hf).add (limit hp D hg)) ?_)
  filter_upwards [Unity.nearby hp] with u hu
  funext μ
  ext i j
  simp only [total,Matrix.add_apply,Matrix.of_apply,
    value_add hp (Drive.raw _) D _ hu.1 hf hg,Finset.sum_add_distrib]
  ring
end
end QED.ChainPilot.Twin.Ward.Host
end
