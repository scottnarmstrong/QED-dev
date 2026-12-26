/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraReal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Identify the renormalized one-loop tensor by uniqueness of analytic continuation
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)

theorem tensor_diff (a : Duo) : Differentiable ℂ (fun k => tensor k a) :=
  (differentiable_dotC.mul_const _).sub ((differentiable_apply _).mul (differentiable_apply _))

theorem tensor_analytic (a : Duo) (y : Space) (z : ℂ) :
    AnalyticAt ℂ (fun z => tensor (mk z y) a) z :=
  ((tensor_diff a).comp (Tube.mk_diff y)).analyticAt z

theorem lhs (hp : Regulated P) (D : Ct) (a : Duo) (y : Space) :
    AnalyticOnNhd ℂ (fun z => low (oneLoop P D) (-(mk z y)) a) (strip P.m) := by
  simp only [subtracted]
  exact fun z hz => (Tube.analytic hp le_rfl y a z hz).sub
    (analyticAt_const.mul (tensor_analytic a y z))

theorem rhs (hp : Regulated P) (a : Duo) (y : Space) :
    AnalyticOnNhd ℂ (fun z => vp P (mk z y) a) (strip P.m) :=
  fun z hz => (analyticAt_const.mul
    ((analytic_one (suitable hp) _ (valid hp.hm hz y)).comp (f:=fun z => scale P (mk z y))
      (scale_analytic P y z hz))).mul
      (tensor_analytic a y z)

theorem away (hp : Physical P) (hd : QED.OrderNine.lower P D) (a : Duo)
    (hy : 0 < sq3 y) (hz : z ∈ strip P.m) :
    low (oneLoop P D) (-(mk z y)) a = vp P (mk z y) a := by
  have h₀ : (0:ℂ) ∈ strip P.m := by
    simpa using Tube.on_real (show |(0:ℝ)| < P.m/2 by simpa using half_pos hp.hm)
  refine from_real (lhs hp.toRegulated D a y) (rhs hp.toRegulated a y)
    (Tube.convex_strip _).isPreconnected h₀ ?_ hz
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, |t| < P.m/2 :=
    (continuous_abs.tendsto _).eventually (gt_mem_nhds (by simpa using half_pos hp.hm))
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, t^2 < sq3 y :=
    ((continuous_id.pow 2).tendsto _).eventually (gt_mem_nhds (by simpa using hy))
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds]
    with t ht ht'
  apply real_value hp hd ht _ a
  have he : QED.Minkowski.dot (pack t y) (pack t y) = -(t^2) + sq3 y := by
    simp [pack,QED.Minkowski.dot_eq,sq3,Fin.sum_univ_three,pow_two,
      show (Fin.cons t y : Vec) 2 = y 1 from rfl,show (Fin.cons t y : Vec) 3 = y 2 from rfl]
    ring
  rw [he]; linarith
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
