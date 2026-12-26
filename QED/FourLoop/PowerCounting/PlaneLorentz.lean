/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covariance of each integrated tagged contraction throughout the vertex region
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Plane
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {g : Grading κ} {po pi q : Fin 1 → Vec}
open Network

def Covariant (M : RealMat) (S T : Mat) (u v : Pins nf na → ℂ) :=
  ∀ e, v e = ∑ b, outer M S T e b * u b

theorem analytic_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ) {t : ℝ}
    (h : ∀ i, AnalyticAt ℝ (f i) t) :
    AnalyticAt ℝ (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem along {C : Contraction nf na κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
    (hp : Regulated P) (hc : External C)
    (hd : Shared (flavors P) D g C) (h : IsSpinLift M S T)
    (hr : Admits P C po pi q) (hr' : Admits P C (act M po) (act M pi) (act M q)) :
    Covariant M S T (entry P D C g po pi q) (entry P D C g (act M po) (act M pi) (act M q)) := by
  intro e
  let u := fun t => ∑ b, outer M S T e b * ray P D C g po pi q b t
  let v := ray P D C g (act M po) (act M pi) (act M q) e
  have ha : AnalyticOnNhd ℝ u (Set.Icc 0 1) := fun x hx =>
    analytic_sum _ _ (fun b => analyticAt_const.mul (analytic_ray hp hc hd hr b x hx))
  have hb : AnalyticOnNhd ℝ v (Set.Icc 0 1) := analytic_ray hp hc hd hr' _
  have hg : v =ᶠ[𝓝 0] u := by
    filter_upwards [small hp hc hd h po pi q] with t ht
    exact ht e
  have he : v 1 = u 1 := hb.eqOn_of_preconnected_of_eventuallyEq ha isPreconnected_Icc
    (by simp) hg (by simp)
  simpa only [v,u,ray,one_smul] using he

theorem contraction (hp : Regulated P) (hc : IsOnePI C)
    (hd : Shared (flavors P) D g C) (h : IsSpinLift M S T) (hr : VertexRegion P p' p) :
    Covariant M S T (readAt P D C g p' p) (readAt P D C g (M *ᵥ p') (M *ᵥ p)) := by
  have ha := vertex_admits hp hc (region_move (spin_orth h) hr)
  have hq : (fun _ : Fin 1 => M *ᵥ p' - M *ᵥ p) = act M (fun _ => p'-p) :=
    funext fun _ => (Matrix.mulVec_sub M p' p).symm
  rw [hq] at ha
  unfold readAt
  rw [hq]
  exact along hp (.of_one hc (by decide)) hd h (vertex_admits hp hc hr) ha

end
end QED.PowerCounting.Plane
end
