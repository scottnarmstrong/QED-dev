/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.SharpIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From small external momenta to the full admissible ray
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.RealForm
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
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
variable {g : Grading κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
open Plane
open QED.GradedProof.SE2Real
open scoped ComplexConjugate

theorem near_origin (hp : Regulated P) (hc : External C)
    (hd : Shared (flavors P) D g C) (po pi : Fin nf → Vec) (q : Fin na → Vec) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ e, transform (entry P D C g (t • po) (t • pi) (t • q)) e =
      -entry P D C g (t • po) (t • pi) (t • q) e := by
  have hg (s) : Good P (flavors P)
      (extPart C ((0:ℝ) • po) ((0:ℝ) • pi) ((0:ℝ) • q)) (plane s) := by
    rw [zero_smul,zero_smul,zero_smul,zero_parts]
    exact allowed s hp C
  filter_upwards [along_compact path (cont_parts C po pi q).continuousAt hg,
    clear_near hp C po pi q] with t ht hr
  exact real_entry hp hc hd hr ht

theorem analytic_conj {f : ℝ → ℂ} {x : ℝ} (h : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun t => conj (f t)) x :=
  (conjCLE.toContinuousLinearMap.analyticAt _).comp h

theorem conjugate (hp : Regulated P) (hc : External C)
    (hd : Shared (flavors P) D g C) (hr : Admits P C po pi q) (e : Pins nf na) :
    transform (entry P D C g po pi q) e = -entry P D C g po pi q e := by
  let u := fun t => transform (fun b => Plane.ray P D C g po pi q b t) e
  let v := fun t => -Plane.ray P D C g po pi q e t
  have ha : AnalyticOnNhd ℝ u (Set.Icc 0 1) := fun x hx =>
    analytic_sum _ _ (fun b => analyticAt_const.mul (analytic_conj (analytic_ray hp hc hd hr b x hx)))
  have hb : AnalyticOnNhd ℝ v (Set.Icc 0 1) := fun x hx => (analytic_ray hp hc hd hr e x hx).neg
  have hg : u =ᶠ[𝓝 0] v := by
    filter_upwards [near_origin hp hc hd po pi q] with t ht
    exact ht e
  have he : u 1 = v 1 := ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_Icc
    (by simp) hg (by simp)
  simpa only [v,u,Plane.ray,one_smul] using he

def Fixed (V : Pins nf na → ℂ) := ∀ e, transform V e = V e

def Skew (V : Pins nf na → ℂ) := ∀ e, transform V e = -V e

theorem Skew.mul {V : Pins nf na → ℂ} (z : ℂ) (hz : conj z = z) (h : Skew V) :
    Skew (fun e => z * V e) := by
  intro e
  rw [transform_mul,h,hz,mul_neg]

theorem Skew.sum {ι : Type*} (s : Finset ι) (V : ι → Pins nf na → ℂ)
    (h : ∀ i ∈ s, Skew (V i)) : Skew (fun e => ∑ i ∈ s, V i e) := by
  intro e
  rw [transform_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi e

theorem Skew.normalize {V : Pins nf na → ℂ} (h : Skew V) :
    Fixed (fun e => (1/I) * V e) := by
  intro e
  rw [transform_mul,h,map_div₀,map_one,conj_I,div_neg,neg_mul_neg]

theorem selected (Sel : Select nf na) {K : ℕ}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → Skew (entry P D C g po pi q)) :
    Fixed (chosenEntries P D Sel K po pi q) := by
  unfold chosenEntries
  refine Skew.normalize ?_
  unfold selected0
  refine Skew.sum _ _ fun n _ => Skew.mul _ (by rw [map_inv₀,map_natCast]) ?_
  refine Skew.sum _ _ fun κ _ => Skew.sum _ _ fun g hg =>
    Skew.sum _ _ fun C hc => Skew.mul _ (by rw [map_intCast]) ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

end
end QED.PowerCounting.RealForm
end
