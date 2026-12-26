/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic continuation along the entire below-threshold ray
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

theorem quad_scale (p : Vec) (s : ℝ) : dot (s • p) (s • p) = s^2 * dot p p := by
  simp only [dot_eq,Pi.smul_apply,smul_eq_mul]
  ring

theorem safe_scale {a : ℝ} {s : ℝ} (h : -a^2 < dot p p)
    (ha : 0 < a) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    -a^2 < dot (s • p) (s • p) := by
  rw [quad_scale]
  have ht : s^2 ≤ 1 := by nlinarith [hs.1,hs.2]
  by_cases hu : 0 ≤ dot p p
  · exact lt_of_lt_of_le (by nlinarith : -a^2 < 0) (mul_nonneg (sq_nonneg _) hu)
  · exact lt_of_lt_of_le h (by
      simpa only [one_mul] using (mul_le_mul_of_nonpos_right ht (le_of_not_ge hu)))

theorem region_scale (hp : Regulated P) (h : VertexRegion P p' p)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : VertexRegion P (s • p') (s • p) := by
  have hr := radius_pos hp
  have hm := hp.hm
  refine ⟨safe_scale h.1 (by positivity) hs,safe_scale h.2.1 (by positivity) hs,?_⟩
  rw [← smul_sub]
  exact safe_scale h.2.2 (by positivity) hs

theorem region_move (h : Orth M) (hr : VertexRegion P p' p) :
    VertexRegion P (M *ᵥ p') (M *ᵥ p) := by
  unfold Orth at h
  simpa only [VertexRegion,← Matrix.mulVec_sub,h] using hr

def readAt (P : Params) (D : Ct) (C : Contraction 1 1 κ) (g : Grading κ)
    (p' p : Vec) (e : Pins 1 1) :=
  entry P D C g (fun _ => p') (fun _ => p) (fun _ => p'-p) e

def ray (P : Params) (D : Ct) (C : Contraction nf na κ) (g : Grading κ)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (e : Pins nf na) (t : ℝ) :=
  entry P D C g (t • po) (t • pi) (t • q) e

def Admits (P : Params) (C : Contraction nf na κ)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ θ, Clear P (flavors P) (t • po) (t • pi) (t • q) C θ

theorem vertex_admits (hp : Regulated P) (hc : IsOnePI C) (hr : VertexRegion P p' p) :
    Admits P C (fun _ => p') (fun _ => p) (fun _ => p'-p) := by
  intro t ht
  simpa only [Pi.smul_def,smul_sub] using (region_scale hp hr ht).clear hp hc

theorem from_zero {f : ℝ → ℂ} {s : ℝ}
    (ha : AnalyticAt ℝ (fun t => f (s+t)) 0) : AnalyticAt ℝ f s := by
  have hh : AnalyticAt ℝ (fun t => t-s) s := analyticAt_id.sub analyticAt_const
  have hg := (show AnalyticAt ℝ (fun t => f (s+t)) (s-s) by
    rwa [sub_self]).comp (f:=fun t => t-s) hh
  simpa only [Function.comp_def,add_sub_cancel] using hg

theorem analytic_ray {C : Contraction nf na κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
    (hp : Regulated P) (hc : External C)
    (hd : Shared (flavors P) D g C) (hr : Admits P C po pi q) (e : Pins nf na) :
    AnalyticOnNhd ℝ (ray P D C g po pi q e) (Set.Icc 0 1) := by
  intro s hs
  apply from_zero
  have hu (p : Vec) : Curve (fun t : ℝ => (s+t) • p) := by
    simpa only [add_smul] using Curve.linear (s • p) p
  have hv : ExternalCurve (fun t : ℝ => (s+t) • po) (fun t => (s+t) • pi)
      (fun t => (s+t) • q) :=
    ⟨fun i => hu (po i),fun i => hu (pi i),fun i => hu (q i)⟩
  exact (vary0 hp hc hd (by simpa only [add_zero] using! hr s hs)
    hv e.1 e.2.1 e.2.2).analytic

end
end QED.PowerCounting.Plane
end
