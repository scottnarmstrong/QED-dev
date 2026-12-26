/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskAmplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiate the actual prescription limit on a single fixed contour
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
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
variable {po pi : ℝ → Fin nf → Vec} {q : ℝ → Fin na → Vec}
variable {g : Grading κ} {θ : Shift (n C)}

structure Varies (f : ℝ → ℂ) (d : ℂ) : Prop where
  analytic : AnalyticAt ℝ f 0
  slope : HasDerivAt f d 0

namespace Varies
variable {f h : ℝ → ℂ} {d e : ℂ}

theorem const (u : ℂ) : Varies (fun _ => u) 0 :=
  ⟨analyticAt_const,hasDerivAt_const _ _⟩

theorem congr (hf : Varies f d) (he : f =ᶠ[𝓝 0] h) : Varies h d :=
  ⟨hf.analytic.congr he,hf.slope.congr_of_eventuallyEq he.symm⟩

theorem add (hf : Varies f d) (hh : Varies h e) :
    Varies (fun t => f t + h t) (d+e) :=
  ⟨hf.analytic.add hh.analytic,hf.slope.add hh.slope⟩

theorem scale (c : ℂ) (hf : Varies f d) : Varies (fun t => c * f t) (c*d) :=
  ⟨analyticAt_const.mul hf.analytic,hf.slope.const_mul c⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (d : ι → ℂ)
    (h : ∀ i ∈ s, Varies (f i) (d i)) :
    Varies (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

theorem list {ι : Type*} (s : List ι) (f : ι → ℝ → ℂ) (d : ι → ℂ)
    (h : ∀ i ∈ s, Varies (f i) (d i)) :
    Varies (fun t => (s.map (fun i => f i t)).sum) (s.map d).sum := by
  induction s with
  | nil => exact const 0
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i List.mem_cons_self).add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
end Varies

def moving (P : Params) (D : Ct) (C : Contraction nf na κ) (g : Grading κ)
    (po pi : ℝ → Fin nf → Vec) (q : ℝ → Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (θ : Shift (n C)) : Family (n C) :=
  fun t => deformed P (OrderNine.flavors P) D g (po t) (pi t) (q t) a b μ C θ 0

def variation (P : Params) (D : Ct) (C : Contraction nf na κ) (g : Grading κ)
    (po pi : ℝ → Fin nf → Vec) (q : ℝ → Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (θ : Shift (n C)) :=
  zeta^(n C) * ∫ x, tangent (moving P D C g po pi q a b μ θ) x

theorem vary (hp : Regulated P) (hc : External C)
    (hd : Shared (OrderNine.flavors P) D g C)
    (ht : Clear P (OrderNine.flavors P) (po 0) (pi 0) (q 0) C θ)
    (hu : ExternalCurve po pi q) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Integrable (tangent (moving P D C g po pi q a b μ θ)) ∧
    Varies (fun t => value0 P D C g (po t) (pi t) (q t) a b μ)
      (variation P D C g po pi q a b μ θ) := by
  have h : UniformDisk (moving P D C g po pi q a b μ θ) :=
    disk_density P _ D g a b μ hc (moments hp.ha hp.hb) ht hu
  obtain ⟨ha,hi,he⟩ := h.analytic
  refine ⟨hi, (Varies.scale (zeta^(n C)) ⟨ha,he⟩).congr ?_⟩
  filter_upwards [ht.open_path hu] with t hx
  exact independent P _ D g (po t) (pi t) (q t) a b μ hc hd (moments hp.ha hp.hb)
    hx (chosen ⟨_,hx⟩)

end
end QED.PowerCounting
end
