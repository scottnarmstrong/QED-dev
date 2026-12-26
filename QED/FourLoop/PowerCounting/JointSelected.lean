/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.JointAmplitude
public import QED.FourLoop.PowerCounting.CutFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint differentiability for selected sums of proper contractions
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Joint
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
variable {r : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
variable {po pi : Data r → Fin nf → Vec} {q : Data r → Fin na → Vec}
variable {g : Grading κ} {θ : Shift (n C)}
variable {k : ℕ} {u' v : Data r → Vec}

theorem differentiate (hp : Regulated P) (hc : External C)
    (hd : Shared (OrderNine.flavors P) D g C)
    (ht : ∃ θ, Clear P (OrderNine.flavors P) (po 0) (pi 0) (q 0) C θ)
    (hu : ExternalChart po pi q) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    DifferentiableAt ℝ (fun t => value0 P D C g (po t) (pi t) (q t) a b μ) 0 := by
  obtain ⟨θ,hθ⟩ := ht
  have hf := disk_density P _ D g a b μ hc (moments hp.ha hp.hb) hθ hu
  refine (hf.differentiable.const_mul (zeta^(n C))).congr_of_eventuallyEq ?_
  filter_upwards [open_chart hθ hu] with t hx
  exact independent P _ D g (po t) (pi t) (q t) a b μ hc hd (moments hp.ha hp.hb)
    (chosen ⟨_,hx⟩) hx

theorem selected
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → Prop)
    {K : ℕ} {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
        DifferentiableAt ℝ (fun t => value0 P D C g (po t) (pi t) (q t) a b μ) 0) :
    DifferentiableAt ℝ (fun t => selected0 P D nf na Sel K (po t) (pi t) (q t) a b μ) 0 := by
  unfold selected0
  refine DifferentiableAt.fun_sum fun n _ => DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum fun κ _ => DifferentiableAt.fun_sum fun g hg =>
    DifferentiableAt.fun_sum fun C hc => DifferentiableAt.const_mul ?_ _
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

theorem Chart.self_path (h : Chart v) :
    ExternalChart (fun t => ![v t]) (fun t => ![v t]) (fun _ => ![]) :=
  ⟨fun i => by rw [Subsingleton.elim i 0]; exact h,
   fun i => by rw [Subsingleton.elim i 0]; exact h, fun _ => .const _⟩

theorem Chart.vertex_path (h : Chart u') (h' : Chart v) :
    ExternalChart (fun t _ => u' t) (fun t _ => v t) (fun t _ => u' t - v t)
      (nf:=1) (na:=1) :=
  ⟨fun _ => h,fun _ => h',fun _ => h.sub h'⟩

theorem Chart.photon_path (h : Chart v) :
    ExternalChart (fun _ => ![]) (fun _ => ![]) (fun t => ![v t,-v t]) := by
  refine ⟨fun _ => .const _,fun _ => .const _,fun j => ?_⟩
  refine Fin.cases h (fun i => ?_) j
  rw [Subsingleton.elim i 0]
  simpa using (Chart.const 0).sub h

end
end QED.PowerCounting.Joint
end
