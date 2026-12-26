/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analyticity and signed sums of derivatives for any selected family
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
variable {k : ℕ} {u' v : ℝ → Vec}

def slope0 (P : Params) (D : Ct) (C : Contraction nf na κ) (g : Grading κ)
    (po pi : ℝ → Fin nf → Vec) (q : ℝ → Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :=
  variation P D C g po pi q a b μ (choice P (po 0) (pi 0) (q 0) C)

theorem vary0 (hp : Regulated P) (hc : External C)
    (hd : Shared (OrderNine.flavors P) D g C)
    (ht : ∃ θ, Clear P (OrderNine.flavors P) (po 0) (pi 0) (q 0) C θ)
    (hu : ExternalCurve po pi q) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Varies (fun t => value0 P D C g (po t) (pi t) (q t) a b μ)
      (slope0 P D C g po pi q a b μ) :=
  (vary hp hc hd (chosen ht) hu a b μ).2

/-- Same factorials, signs and summation scope as `selected0`. -/
def selectedD (P : Params) (D : Ct) (nf na : ℕ)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → Prop)
    (K : ℕ) (po pi : ℝ → Fin nf → Vec) (q : ℝ → Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) : ℂ :=
  ∑ N ∈ Finset.range (K + 1), (N.factorial : ℂ)⁻¹ *
    ∑ κ : Fin N → Wick.VertexKind,
      ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (K + 1)).filter
          (fun g => gradedOrder κ g = K),
        ∑ C ∈ (Finset.univ : Finset (Contraction nf na κ)).filter (fun C => Sel C g),
          ((fermionSign C : ℤ) : ℂ) * slope0 P D C g po pi q a b μ

theorem vary_selected
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → Prop)
    {K : ℕ} {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g →
        Varies (fun t => value0 P D C g (po t) (pi t) (q t) a b μ)
          (slope0 P D C g po pi q a b μ)) :
    Varies (fun t => selected0 P D nf na Sel K (po t) (pi t) (q t) a b μ)
      (selectedD P D nf na Sel K po pi q a b μ) := by
  unfold selected0 selectedD
  refine Varies.sum _ _ _ fun n _ => Varies.scale _ ?_
  refine Varies.sum _ _ _ fun κ _ => Varies.sum _ _ _ fun g hg =>
    Varies.sum _ _ _ fun C hc => Varies.scale _ ?_
  exact h C g (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hc).2

theorem Curve.self_path (h : Curve v) :
    ExternalCurve (fun t => ![v t]) (fun t => ![v t]) (fun _ => ![]) :=
  ⟨fun i => by rw [Subsingleton.elim i 0]; exact h,
   fun i => by rw [Subsingleton.elim i 0]; exact h, fun _ => .const _⟩

theorem Curve.vertex_path (h : Curve u') (h' : Curve v) :
    ExternalCurve (fun t _ => u' t) (fun t _ => v t) (fun t _ => u' t - v t)
      (nf:=1) (na:=1) :=
  ⟨fun _ => h,fun _ => h',fun _ => h.sub h'⟩

theorem Curve.photon_path (h : Curve v) :
    ExternalCurve (fun _ => ![]) (fun _ => ![]) (fun t => ![v t,-v t]) := by
  refine ⟨fun _ => .const _,fun _ => .const _,fun j => ?_⟩
  refine Fin.cases h (fun i => ?_) j
  rw [Subsingleton.elim i 0]
  simpa using (Curve.const 0).sub h

end
end QED.PowerCounting
end
