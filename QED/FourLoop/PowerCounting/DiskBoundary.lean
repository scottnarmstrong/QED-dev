/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskCurve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The external counterterm vertices along a varying path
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
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable {po pi : ℝ → Fin nf → Vec} {q : ℝ → Fin na → Vec}
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
variable {θ : Shift (n C)}


theorem incoming_curve (C : Contraction nf na κ)
    (h : ∀ i, Curve (fun t => pi t i)) (s : Wick.FermionVertex κ) :
    Curve (fun t => psiMomentum₂ C (pi t) 0 s) := by
  cases he : C.1.1 (.inr s) with
  | inl i =>
    have hh (t) : psiMomentum₂ C (pi t) 0 s = pi t i := by
      unfold psiMomentum₂
      split <;> simp_all only [Sum.inl.injEq,reduceCtorEq]
    simp only [hh]
    exact h i
  | inr f =>
    have hh (t) : psiMomentum₂ C (pi t) 0 s = 0 := by
      unfold psiMomentum₂
      split <;> simp_all
    simp only [hh]
    exact .const _

theorem probe_curve (C : Contraction nf na κ)
    (h : ∀ i, Curve (fun t => q t i)) (s : Wick.PhotonSlot κ) :
    Curve (fun t => photonMomentum₂ C (q t) 0 s) := by
  unfold photonMomentum₂
  exact (Curve.sum _ _ fun i => (h i).ite (.const _) _).add (.const _)

theorem spin_boundary_lift (C : Contraction nf na κ)
    (hi : ∀ i, Curve (fun t => pi t i)) :
    EntireLift (fun t => spinBoundary P Φ D g α β lor (pi t) C) := by
  unfold spinBoundary outside
  refine EntireLift.prod _ _ (fun s => ?_)
  simp only [spinAt,split_vertex]
  exact (EntireLift.const _).mul ((incoming_curve C hi s).eval (spin_poly P Φ D g α β lor s))

theorem light_boundary_lift (C : Contraction nf na κ)
    (hq : ∀ i, Curve (fun t => q t i)) :
    EntireLift (fun t => lightBoundary P Φ D g α β lor (q t) C) := by
  unfold lightBoundary outside
  refine EntireLift.prod _ _ (fun s => ?_)
  have h : AffPoly (lightDegree s) (lightVertex P Φ D g α β lor s) := by
    simpa using slot_poly P Φ D g α β lor s 1
  exact (probe_curve C hq s).eval h

theorem boundary_lift (C : Contraction nf na κ) (h : ExternalCurve po pi q) :
    EntireLift (fun t => boundary P Φ D g α β lor (pi t) (q t) a b μ C) :=
  (EntireLift.const _).mul ((spin_boundary_lift P Φ D g α β lor C h.incoming).mul
    (light_boundary_lift P Φ D g α β lor C h.probes))

end
end QED.PowerCounting
end
