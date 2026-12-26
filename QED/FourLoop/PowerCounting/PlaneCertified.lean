/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneLaw
public import QED.FourLoop.PowerCounting.FlipCheck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalence of order-nine accuracy and the rest-frame rational disc specification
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

open QED.ChainProof
variable {η ρ : ℝ} {a r : ℚ}

theorem form_factors (hp : Regulated P) (hd : OrderNine.lower P D)
    (hs : IsPairQ P.m p' p) :
    ∃! F, QED.OneLoop.IsFormFactorPair P.e P.m p' p (total0 P D p' p) F :=
  Joint.form_factors hp hd (transforms hp hd) hs (Network.on_shell hp hd hs)

theorem exact_value (hp : Regulated P) (hd : OrderNine.lower P D) :
    SpinFlip.value P D = Joint.soft P D :=
  SpinFlip.correct hp hd (transforms hp hd)

theorem soft_limit (hp : Regulated P) (hd : OrderNine.lower P D) (hη : 0 < η) :
    ∃ Q > 0, ∀ p' p, OrderNine.shell P.m Q p' p →
      OrderNine.limit P D p' p (total0 P D p' p) ∧
      (∃! F, QED.OneLoop.IsFormFactorPair P.e P.m p' p (total0 P D p' p) F) ∧
      ∀ F, QED.OneLoop.IsFormFactorPair P.e P.m p' p (total0 P D p' p) F →
        ‖observable P F - SpinFlip.value P D‖ < η := by
  obtain ⟨Q,hQ,h⟩ := Joint.close hp hd (transforms hp hd) hη
  refine ⟨Q,hQ,fun p' p hs => ?_⟩
  have hu : IsPairQ P.m p' p := ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1⟩
  have hv := Network.on_shell hp hd hu
  rw [exact_value hp hd]
  exact ⟨hv,form_factors hp hd hu,(h p' p hs _ hv).2⟩

theorem at_rest : Window A ρ ↔ Joint.RestWindow A ρ := Joint.window_iff law

theorem discs : Window A ρ ↔ SpinFlip.BoxWindow A ρ := SpinFlip.window_iff law

/-- Covers of the actual sixteen entries, the lower orders, matching and uniform
regulator estimates are still required. There is no extra covariance hypothesis. -/
theorem rational : Window a r ↔ SpinFlip.Receipts a r := (SpinFlip.receipts_iff law).symm

theorem error (h : SpinFlip.Receipts a r) (ht : Target A) :
    |A - (a:ℝ)| ≤ (r:ℝ) := by
  simpa only [Real.dist_eq,zero_add] using overlap ht (rational.mpr h)

end
end QED.PowerCounting.Plane
end
