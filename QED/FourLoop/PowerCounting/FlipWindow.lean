/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlipRational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The order-nine precision target in terms of sixteen certified discs at rest
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.SpinFlip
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
open Matrix QED.Dirac QED.OneLoop
open QED.ChainProof
open QED.TwoLoop.PauliZero (restMomentum)
variable {m t e : ℝ} {V : OrderNine.Vertex} {F : ℂ × ℂ}
open QED.ChainProof.SetECtNumLink (linkProj)
open Joint (Transforms)
open QFT.PowerSimplex.Adaptive
variable {ρ R : ℝ}

def BoxWindow (A ρ : ℝ) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => ∃ D, OrderNine.lower X D ∧ matching X D ∧
      ∃ b, Covers b X (fixedCt X D) ∧ Accept b A (η+ρ)

theorem at_rest (hp : Regulated P) (hd : OrderNine.lower P D) (hm : matching P D)
    (h : Joint.LorentzLaw) :
    (∃ b, Covers b P (fixedCt P D) ∧ Accept b A R) ↔
      ‖Joint.soft P (fixedCt P D) - (A:ℂ)‖ < R := by
  have he := fixed_valid hp hd hm
  rw [boxes_iff,correct hp he.lower (h _ hp _ he)]

theorem window_iff (h : Joint.LorentzLaw) : Window A ρ ↔ BoxWindow A ρ := by
  rw [Joint.window_iff h]
  constructor
  · intro hw P he hm η hη
    apply Cutoffs.zip (regulated he hm) (hw P he hm η hη)
    rintro X _ _ hx ⟨D,hd,hc,hb⟩
    exact ⟨D,hd,hc,(at_rest hx hd hc h).mpr hb⟩
  · intro hw P he hm η hη
    apply Cutoffs.zip (regulated he hm) (hw P he hm η hη)
    rintro X _ _ hx ⟨D,hd,hc,hb⟩
    exact ⟨D,hd,hc,(at_rest hx hd hc h).mp hb⟩

end
end QED.PowerCounting.SpinFlip
end
