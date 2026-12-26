/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite lists of prescription limits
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

theorem tendsto_list {α : Type} (l : List α) (f : ℝ → α → ℂ) (g : α → ℂ)
    (h : ∀ a ∈ l, Tendsto (fun ε => f ε a) (𝓝[>] 0) (𝓝 (g a))) :
    Tendsto (fun ε => (l.map (f ε)).sum) (𝓝[>] 0) (𝓝 (l.map g).sum) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h x List.mem_cons_self).add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

end
end QED.PowerCounting
end
