/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.CutVertex
public import QED.ChainProof.HCKinematics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full spacelike prescription limit at order nine
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Network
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

theorem family (hp : Regulated P) (hd : OrderNine.lower P D)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    {K : ℕ} (hk : K ≤ 9)
    (hh : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    (hs : VertexRegion P p' p) :
    IsFamilyVertexLimit P (OrderNine.flavors P) D Sel K p' p (vertex0 P D Sel K p' p) := by
  intro μ i j
  unfold familyVertex vertex0
  simp only [Matrix.of_apply]
  refine Tendsto.const_mul _ (selected_pass Sel ?_)
  intro N κ C g hg hc
  have h := hh C g hg hc
  exact (chosen_passage _ _ _ hp (.of_one h (by decide))
    (ninth hd h (by decide) (hg.le.trans hk) _) (hs.clear hp h)).limit


theorem whole (hp : Regulated P) (hd : OrderNine.lower P D) (hs : VertexRegion P p' p) :
    OrderNine.limit P D p' p (total0 P D p' p) :=
  family hp hd (fun C _ => IsOnePI C) le_rfl (fun _ _ _ h => h) hs

theorem spacelike_limit (hp : Regulated P) (hd : OrderNine.lower P D)
    (ho : dot p' p' = -P.m^2) (hi : dot p p = -P.m^2)
    (hs : 0 ≤ dot (p'-p) (p'-p)) : OrderNine.limit P D p' p (total0 P D p' p) :=
  whole hp hd (spacelike hp ho hi hs)

theorem on_shell (hp : Regulated P) (hd : OrderNine.lower P D)
    (hs : QED.ChainProof.IsPairQ P.m p' p) :
    OrderNine.limit P D p' p (total0 P D p' p) :=
  spacelike_limit hp hd hs.1 hs.2.1 hs.2.2.2.2.le

theorem one_limit {V W : OrderNine.Vertex}
    (hv : OrderNine.limit P D p' p V) (hw : OrderNine.limit P D p' p W) : V = W :=
  funext fun μ => Matrix.ext fun i j => tendsto_nhds_unique (hv μ i j) (hw μ i j)

theorem unique (hp : Regulated P) (hd : OrderNine.lower P D)
    (hs : QED.ChainProof.IsPairQ P.m p' p) :
    ∃! V, OrderNine.limit P D p' p V :=
  ⟨_,on_shell hp hd hs,fun _ hv => one_limit hv (on_shell hp hd hs)⟩

end
end QED.PowerCounting.Network
end
