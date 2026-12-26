/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarContact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All zero-momentum placements from differentiating a cyclic matrix product
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}
open QED.TwoLoop.Bridge QED.GradedProof
open scoped Matrix.Norms.Operator

abbrev Words (t G : ℕ) := List (Word t G)

def pieces (M : Step t G → Mat) (U : Words t G) :=
  (U.map fun w => (w.map M).prod).sum

theorem pieces_cons (M : Step t G → Mat) (a : Step t G) (U : Words t G) :
    pieces M (U.map (List.cons a)) = M a * pieces M U := by
  simp only [pieces,List.map_map,Function.comp_def,List.map_cons,List.prod_cons]
  exact List.sum_map_mul_left _ _ _

theorem cuts_step (M : Step t G → Mat) (a : Step t G) (w : Word t G) :
    pieces M (cuts (a::w)) =
      M a * M a.probe * (w.map M).prod + M a * pieces M (cuts w) := by
  rw [cuts,← pieces_cons]
  simp only [pieces,List.map_cons,List.prod_cons,List.sum_cons,Matrix.mul_assoc]

theorem contacts_step (M : Step t G → Mat) (a : Step t G) (w : Word t G) (c : ℂ) :
    c • pieces M (contacts (a::w)) =
      (if a.port.isSome then 0 else c • M a.probe) * (w.map M).prod +
        M a * (c • pieces M (contacts w)) := by
  rw [contacts]
  split
  · rw [pieces_cons,zero_mul,zero_add,Matrix.mul_smul]
  · rw [Matrix.mul_smul,← pieces_cons]
    simp only [pieces,List.map_cons,List.sum_cons,List.prod_cons,smul_add,Matrix.smul_mul]

theorem matrix_probe (hp : Regulated P) (hu : Uniform (flavors P) D 3)
    (r : Loops t) (v : Vec) (u : Paint s) (y : Lor G) (z : ℝ) (w : Word t G) :
    let M := link P D r (slide v z) u y.1
    ProbeDeriv P (fun a => primary P D w r (slide v a) u y.1)
      (pieces M (cuts w) + coupling P D • pieces M (contacts w)) z := by
  induction w with
  | nil =>
    simp only [primary,List.map_nil,List.prod_nil,cuts,contacts,pieces,List.sum_nil,
      smul_zero,add_zero]
    exact ProbeDeriv.const P 1 z
  | cons a w ih =>
    have h := (link_probe hp hu r v u y a z).mul ih
    dsimp only
    rw [cuts_step,contacts_step]
    simp only [primary,List.map_cons,List.prod_cons] at h ⊢
    rw [add_add_add_comm,← Matrix.add_mul,← Matrix.mul_add]
    exact h

end
end QED.PowerCounting.Polarization
end
