/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendPhoton
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform neighborhood of the electron mass shell, with both energy signs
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

def collar (P : Params) := Real.sqrt (P.m^2 + interval P 9) - P.m

theorem collar_pos (hp : Regulated P) : 0 < collar P := by
  have hi := interval_pos hp (b:=9) (by decide)
  have hh := Real.sq_sqrt (show 0 ≤ P.m^2 + interval P 9 by positivity)
  unfold collar
  nlinarith [Real.sqrt_nonneg (P.m^2+interval P 9),hp.hm]

theorem collar_sq (hp : Regulated P) :
    (P.m + collar P)^2 = P.m^2 + interval P 9 := by
  have hi := interval_pos hp (b:=9) (by decide)
  rw [collar,add_sub_cancel,Real.sq_sqrt (by positivity)]

variable {B : Contraction 1 0 κ}

theorem self_clear (hp : Regulated P) (hc : IsOnePI B) (hn : N ≤ 9)
    (h : -(P.m + collar P)^2 < dot p p) :
    ∃ θ, Clear P (OrderNine.flavors P) ![p] ![p] ![] B θ := by
  rw [collar_sq hp] at h
  have ha : 0 < P.m^2 + interval P 9 := add_pos (sq_pos_of_pos hp.hm) (interval_pos hp (by decide))
  obtain ⟨_,hw⟩ := admissible hp hc hn (by decide) ![p] ![p] ![] rfl rfl
    (fun j => j.elim0) (adapted_future ha h) (virtual_slack ha h)
  exact hw.admits hp (.of_one hc (by decide)) (by simp)

theorem self_passage (hp : Regulated P) (hd : OrderNine.lower P D)
    (hc : IsOnePI B) {g : Grading κ} (hg : gradedOrder κ g ≤ 9)
    (h : -(P.m + collar P)^2 < dot p p) (a b : Fin 4) :
    Passage (L:=n B) (fun ε =>
      VertexReduction.density {P with ε} (OrderNine.flavors P) D B g
        ![p] ![p] ![] ![a] ![b] ![])
      (density0 P D B g ![p] ![p] ![] ![a] ![b] ![]) :=
  chosen_passage _ _ _ hp (.of_one hc (by decide)) (ninth hd hc (by decide) hg _)
    (self_clear hp hc ((size_le g).trans hg) h)

end
end QED.PowerCounting
end
