/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameCornerGap
public import QED.FourLoop.SetTwo.MarkedFrameCornerTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two corner orientations and the dependence on the marked line
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Cubic (ladder_site self_site corner_site)
open QED.ChainProof.SetCUnitM QED.ChainProof.SetCRegDisp
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop
open QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.Integration.ChengWu
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
noncomputable section
variable {P : Params} {C A B W H E v a b s t r u x y z : ℝ}
variable {R S : ℝ → ℝ} {f g : ℂ → ℂ}
variable {n : ℕ}

open QED.TwoLoop.UnitSCReduce
variable {D K : ℝ}

open QED.TwoLoop.UnitLGraph QED.TwoLoop.UnitSCGraph
variable {w : Fin 4 → ℝ} {q : Fin 5 → ℝ}

def termC (o : Bool) (a : ℝ) (R : ℝ → ℝ) (q : Fin 5 → ℝ) :=
  cornerTermDressed R o a (q 0) (q 1) (q 2) (q 3) (q 4)

def corner (o : Bool) (a b : ℝ) (R : ℝ → ℝ) (q : Fin 5 → ℝ) :=
  termC o a R q - termC o b R q

theorem measC (hr : Measurable R) (a b : ℝ) (o : Bool) :
    Measurable (onSimplex (corner o a b) R) := by
  have hD := measurable_deriv R
  have h (k : ℝ) : Measurable (termC o k R) := by
    unfold termC
    cases o <;>
      simp only [cornerTermDressed,Bool.false_eq_true,ite_false,ite_true,gCE,gCEn,gCU,gCW,
        gCM1,gCM2,cpM1pa,cpM1pb,cpM1pc,cpM1pd,cpM2pa,cpM2pb,cpM2pc,cpM2pd] <;> fun_prop
  exact ((h a).sub (h b)).comp (continuous_simplexPoint' (m:=4)).measurable

theorem corner_span (o : Bool) (q : Fin 5 → ℝ) (a b : ℝ) (R : ℝ → ℝ) :
    corner o a b R q = q 0 *
      span (C₁ q) (C₂ q) (eC q) (if o then q 3 else q 4) (if o then q 4 else q 3) a b R := by
  simp only [corner,termC,cornerTermDressed,span,node,C₁,C₂,eC,weight,first,second,
    UC,neg_div,neg_mul,sub_eq_add_neg,mul_add,mul_neg]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
