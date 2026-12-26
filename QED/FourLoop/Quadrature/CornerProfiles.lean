/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerControl
public import QED.Chain.SetCKernel
public import QED.Chain.SetASubst
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The subtracted two-loop vertex density and the Källén–Sabry density
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section
open QED.Chain QED.Polylog

/-- Spacelike kernel after removing the factor `(1-u²)` from the resolvent. -/
def A (u : ℝ) := (1-u)/(1+u) * setCLambda (1-u)
def B (v : ℝ) := (1-v)/(1+v) * ksRhoU v

def chart (high : Bool) (z : ℝ) := if high then 1-z/2 else z/2

theorem in_chart (b : Bool) {z : ℝ} (hz : z ∈ J) : chart b z ∈ J := by
  cases b <;> simp only [chart,ite_true,Bool.false_eq_true,ite_false] <;>
    constructor <;> linarith [hz.1,hz.2]

theorem A_formula {u : ℝ} (hu : u ∈ J) :
    A u = (1-u)/(1+u) *
      ((1+u) / ((1-u)*(-u)) * (2 *
        (setCR1 (-u) + setCR2 (-u)*log u + setCR3 (-u)*log (1-u) + setCR4 (-u)*log (1+u)
          + setCR5 (-u)*(4*Li₂ (-u)+2*Li₂ u+log u*(2*log (1+u)+log (1-u)))))
        - 2*u*piHatX (1-u)) := by
  have h0 := hu.1
  have hp := sub_pos.mpr hu.2
  have hq : 1-u ∈ J := ⟨hp,sub_lt_self _ h0⟩
  rw [A,setCLambda,setCKappa,setCDeltaAlpha,piHat_photonVar hq,
    show 1-u-1 = -u by ring,sub_sub_cancel,setCF4]
  simp only [neg_neg,sub_neg_eq_add,← sub_eq_add_neg,Li_two]
  rw [Real.log_mul (by positivity : (1+u)^2 ≠ 0) hp.ne',Real.log_pow]
  push_cast
  rw [show 2-(1-u)=1+u by ring]

theorem li_reflect {z : ℝ} (hz : z ∈ J) :
    Li₂ (1-z/2) = π^2/6 - log (z/2) * log (1-z/2) - Li₂ (z/2) := by
  linarith only [Li₂_add_Li₂_one_sub (by linarith [hz.1] : 0 ≤ z/2)
    (by linarith [hz.2])]

end
end QFT.Corner
end
