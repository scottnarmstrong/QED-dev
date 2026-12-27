/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinMomentsBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pull back the positive primitive through the fourth power chart
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Moments
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}

variable {x y z : ℝ} {n k : ℕ}

def term (k : ℕ) (x : ℝ) := profile 1 x * x^(4*k+3)
def right (k : ℕ) (x : ℝ) := -primitive k (speed 1 x)

theorem speed_slope (hx : x ∈ J) :
    HasDerivAt (speed 1) (-(4*x^3)/(2*speed 1 x)) x := by
  have hh : 0 < 1-x^4 :=
    sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide : (4:ℕ) ≠ 0))
  have hd : HasDerivAt (fun x : ℝ => 1-x^4) (-(4*x^3)) x := by
    simpa using (hasDerivAt_pow 4 x).const_sub 1
  unfold speed
  simpa using hd.sqrt hh.ne'

theorem power (hx : x ∈ J) : 0 < speed 1 x ∧ 1-(speed 1 x)^2 = x^4 := by
  have hh : 0 < 1-x^4 :=
    sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide : (4:ℕ) ≠ 0))
  simp only [speed,one_mul,sq_sqrt hh.le,sub_sub_cancel]
  exact ⟨Real.sqrt_pos.mpr hh,trivial⟩

theorem change (hx : x ∈ J) (k : ℕ) : HasDerivAt (right k) (term k x) x := by
  obtain ⟨hs,he⟩ := power hx
  have hh := ((slope k (speed 1 x)).comp x (speed_slope hx)).neg
  have h : -(speed 1 x ^ 2 * (3-speed 1 x ^ 2) * (1-speed 1 x ^ 2)^k / 12 *
      (-(4*x^3)/(2*speed 1 x))) = term k x := by
    rw [he,term,profile,slow,pow_add,pow_mul]
    field_simp
    ring
  rw [←h]
  exact hh

theorem term_cont (k : ℕ) : Continuous (term k) := by
  unfold term profile slow speed
  fun_prop

theorem right_cont (k : ℕ) : Continuous (right k) := by
  have hp : Continuous (primitive k) :=
    continuous_iff_continuousAt.mpr fun z => (slope k z).continuousAt
  exact (hp.comp (show Continuous (speed 1) by unfold speed;fun_prop)).neg
end
end QED.ChainPilot.Twin.Moments
end
