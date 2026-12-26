/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeReal
public import QED.FourLoop.SetOne.MixBubble
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The deformed, signed Wick insertion is the same Dirac trace as the one-loop integrand
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.PowerCounting.Frame (Continues prescriptionAt axis_inv axis_entire)
open QED.PowerCounting.Polarization (slash_diff)
open QED.Dirac
variable {k q : CVec}

theorem ep (h : denC m 0 k ≠ 0) (i j : Id) :
    Continues (fun z => epC m (1*prescriptionAt z) (cv (ax z k)) i j) (epC m 0 k i j) := by
  simp only [epC,Matrix.smul_apply,smul_eq_mul]
  apply (axis_inv one_ne_zero k h).mul
  refine axis_entire k (f:=fun v => numC m v i j) ?_
  exact (differentiable_const _).sub (slash_diff i j)

theorem sum_product (h : denC m 0 k ≠ 0) (h' : denC m 0 q ≠ 0) (a : Duo) :
    Continues (fun z => Matrix.trace (epC m (1*prescriptionAt z) (cv (ax z k)) *
      gamma a.1 * epC m (1*prescriptionAt z) (cv (ax z q)) * gamma a.2))
      (Matrix.trace (epC m 0 k * gamma a.1 * epC m 0 q * gamma a.2)) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine Continues.sum _ fun i _ => Continues.sum _ fun j _ => Continues.mul ?_ (Continues.const _)
  refine Continues.sum _ fun u _ => Continues.mul ?_ (ep h' _ _)
  exact Continues.sum _ fun v _ => (ep h _ _).mul (Continues.const _)

theorem test (h : Safe P 0 (q+k)) (h' : Safe P 0 q) (a : Duo) :
    Continues (fun z => vacuumPolarizationIntegrand P (1*prescriptionAt z)
      (ax z k) (ax z q) a.1 a.2) (vpC {P with ε := 0} k q a.1 a.2) := by
  have hh (z : ℝ) :
      vacuumPolarizationIntegrand P (1*prescriptionAt z) (ax z k) (ax z q) a.1 a.2 =
      vpC {P with ε := 1*prescriptionAt z} (cv (ax z k)) (cv (ax z q)) a.1 a.2 := by
    rw [vpC_cv];rfl
  simp_rw [hh]
  simp only [vpC,← cv_add,← map_add]
  refine (Continues.const (vpConst P)).mul (Continues.sum _ fun f _ =>
    (Continues.const (P.loopCoeff f:ℂ)).mul ?_)
  exact sum_product (h f) (h' f) a

theorem insertion (h : Safe P 0 (q+k)) (h' : Safe P 0 q) (D : Ct) (a : Duo) :
    I * insert P D .bubble (-k) (fun _ => q) a =
      vpC {P with ε := 0} k q a.1 a.2 := by
  have hh : Allowed P .bubble (-k) (fun _ => q) := by
    constructor
    · intro i f
      obtain ⟨j,hj⟩ : ∃ j, (flavors P).mass f = P.mass j := by
        rcases f with j|⟨j,_⟩
        · exact ⟨j,rfl⟩
        exact j.elim0
      rw [hj]
      change Fin 2 at i
      fin_cases i
      · exact h' j
      · change denC (P.mass j) 0 (q - -k) ≠ 0
        rw [sub_neg_eq_add]
        exact h j
    · intro j; exact j.elim0
  refine ((Continues.const I).mul (lift_inner hh D a)).unique (test h h' a) fun z => ?_
  rw [Mixed.inner_bubble,map_neg,neg_neg,← mul_assoc,mul_one_div_cancel I_ne_zero,one_mul]
  rfl
end
end QED.ChainPilot.Marked.Coil.Tube
end
