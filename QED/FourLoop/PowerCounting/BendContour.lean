/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Allowing a real translation of the energy variables for every spatial momentum
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

abbrev Times (L : ℕ) := Fin L → ℝ
abbrev Spaces (L : ℕ) := Fin L → Space
abbrev Shift (L : ℕ) := Spaces L → Times L

def times (x : Loops L) : Times L := fun i => x i 0
def spaces (x : Loops L) : Spaces L := fun i => Fin.tail (x i)

def move (θ : Shift L) (z : ℂ) (τ : Times L) (v : Spaces L) : CLoops L :=
  fun i => mk (z * τ i + θ v i) (v i)

def bent (θ : Shift L) (x : Loops L) := move θ zeta (times x) (spaces x)

def offset (a : Row L) (q : Vec) (θ : Shift L) (v : Spaces L) :=
  reading a (θ v) + q 0

theorem move_one (θ : Shift L) (τ : Times L) (v : Spaces L) :
    move θ 1 τ v = fun i => cv (Fin.cons ((τ+θ v) i) (v i)) := by
  funext i
  simp only [move,one_mul,cv_cons,Pi.add_apply,Complex.ofReal_add]

theorem move_dilate (θ : Shift L) (z : ℂ) (τ : Times L) (v : Spaces L) (r : ℝ) :
    move θ z (r • τ) v = move θ (r*z) τ v := by
  funext i
  simp only [move,Pi.smul_apply,smul_eq_mul,ofReal_mul]
  ring_nf

theorem move_line (a : Row L) (q : Vec) (θ : Shift L) (z : ℂ) (τ : Times L) (v : Spaces L) :
    lc a q (move θ z τ v) = mk (z * reading a τ + offset a q θ v)
      (reading a v + Fin.tail q) := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [lc,move,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,mk_zero,cv,smul_eq_mul,
      offset,reading_real]
    push_cast
    rw [Finset.mul_sum,← add_assoc,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [lc,move,QED.ChainProof.RepsIntBB.mk,cv,Finset.sum_apply,Fin.tail,reading]

theorem time_space (a : Row L) (x : Loops L) :
    reading a x = pack (reading a (times x)) (reading a (spaces x)) := by
  rw [reading_cons,reading_real]
  rfl

theorem move_diff (θ : Shift L) (τ : Times L) (v : Spaces L) (z : ℂ) :
    DifferentiableAt ℂ (fun w => move θ w τ v) z := by
  refine differentiableAt_pi.2 fun i => ?_
  exact differentiableAt_cons ((differentiableAt_id.mul_const _).add_const _) (differentiableAt_const _)

theorem move_cont (θ : Shift L) (z : ℂ) (v : Spaces L) :
    Continuous fun τ => move θ z τ v := by
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [move,mk_zero]
    exact (continuous_const.mul (continuous_ofReal.comp (continuous_apply i))).add continuous_const
  · simp only [move,QED.ChainProof.RepsIntBB.mk,Fin.cons_succ]
    exact continuous_const

theorem bent_cont {θ : Shift L} (hθ : Continuous θ) : Continuous (bent θ) := by
  have hs : Continuous (spaces (L:=L)) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j.succ).comp (continuous_apply i)
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [bent,move,mk_zero,times]
    exact (continuous_const.mul (continuous_ofReal.comp
      ((continuous_apply 0).comp (continuous_apply i)))).add
        (continuous_ofReal.comp ((continuous_apply i).comp (hθ.comp hs)))
  · simp only [bent,move,QED.ChainProof.RepsIntBB.mk,Fin.cons_succ,spaces,Fin.tail]
    exact continuous_ofReal.comp ((continuous_apply j.succ).comp (continuous_apply i))

end
end QED.PowerCounting
end
