/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarResolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation along the spatial direction of the probe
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

def dir : Vec := fun i => Minkowski.metric i 2

theorem dir_two : dir 2 = 1 := rfl
theorem dir_zero : dir 0 = 0 := rfl

theorem slash_dir : slash dir = gamma 2 := by
  simp [dir,slash,Minkowski.lower,Minkowski.metric_mul_metric,apply_ite Complex.ofReal]

def slide (v : Vec) (z : ℝ) := v + z • dir

theorem slide_zero (v : Vec) : slide v 0 = v := by simp [slide]

theorem slide_add (v : Vec) (a b : ℝ) : slide v (a+b) = slide (slide v a) b := by
  simp [slide,add_smul,add_assoc]

theorem slide_shift (v p : Vec) (z : ℝ) : slide v z + p = slide (v+p) z := by
  rw [slide,slide,add_right_comm]

theorem rotate_slide (v : Vec) (z : ℝ) :
    rotate (slide v z) = rotate v + cv (z • dir) := by
  rw [slide,rotate,cv_add,Matrix.mulVec_add,rotate]
  congr 1
  funext i
  by_cases h : i = 0
  · subst i
    simp [RealForm.plane,Matrix.mulVec_diagonal,cv,dir_zero]
  · simp [RealForm.plane,Matrix.mulVec_diagonal,h]

theorem slash_add_complex (p q : CVec) : slashC (p+q) = slashC p + slashC q := by
  simp only [slashC,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_smul]

theorem slash_slide (v : Vec) (z : ℝ) :
    slashC (rotate (slide v z)) = slashC (rotate v) + z • gamma 2 := by
  rw [rotate_slide,slash_add_complex,slashC_cv,slash_smul,slash_dir]
  congr 1

theorem companion_slide (P : Params) (f : Fields) (v : Vec) (z : ℝ) :
    inverse P f (slide v z) = inverse P f v + z • (I • gamma 2) := by
  simp only [inverse,companion,slash_slide,smul_add,add_assoc]
  rw [smul_comm z]

theorem continuity_rotate : Continuous rotate := by
  have hx : Continuous (fun v : Vec => cv v) :=
    continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
  exact continuous_const.matrix_mulVec hx

theorem continuity_line (hp : Regulated P) (f : Fields) :
    Continuous (fun v => prop P 0 f (rotate v)) := by
  have hd : Continuous (fun k => denC ((flavors P).mass f) 0 k) :=
    (differentiable_dotC.continuous.add continuous_const).sub continuous_const
  have hs : Continuous slashC := (show Differentiable ℂ slashC from
    fun _ => differentiableAt_slashC differentiableAt_id).continuous
  unfold prop
  exact (show Continuous (fun _ : Vec => (1/I:ℂ)) from continuous_const).smul (((hd.comp continuity_rotate).inv₀
    (fun v => rotate_ne (mass_positive hp f) v)).smul
    (continuous_const.sub (hs.comp continuity_rotate)))

end
end QED.PowerCounting.Polarization
end
