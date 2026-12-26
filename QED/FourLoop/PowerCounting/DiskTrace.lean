/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskFunctions
public import QED.FourLoop.PowerCounting.BendRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integral expression for the shell derivative and the counterterm candidates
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
open Matrix QED.ChainProof.SetANestedAt
variable {k : ℕ} {s a c b : ℝ}
open QED.GradedProof QED.GradedProof.GEx2
open QED.Dirac QED.OneLoop
variable {m r : ℝ}

namespace Varies
variable {f h : ℝ → ℂ} {d e : ℂ}

theorem mul (hf : Varies f d) (hh : Varies h e) :
    Varies (fun t => f t * h t) (d * h 0 + f 0 * e) :=
  ⟨hf.analytic.mul hh.analytic,hf.slope.mul hh.slope⟩

theorem right (c : ℂ) (hf : Varies f d) :
    Varies (fun t => f t * c) (d*c) := by simpa using hf.mul (const c)

theorem div (c : ℂ) (hf : Varies f d) :
    Varies (fun t => f t / c) (d/c) := by simpa only [div_eq_mul_inv] using hf.right c⁻¹

theorem time (m : ℝ) : Varies (fun t => ((t-m:ℝ):ℂ)) 1 := by
  refine ⟨(EntireLift.analytic ⟨fun z => z-m,differentiable_id.sub_const _,fun _ => by simp⟩ 0),?_⟩
  simpa using ((hasDerivAt_id' (0:ℝ)).sub_const m).ofReal_comp

variable {X : ℝ → M4} {Y : M4}

theorem tr (h : ∀ i j, Varies (fun t => X t i j) (Y i j)) :
    Varies (fun t => trace (X t)) (trace Y) :=
  sum Finset.univ (fun i t => X t i i) (fun i => Y i i) (fun i _ => h i i)

theorem left_tr (A : M4) (h : ∀ i j, Varies (fun t => X t i j) (Y i j)) :
    Varies (fun t => trace (A * X t)) (trace (A * Y)) := by
  apply tr
  intro i j
  simp only [Matrix.mul_apply]
  exact sum _ _ _ (fun k _ => scale _ (h _ _))

theorem translate_back {m : ℝ} (h : Varies (fun t => f (t-m)) d) :
    AnalyticAt ℝ f (-m) ∧ HasDerivAt f d (-m) := by
  obtain ⟨ha,hd⟩ := h
  have he : (fun t : ℝ => t + m) (-m) = 0 := by simp
  rw [← he] at ha hd
  have hg : AnalyticAt ℝ (fun t : ℝ => t + m) (-m) := analyticAt_id.add analyticAt_const
  exact ⟨by simpa [Function.comp_def] using ha.comp (f:=fun t : ℝ => t + m) hg,
    by simpa [Function.comp_def] using hd.scomp (-m) ((hasDerivAt_id' (-m)).add_const m)⟩

end Varies

def shellPath (m t : ℝ) := axis (-(t-m)^2)

theorem curve_shell (m : ℝ) : Curve (shellPath m) := by
  let U (z : ℂ) : CVec := ![(1+(z-m)^2)/2,(1-(z-m)^2)/2,0,0]
  refine ⟨U,?_,?_⟩
  · apply differentiable_pi.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [U,Matrix.cons_val_zero]
      fun_prop
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp only [U,Matrix.cons_val_succ,Matrix.cons_val_zero]
        fun_prop
      · exact differentiable_const _
  · intro t
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [U,shellPath,axis,cv]
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp [U,shellPath,axis,cv,sub_eq_add_neg]
      · refine Fin.cases ?_ (fun l => ?_) k
        · simp [U,shellPath,axis,cv]
        · rw [Subsingleton.elim l 0]
          simp [U,shellPath,axis,cv]

def massSlope (m : ℝ) (F : Vec → M4) (H : M4) :=
  trace (slash ray * H) / 4 * ((-m:ℝ):ℂ) + coeffA F (-m^2) + trace H / (4*m) * m

theorem mass_derivative {F : Vec → M4} {H : M4}
    (h : ∀ i j, Varies (fun t => F (shellPath m t) i j) (H i j)) :
    AnalyticAt ℝ (scalar m F) (-m) ∧ HasDerivAt (scalar m F) (massSlope m F H) (-m) := by
  apply Varies.translate_back
  have ha := (Varies.left_tr (X:=fun t => F (shellPath m t)) (slash ray) h).div 4
  have hb := (Varies.tr (X:=fun t => F (shellPath m t)) h).div (4*m)
  simpa only [massSlope,coeffA,scalar,shellFun,coeffB,shellPath,zero_sub,neg_sq,mul_one] using
    (ha.mul (Varies.time m)).add (hb.right m)

end
end QED.PowerCounting
end
