/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameReal
public import QED.ChainProof.SetECtProjParam
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuing through a rational identity without choosing a path past the poles
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Frame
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
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}

/-- The restriction to real arguments and the value at i of the same quotient of entire functions.
Zeros of the denominator away from those sets are allowed. -/
def Continues (f : ℝ → ℂ) (a : ℂ) :=
  ∃ U V : ℂ → ℂ, Differentiable ℂ U ∧ Differentiable ℂ V ∧
    (∀ t : ℝ, U t = f t * V t ∧ V t ≠ 0) ∧ U I = a * V I ∧ V I ≠ 0

namespace Continues

variable {a b : ℂ} {f g : ℝ → ℂ}

theorem unique (hf : Continues f a) (hg : Continues g b) (h : ∀ t, f t = g t) : a = b := by
  obtain ⟨u,v,hu,hv,hf,hu',hv'⟩ := hf
  obtain ⟨w,y,hw,hy,hg,hw',hy'⟩ := hg
  have e : u I * y I = w I * v I := QED.ChainProof.SetECtProj.eq_of_real_axis
    (hu.mul hy) (hw.mul hv) (fun t => by
      simp only [Pi.mul_apply]
      rw [(hf t).1,(hg t).1,h]
      ring) I
  apply mul_right_cancel₀ (mul_ne_zero hv' hy')
  rw [← mul_assoc,← hu',e,hw']
  ring

theorem entire {u : ℂ → ℂ} (h : Differentiable ℂ u) (he : ∀ t : ℝ, u t = f t)
    (hi : u I = a) : Continues f a :=
  ⟨u,fun _ => 1,h,differentiable_const _,fun t => ⟨by rw [he,mul_one],one_ne_zero⟩,
    by rw [hi,mul_one],one_ne_zero⟩

theorem const (a : ℂ) : Continues (fun _ => a) a := entire (differentiable_const a) (fun _ => rfl) rfl

theorem add (hf : Continues f a) (hg : Continues g b) :
    Continues (fun t => f t + g t) (a+b) := by
  obtain ⟨u,v,hu,hv,hf,hu',hv'⟩ := hf
  obtain ⟨w,y,hw,hy,hg,hw',hy'⟩ := hg
  refine ⟨_,_,(hu.fun_mul hy).fun_add (hw.fun_mul hv),hv.fun_mul hy,fun t =>
    ⟨?_,mul_ne_zero (hf t).2 (hg t).2⟩,?_,mul_ne_zero hv' hy'⟩
  · rw [(hf t).1,(hg t).1]
    ring
  · rw [hu',hw']
    ring

theorem mul (hf : Continues f a) (hg : Continues g b) :
    Continues (fun t => f t * g t) (a*b) := by
  obtain ⟨u,v,hu,hv,hf,hu',hv'⟩ := hf
  obtain ⟨w,y,hw,hy,hg,hw',hy'⟩ := hg
  refine ⟨_,_,hu.fun_mul hw,hv.fun_mul hy,fun t =>
    ⟨?_,mul_ne_zero (hf t).2 (hg t).2⟩,?_,mul_ne_zero hv' hy'⟩
  · rw [(hf t).1,(hg t).1]
    ring
  · rw [hu',hw']
    ring

theorem inv (hf : Continues f a) (h : ∀ t, f t ≠ 0) (ha : a ≠ 0) :
    Continues (fun t => (f t)⁻¹) a⁻¹ := by
  obtain ⟨u,v,hu,hv,hf,hu',hv'⟩ := hf
  refine ⟨v,u,hv,hu,fun t => ⟨?_,?_⟩,?_,?_⟩
  · rw [(hf t).1,inv_mul_cancel_left₀ (h t)]
  · rw [(hf t).1]
    exact mul_ne_zero (h t) (hf t).2
  · rw [hu',inv_mul_cancel_left₀ ha]
  · exact hu'.symm ▸ mul_ne_zero ha hv'

variable {ι : Type} (s : Finset ι) {u : ι → ℝ → ℂ} {v : ι → ℂ}

theorem sum (h : ∀ i ∈ s, Continues (u i) (v i)) :
    Continues (fun t => ∑ i ∈ s, u i t) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem prod (h : ∀ i ∈ s, Continues (u i) (v i)) :
    Continues (fun t => ∏ i ∈ s, u i t) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

end Continues

end
end QED.PowerCounting.Frame
end
