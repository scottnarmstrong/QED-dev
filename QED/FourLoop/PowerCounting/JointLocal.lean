/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.JointLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common complex neighborhood for an external momentum integral
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Joint
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
variable {r : ℕ}

def LocalLift (f : Data r → Loops L → ℂ) :=
  ∃ G : Plane r → Loops L → ℂ, Domination G ∧ ∀ᶠ t in 𝓝 0, G (into t) = f t

namespace LocalLift
variable {f h : Data r → Loops L → ℂ}

theorem near (hf : LocalLift f) (he : ∀ᶠ t in 𝓝 0, ∀ x, h t x = f t x) : LocalLift h := by
  obtain ⟨G,hG,hF⟩ := hf
  refine ⟨G,hG,?_⟩
  filter_upwards [hF,he] with t ht hh
  exact ht.trans (funext hh).symm

theorem congr (hf : LocalLift f) (he : ∀ t x, h t x = f t x) : LocalLift h :=
  hf.near (.of_forall he)

theorem zero : LocalLift (L:=L) (r:=r) (fun _ _ => 0) := by
  refine ⟨fun _ _ => 0,⟨fun _ => 0,integrable_zero _ _ _,Eventually.of_forall fun _ =>
    ⟨continuous_const,fun _ => ⟨differentiableAt_const _,by simp⟩⟩⟩,Eventually.of_forall fun _ => rfl⟩

theorem add (hf : LocalLift f) (hh : LocalLift h) :
    LocalLift (fun t x => f t x + h t x) := by
  obtain ⟨F,⟨a,ha,hF⟩,he⟩ := hf
  obtain ⟨H,⟨b,hb,hH⟩,hh⟩ := hh
  refine ⟨fun w x => F w x + H w x,⟨a+b,ha.add hb,?_⟩,?_⟩
  swap
  · filter_upwards [he,hh] with t ht ht'
    simp only [ht,ht']
  filter_upwards [hF,hH] with z hu hv
  exact ⟨hu.1.add hv.1,fun x => ⟨((hu.2 x).1.add (hv.2 x).1),
    (norm_add_le _ _).trans (add_le_add (hu.2 x).2 (hv.2 x).2)⟩⟩

theorem mul {u : Data r → ℂ} (hu : Lift u) (hf : LocalLift f) :
    LocalLift (fun t x => u t * f t x) := by
  obtain ⟨U,hd,hu⟩ := hu
  obtain ⟨F,⟨a,ha,hF⟩,he⟩ := hf
  refine ⟨fun w x => U w * F w x,⟨_,ha.const_mul (‖U 0‖+1),?_⟩,?_⟩
  swap
  · filter_upwards [he] with t ht
    simp only [hu,ht]
  have hh : ∀ᶠ z in 𝓝 (0:Plane r), ‖U z‖ < ‖U 0‖+1 :=
    hd.continuous.norm.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [hF,hh] with z hv ht
  refine ⟨continuous_const.mul hv.1,fun x => ⟨(hd z).mul (hv.2 x).1,?_⟩⟩
  rw [norm_mul]
  exact mul_le_mul ht.le (hv.2 x).2 (norm_nonneg _) (by positivity)

theorem scale (c : ℂ) (hf : LocalLift f) :
    LocalLift (fun t x => c * f t x) := mul (.const c) hf

theorem sum {ι : Type*} (I : Finset ι) (f : ι → Data r → Loops L → ℂ)
    (h : ∀ i ∈ I, LocalLift (f i)) :
    LocalLift (fun t x => ∑ i ∈ I, f i t x) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero (L:=L) (r:=r)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    exact (h.1.add (ih h.2)).congr (fun _ _ => Finset.sum_insert hi)

theorem differentiable (hf : LocalLift f) :
    DifferentiableAt ℝ (fun t => ∫ x, f t x) 0 := by
  obtain ⟨G,hg,he⟩ := hf
  have hd := hg.hasFDeriv.differentiableAt.restrictScalars ℝ
  rw [← into_zero] at hd
  apply (hd.comp 0 (into_diff 0)).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  simp only [Function.comp_apply,ht]

end LocalLift

end
end QED.PowerCounting.Joint
end
