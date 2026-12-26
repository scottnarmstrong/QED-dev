/-
Released under Apache 2.0.
Portions adapted from QED/ChainProof/SetALinkIntVRot.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.FourLoop.PowerCounting.FlowContour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear combinations on a common tilted contour
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
variable {L : ℕ}
namespace Rotates
variable {f g : Loops L → ℂ} {s : ℝ}
open QED.TwoLoop.ClassIntegrable QED.TwoLoop.ClassLimit

theorem regular (h : Rotates s f) : jointEnergyFirstIntegrable L f := h.1

theorem zero (s : ℝ) : Rotates (L:=L) s (fun _ => 0) := by
  refine ⟨⟨fun _ => integrable_zero _ _ _, ?_⟩,fun _ => 0,fun _ => rfl,
    fun _ _ _ _ => differentiableAt_const _,integrable_zero _ _ _,?_⟩
  · simp
  · simp [jointEnergyFirstIntegral]

theorem congr (h : Rotates s f) (he : ∀ x, g x = f x) : Rotates s g := (funext he).symm ▸ h

theorem scale (c : ℂ) (h : Rotates s f) : Rotates s fun x => c * f x := by
  obtain ⟨hi,F,hF,hR,hI,hv⟩ := h
  refine ⟨jointEnergyFirstIntegrable_const_mul _ hi,fun z => c * F z,
    fun x => by simp only [hF],fun v τ z hz => (hR v τ z hz).const_mul _,hI.const_mul c,?_⟩
  rw [jointEnergyFirstIntegral_const_mul,hv,integral_const_mul,mul_left_comm]

theorem add (h : Rotates s f) (k : Rotates s g) : Rotates s fun x => f x + g x := by
  obtain ⟨hi,F,hF,hR,hI,hv⟩ := h
  obtain ⟨hj,G,hG,hS,hJ,hw⟩ := k
  refine ⟨jointEnergyFirstIntegrable_add hi hj,fun z => F z + G z,
    fun x => by simp only [hF,hG],fun v τ z hz => (hR v τ z hz).add (hS v τ z hz),
    hI.add hJ,?_⟩
  rw [jointEnergyFirstIntegral_add hi hj,hv,hw,integral_add hI hJ,mul_add]

theorem sum {ι : Type*} (I : Finset ι) (f : ι → Loops L → ℂ)
    (hi : ∀ i ∈ I, Rotates s (f i)) : Rotates s fun x => ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero (L:=L) s
  | @insert a I h ih =>
    simp only [Finset.forall_mem_insert] at hi
    exact (hi.1.add (ih hi.2)).congr fun _ => Finset.sum_insert h

end Rotates

end
end QED.PowerCounting
end
