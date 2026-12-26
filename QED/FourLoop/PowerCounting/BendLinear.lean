/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendPassage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear operations on dominated contour formulas
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

open QED.TwoLoop.ClassIntegrable QED.TwoLoop.ClassLimit

namespace Passage
variable {f G u H : Family L}

theorem scale (c : ℂ) (h : Passage f G) :
    Passage (fun ε x => c * f ε x) (fun ε x => c * G ε x) := by
  obtain ⟨g,hg,hm⟩ := h.bounded
  refine ⟨⟨_,hg.const_mul ‖c‖,fun ε hε x => ?_⟩,fun ε hε => continuous_const.mul (h.continuous _ hε),
    fun x => (h.approaches x).const_mul _,?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hm ε hε x) (norm_nonneg _)
  · intro ε hε
    obtain ⟨hi,he⟩ := h.real ε hε
    exact ⟨jointEnergyFirstIntegrable_const_mul _ hi,by
      rw [jointEnergyFirstIntegral_const_mul,he,integral_const_mul,mul_left_comm]⟩

theorem add (h : Passage f G) (k : Passage u H) :
    Passage (fun ε x => f ε x + u ε x) (fun ε x => G ε x + H ε x) := by
  obtain ⟨g,hg,hm⟩ := h.bounded
  obtain ⟨w,hw,hn⟩ := k.bounded
  refine ⟨⟨_,hg.add hw,fun ε hε x => (norm_add_le _ _).trans
    (add_le_add (hm ε hε x) (hn ε hε x))⟩,fun ε hε =>
      (h.continuous _ hε).add (k.continuous _ hε),fun x => (h.approaches x).add (k.approaches x),?_⟩
  intro ε hε
  obtain ⟨hi,he⟩ := h.real ε hε
  obtain ⟨hj,hf⟩ := k.real ε hε
  exact ⟨jointEnergyFirstIntegrable_add hi hj,by
    rw [jointEnergyFirstIntegral_add hi hj,he,hf,
      integral_add (h.integrable hε.le) (k.integrable hε.le),mul_add]⟩

theorem sum {ι : Type*} (I : Finset ι) (f G : ι → Family L)
    (hi : ∀ i ∈ I, Passage (f i) (G i)) :
    Passage (fun ε x => ∑ i ∈ I, f i ε x) (fun ε x => ∑ i ∈ I, G i ε x) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero (L:=L)
  | @insert a I h ih =>
    simp only [Finset.forall_mem_insert] at hi
    exact (hi.1.add (ih hi.2)).congr (fun _ _ _ => Finset.sum_insert h)
      (fun _ _ _ => Finset.sum_insert h)

end Passage

end
end QED.PowerCounting
end
