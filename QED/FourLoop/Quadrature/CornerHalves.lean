/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerGate
public import QED.FourLoop.Quadrature.CornerMeas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split each coordinate at one half
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def half (b : Bool) : Set ℝ := if b then Ioo (1/2) 1 else Ioo 0 (1/2)

theorem half_meas (b : Bool) : MeasurableSet (half b) := by
  cases b <;> exact measurableSet_Ioo

theorem in_J (b : Bool) : half b ⊆ J := by
  cases b
  · exact Ioo_subset_Ioo_right (by norm_num)
  · exact Ioo_subset_Ioo_left (by norm_num)

theorem sameHalf (b : Bool) {f g : ℝ → ℝ}
    (he : ∀ t ∈ J, f (chart b t) / 2 = g t)
    (hg : Integrable g μ) : Same J ((half b).indicator f) g := by
  suffices Same (half b) f g from this.gate (half_meas b) (in_J b)
  cases b with
  | false =>
    have hd : ∀ z ∈ J, HasDerivWithinAt (fun u : ℝ => u/2) (1/2) J z := by
      intro z _
      exact ((hasDerivAt_id' z).div_const _).hasDerivWithinAt
    have hi : InjOn (fun z : ℝ => z/2) J := by intro z _ u _ h;dsimp at h;linarith
    have hs : (fun z : ℝ => z/2) '' J = Ioo 0 (1/2) := by
      ext z
      constructor
      · rintro ⟨u,hu,rfl⟩
        constructor <;> linarith [hu.1,hu.2]
      · intro hz
        exact ⟨2*z,by constructor <;> linarith [hz.1,hz.2],by ring⟩
    apply reparam hd hi hs _ hg
    intro t ht
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2),← he t ht,show chart false t = t/2 by rfl]
    ring
  | true =>
    have hd : ∀ z ∈ J, HasDerivWithinAt (fun u : ℝ => 1-u/2) (-(1/2)) J z := by
      intro z _
      exact (((hasDerivAt_id' z).div_const _).const_sub _).hasDerivWithinAt
    have hi : InjOn (fun z : ℝ => 1-z/2) J := by intro z _ u _ h;dsimp at h;linarith
    have hs : (fun z : ℝ => 1-z/2) '' J = Ioo (1/2) 1 := by
      ext z
      constructor
      · rintro ⟨u,hu,rfl⟩
        constructor <;> linarith [hu.1,hu.2]
      · intro hz
        exact ⟨2*(1-z),by constructor <;> linarith [hz.1,hz.2],by ring⟩
    apply reparam hd hi hs _ hg
    intro t ht
    rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2),← he t ht,show chart true t = 1-t/2 by rfl]
    ring

end
end QFT.Corner
end
