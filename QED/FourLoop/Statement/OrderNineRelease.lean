/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.OrderNineWindows
public import QED.FourLoop.Quadrature.ErrorBudget

/-!
# A sufficient certificate for the final interval theorem

The physical comparison and the numerical enclosures are premises.
This module cannot determine the coefficient without that comparison.
-/

@[expose] public section
open QFT
namespace QED.OrderNine

def Enclosed (l u width : ℚ) : Prop :=
  u-l ≤ width ∧ (∃! A, Target A) ∧
    ∀ A, Target A → (l:ℝ) ≤ A ∧ A ≤ (u:ℝ)

theorem from_solution {E : ℝ} {out : Ball} {width : ℚ} (phys : Target E)
    (num : out.Covers E) (tight : 2 * out.rad ≤ width) :
    Enclosed (out.mid-out.rad) (out.mid+out.rad) width := by
  refine ⟨by linarith,⟨E,phys,fun _ h => unique h phys⟩,?_⟩
  intro A hA
  rw [unique hA phys]
  exact Ball.covers_iff.mp num

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A master index is shared by every row in which it occurs. -/
theorem release {value : ι → ℝ} {w : κ → ι → ℚ} {b : ι → Ball}
    {out : Ball} {width : ℚ}
    (phys : Target (∑ k, Ball.eval (w k) value))
    (num : ∀ i, (b i).Covers (value i))
    (cost : (Ball.combine (Ball.collect w) b).accepts out = true)
    (tight : 2 * out.rad ≤ width) :
    Enclosed (out.mid-out.rad) (out.mid+out.rad) width := by
  rw [Ball.collect_eq] at phys
  exact from_solution phys (Ball.sound (Ball.combine_sound _ num) cost) tight

/-- If existence is known by another route, one finite window now suffices. -/
theorem from_single {out : Ball} {width : ℚ} (ex : ∃ A, Target A)
    (estimate : Window out.mid out.rad) (tight : 2 * out.rad ≤ width) :
    Enclosed (out.mid-out.rad) (out.mid+out.rad) width := by
  obtain ⟨A,hA⟩ := ex
  refine from_solution hA ?_ tight
  have h := overlap hA estimate
  simpa only [Real.dist_eq,zero_add,Ball.Covers] using h

end QED.OrderNine
end
