/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerSums
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The smooth product resolvent on all four rectangles
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open Finset

def four (a b : Panels) (F : ℝ → ℝ) (z : ℝ × ℝ) :=
  a.low.eval z.1 * b.low.eval z.2 * (z.1 * F (z.1*z.2)) +
  a.low.eval z.1 * b.high.eval z.2 * (z.1 * F (z.1*(2-z.2))) +
  a.high.eval z.1 * b.low.eval z.2 * ((2-z.1) * F ((2-z.1)*z.2)) +
  a.high.eval z.1 * b.high.eval z.2 * ((2-z.1) * F ((2-z.1)*(2-z.2)))

theorem prod_row (a b : Panels) (j : ℕ) (z : ℝ × ℝ) :
    four a b (·^j) z = moment a (j+1) z.1 * moment b j z.2 := by
  simp only [four,moment,pow_succ,mul_pow]
  ring

theorem all_integral {a b : Panels} (ha : a.fits) (hb : b.fits)
    {p : List ℤ} (hp : p.length ≤ 160) :
    Has square (four a b (ev p)) ((productRow a b p:ℝ)/U^2) := by
  have h : Has square (fun z => ∑ j ∈ range p.length, (coeff p j:ℝ)*four a b (·^j) z)
      ((productRow a b p:ℝ)/U^2) := by
    apply accumulated (fun j z => (coeff p j:ℝ)*four a b (·^j) z)
    intro j hj
    have := mem_range.mp hj
    have h₁ := (full_moment ha (j:=j+1) (by omega)).prod (full_moment hb (j:=j) (by omega))
    refine (h₁.mul (coeff p j)).eq (fun z => ?_) ?_
    · rw [prod_row]
    · push_cast
      ring
  refine h.eq (fun z => ?_) rfl
  simp only [four,ev_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold coeff
  ring

end
end QFT.Corner
end
