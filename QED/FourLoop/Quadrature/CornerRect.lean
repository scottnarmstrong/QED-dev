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
# The three rectangles away from the singular corner
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open Finset

def three (a b : Panels) (F : ℝ → ℝ) (z : ℝ × ℝ) :=
  a.low.eval z.1 * b.high.eval z.2 * F (z.1 + (2-z.2)) +
  a.high.eval z.1 * b.low.eval z.2 * F ((2-z.1) + z.2) +
  a.high.eval z.1 * b.high.eval z.2 * F ((2-z.1) + (2-z.2))

def row (a b : Panels) (j i : ℕ) (z : ℝ × ℝ) :=
  (bin j i:ℝ) * (moment a i z.1 * moment b (j-i) z.2 -
    (z.1^i * a.low.eval z.1) * (z.2^(j-i)*b.low.eval z.2))

theorem row_sum (a b : Panels) (j : ℕ) (z : ℝ × ℝ) :
    three a b (·^j) z = ∑ i ∈ range (j+1), row a b j i z := by
  simp only [three,add_pow,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [row,bin_real hi]
  unfold moment
  ring

theorem row_integral {a b : Panels} (ha : a.fits) (hb : b.fits)
    {j : ℕ} (hj : j ≤ 160) :
    Has square (three a b (·^j)) ((outside a b j:ℝ)/U^2) := by
  rw [show three a b (·^j) = fun z => ∑ i ∈ range (j+1), row a b j i z from
    funext (row_sum a b j)]
  apply accumulated (row a b j)
  intro i hi
  have hk := mem_range.mp hi
  have hi' : i ≤ 160 := by omega
  have hj' : j-i ≤ 160 := by omega
  have h := (full_moment ha hi').prod (full_moment hb hj')
  have l := (plain ha.1 hi').prod (plain hb.1 hj')
  refine ((h.sub l).mul (bin j i)).eq (fun _ => rfl) ?_
  push_cast
  ring

theorem rect_integral {a b : Panels} (ha : a.fits) (hb : b.fits)
    {p : List ℤ} (hp : p.length ≤ 160) :
    Has square (three a b (ev p)) ((rect a b p:ℝ)/U^2) := by
  refine (series_moment (fun j => three a b (·^j)) (d:=(U:ℝ)^2)
    (f:=outside a b) (p:=p) ?_).eq (fun z => ?_) rfl
  · intro i hi
    have := mem_range.mp hi
    exact row_integral ha hb (by omega)
  · simp only [three,ev_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold coeff
    ring

end
end QFT.Corner
end
