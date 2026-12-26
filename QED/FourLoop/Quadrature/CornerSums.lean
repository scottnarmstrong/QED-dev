/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerNumbers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational finite sums and shifted moments of both panels
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open Finset

theorem bin_real {j i : ℕ} (hi : i ∈ range (j+1)) : (bin j i:ℝ) = j.choose i := by
  have hv := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [bin,Int.cast_natCast,Nat.choose_eq_factorial_div_factorial hv]

theorem acc_sum (f : ℕ → ℤ) (n : ℕ) :
    (acc f n:ℝ) = ∑ i ∈ range n, (f i:ℝ) := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc,Int.cast_add,ih,sum_range_succ]

theorem accumulated {α : Type} [MeasurableSpace α] {ν : Measure α}
    (F : ℕ → α → ℝ) {f : ℕ → ℤ} {n : ℕ} {d : ℝ}
    (h : ∀ i ∈ range n, Has ν (F i) ((f i:ℝ) / d)) :
    Has ν (fun z => ∑ i ∈ range n, F i z) ((acc f n:ℝ) / d) := by
  rw [acc_sum,sum_div]
  exact Has.sum _ h

theorem series_moment {α : Type} [MeasurableSpace α] {ν : Measure α}
    (F : ℕ → α → ℝ) {f : ℕ → ℤ} {p : List ℤ} {d : ℝ}
    (h : ∀ i ∈ range p.length, Has ν (F i) ((f i:ℝ) / d)) :
    Has ν (fun z => ∑ i ∈ range p.length, (coeff p i:ℝ)*F i z)
      ((acc (fun i => coeff p i*f i) p.length:ℝ) / d) := by
  apply accumulated (fun i z => (coeff p i:ℝ)*F i z)
  intro i hi
  exact ((h i hi).mul (coeff p i)).eq (fun _ => rfl) (by push_cast;ring)

def moment (a : Panels) (j : ℕ) (z : ℝ) :=
  z^j * a.low.eval z + (2-z)^j * a.high.eval z

theorem shifted {p : Poly} (hp : Fits p) {j : ℕ} (hj : j ≤ 160) :
    Has μ (fun z => (2-z)^j * p.eval z) ((shift p j:ℝ) / U) := by
  let F := fun (i : ℕ) (z : ℝ) => (bin j i:ℝ)*(-1)^i*2^(j-i)*(z^i * p.eval z)
  have h : Has μ (fun z => ∑ i ∈ range (j+1), F i z) ((shift p j:ℝ) / U) := by
    apply accumulated F
    intro i hi
    have hi' := mem_range.mp hi
    refine ((plain hp (j:=i) (by omega)).mul ((bin j i:ℝ)*(-1)^i*2^(j-i))).eq
      (fun _ => rfl) ?_
    push_cast
    ring
  refine h.eq (fun z => ?_) rfl
  rw [show 2-z = -z+2 by ring,add_pow,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  unfold F
  rw [show -z=(-1)*z by ring,mul_pow,bin_real hi]
  ring

theorem full_moment {p : Panels} (hp : p.fits) {j : ℕ} (hj : j ≤ 160) :
    Has μ (moment p j) ((big p j:ℝ) / U) := by
  rw [big,Int.cast_add,add_div]
  exact (plain hp.1 hj).add (shifted hp.2 hj)

end
end QFT.Corner
end
