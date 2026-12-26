/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerMoment
public import QED.FourLoop.Quadrature.CornerRates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pass uniform weighted errors through a product kernel
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

theorem Controls.size {a : Poly} {f : ℝ → ℝ} (h : Controls a f)
    {z : ℝ} (hz : z ∈ J) : |f z| ≤ 17*W z := by
  obtain ⟨ha,hb⟩ := h _ hz
  have hw := Wpos z
  unfold fee at hb
  linarith [abs_sub_abs_le_abs_sub (f z) (a.eval z),
    le_abs_self (|f z|-|a.eval z|)]

theorem two_factors {a b : Poly} {f g : ℝ → ℝ} {x y : ℝ} (ha : Controls a f)
    (hb : Controls b g) (hx : x ∈ J) (hy : y ∈ J) :
    |f x * g y - a.eval x * b.eval y| ≤ 33 * fee * (W x * W y) := by
  have hp := Wpos x
  have hq := Wpos y
  have hf : 0 < fee := by norm_num [fee]
  rw [show f x * g y - a.eval x * b.eval y =
    (f x-a.eval x)*g y + a.eval x*(g y-b.eval y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (ha x hx).2 (hb.size hy) (abs_nonneg _) (by positivity))
    (mul_le_mul (ha x hx).1 (hb y hy).2 (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem kernel_cost {a b : Poly} {f g : ℝ → ℝ} {x y k q d : ℝ}
    (ha : Controls a f) (hb : Controls b g) (hx : x ∈ J) (hy : y ∈ J)
    (hk : |k| ≤ 1/2 ∧ |k - q| ≤ d) :
    |f x * g y * k - a.eval x * b.eval y * q| ≤
      (33*fee/2 + 256*d) * (W x * W y) := by
  have hp := Wpos x
  have hq := Wpos y
  have hf : 0 < fee := by norm_num [fee]
  rw [show f x * g y * k - a.eval x * b.eval y * q =
      (f x * g y - a.eval x * b.eval y)*k + a.eval x * b.eval y * (k-q) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (a.eval x * _),abs_mul]
  have hc := mul_le_mul (ha x hx).1 (hb y hy).1 (abs_nonneg _) (by positivity)
  refine (add_le_add (mul_le_mul (two_factors ha hb hx hy) hk.1 (abs_nonneg _) (by positivity))
    (mul_le_mul hc hk.2 (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem kernel_magnitude {a b : Poly} {f g : ℝ → ℝ} {x y k : ℝ}
    (ha : Controls a f) (hb : Controls b g) (hx : x ∈ J) (hy : y ∈ J)
    (hk : |k| ≤ 1/2) : |f x * g y * k| ≤ (289/2) * (W x * W y) := by
  have hp := Wpos x
  have hq := Wpos y
  rw [abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul (ha.size hx) (hb.size hy)
    (abs_nonneg _) (by positivity)) hk (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem prod_mem {x t : ℝ} (hx : x ∈ J) (ht : t ∈ J) : x*t ∈ J :=
  ⟨mul_pos hx.1 ht.1,(mul_lt_of_lt_one_right hx.1 ht.2).trans hx.2⟩

theorem corner_weight {x t : ℝ} (hx : x ∈ J) (ht : t ∈ J) :
    W x * W (x*t) ≤ W x^2 * W t := by
  unfold W
  rw [log_mul hx.1.ne' ht.1.ne',sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [abs_add_le (log x) (log t),mul_nonneg (abs_nonneg (log x)) (abs_nonneg (log t))]

end
end QFT.Corner
end
