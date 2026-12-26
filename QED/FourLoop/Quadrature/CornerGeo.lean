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
# Geometric expansions with explicit signed remainder
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

theorem geometric (a b t : ℤ) (m : ℕ) (x : ℝ) :
    ((t:ℝ)-(a+b*x))*ev (geo a b t m) x = (t:ℝ)^m - ((a:ℝ)+b*x)^m := by
  induction m with
  | zero => simp [geo,ev]
  | succ m ih =>
    rw [geo,ev_plus,ev_times,pow_succ,pow_succ]
    simp only [ev,Int.cast_pow]
    linarith only [congrArg (((a:ℝ)+b*x) * ·) ih]

theorem geo_length (a b t : ℤ) (m : ℕ) : (geo a b t m).length ≤ m+1 := by
  have h (p q : List ℤ) : (plus p q).length = max p.length q.length := by
    induction p generalizing q with
    | nil => simp [plus]
    | cons a p ih =>
      cases q with
      | nil => simp [plus]
      | cons b q => simp only [plus,List.length_cons,ih]; omega
  induction m with
  | zero => simp [geo]
  | succ m ih =>
    rw [geo]
    simp only [times,h,List.length_cons,List.length_nil,List.length_map]
    omega

theorem geometric_error (a b t : ℤ) (m : ℕ) (x c : ℝ)
    (ht : 0 < (t:ℝ)) (hx : 1 ≤ (t:ℝ) - (a+b*x))
    (hc : |(a:ℝ)+b*x| ≤ c) :
    |1/((t:ℝ)-(a+b*x))-ev (geo a b t m) x / (t:ℝ)^m| ≤
      (c/(t:ℝ))^m / ((t:ℝ)-(a+b*x)) := by
  have hp : 0 < (t:ℝ)-(a+b*x) := lt_of_lt_of_le zero_lt_one hx
  rw [div_sub_div _ _ hp.ne' (pow_pos ht m).ne',one_mul,
    geometric,sub_sub_cancel,abs_div,abs_pow,abs_mul,abs_of_pos hp,abs_of_pos (pow_pos ht m),
    div_pow,div_div]
  rw [mul_comm ((t:ℝ)^m)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc _) (by positivity)

end
end QFT.Corner
end
