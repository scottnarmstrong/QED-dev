/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxesCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Relative coordinates for the four coefficient limits
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Axes
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
open Difference (Range)
open Nodes (Step approx triple coeff left right center)
variable {D E F G : Track} {f g : Point → ℝ} {l r h : ℝ}

theorem up_eq (hb : 0 < B) (y l r T : ℝ) :
    coeff B y (l*B) (r*y) T = (y/B)/((r*(y/B)-l)*(T/B-l)) := by
  rw [coeff,← div_div_div_cancel_right₀ (mul_pos hb hb).ne' (B*y),mul_div_mul_comm,
    mul_div_mul_comm,div_self hb.ne',one_mul,sub_div,sub_div,mul_div_cancel_right₀ _ hb.ne',
    mul_div_assoc]

theorem down_eq (ha : 0 < A) (hy : 0 < y) (l r T : ℝ) :
    coeff A y (l*A) (r*y) T / A = 1 / ((r-l*(A/y))*(T-l*A)) := by
  rw [coeff,div_right_comm,mul_div_cancel_left₀ _ ha.ne',
    ← div_div_div_cancel_right₀ hy.ne' y,div_self hy.ne',← div_mul_eq_mul_div,
    sub_div,mul_div_cancel_right₀ _ hy.ne',mul_div_assoc]

theorem ratios : Tendsto (fun z : Point => z.1/z.2) axes (𝓝 0) :=
  small_tends.div_atTop large_tends

def atHigh (l r : ℝ) := 1 / ((r-l)*(0-l))

theorem upper_upper (ht : 4 ≤ T) (hl : 1 ≤ l) (hn : r ≠ l) :
    Tested T (fun z => (atom (l*z.2) T).scale (coeff z.2 z.2 (l*z.2) (r*z.2) T))
      (atHigh l r) := by
  apply upper ht hl
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.div
    (((large_tends.const_div_atTop T).sub_const l).const_mul (r-l))
    (mul_ne_zero (sub_ne_zero.mpr hn) (sub_ne_zero.mpr (by linarith : (0:ℝ) ≠ l)))
  apply Tendsto.congr' _ h
  filter_upwards [range] with z d
  rw [up_eq d.upper,div_self d.upper.ne',mul_one]
  rfl

theorem upper_lower (ht : 4 ≤ T) (hl : 1 ≤ l) (r : ℝ) :
    Tested T (fun z => (atom (l*z.2) T).scale (coeff z.2 z.1 (l*z.2) (r*z.1) T)) 0 := by
  apply upper ht hl
  have h := ratios.div (((ratios.const_mul r).sub_const l).mul
    ((large_tends.const_div_atTop T).sub_const l)) (by
      rw [mul_zero]
      exact mul_ne_zero (by linarith) (by linarith))
  rw [zero_div] at h
  apply Tendsto.congr' _ h
  filter_upwards [range] with z d
  rw [up_eq d.upper]
  rfl
theorem lower_lower (ht : 4 ≤ T) (hl : 1 ≤ l) (hn : r ≠ l) :
    Tested T (fun z => (atom (l*z.1) T).scale (coeff z.1 z.1 (l*z.1) (r*z.1) T)) 0 := by
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.div
    (((small_tends.const_mul l).const_sub T).const_mul (r-l))
    (mul_ne_zero (sub_ne_zero.mpr hn) (by rw [mul_zero]; linarith))
  apply lower ht hl (b := 1/((r-l)*(T-l*0)))
  apply Tendsto.congr' _ h
  filter_upwards [range] with z d
  rw [down_eq d.pos d.pos,div_self d.pos.ne',mul_one]
  rfl

theorem lower_upper (ht : 4 ≤ T) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    Tested T (fun z => (atom (l*z.1) T).scale (coeff z.1 z.2 (l*z.1) (r*z.2) T)) 0 := by
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.div
    (((ratios.const_mul l).const_sub r).mul ((small_tends.const_mul l).const_sub T))
    (by rw [mul_zero]; exact mul_ne_zero (by linarith) (by linarith))
  apply lower ht hl (b := 1/((r-l*0)*(T-l*0)))
  apply Tendsto.congr' _ h
  filter_upwards [range] with z d
  rw [down_eq d.pos d.upper]
  rfl

end
end QED.ChainPilot.Twin.Line.Axes
end
