/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinExtrapolatePole
public import QED.FourLoop.SetTwoB.TwinExtrapolateError
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The five-pole error is relative to the unshifted spectral weight
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Nodes.Taylor
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
open Share (one)
open Difference (Range)
variable {h : ℝ}

variable {f g : ℝ → ℝ} {d k u v w ε : ℝ}

theorem positive (r : Range A B) (ht : 4 ≤ T) (hs : 0 < s) : 0 < product A B T 0 s := by
  have := r.pos
  have := r.upper
  have := sub_pos.mpr r.gap
  have hl : 0 < T := by linarith
  simp only [product,pole,one,mul_zero,add_zero,one_mul]
  positivity

theorem weight_bound (r : Range A B) (ht : 4 ≤ T) (hs : 0 < s) :
    factor s * product A B T 0 s ≤ 1/√T := by
  have hv : (s*one A s - s*one B s)^2 ≤ 1 := by
    have h₁ := Share.one_times r.pos hs.le
    have h₂ := Share.one_times r.upper hs.le
    have h₃ := mul_pos hs (Share.one_pos r.pos hs.le)
    have h₄ := mul_pos hs (Share.one_pos r.upper hs.le)
    nlinarith [mul_nonneg (show 0 ≤ 1+(s*one A s - s*one B s) by linarith)
      (show 0 ≤ 1-(s*one A s - s*one B s) by linarith)]
  have hu : 0 < T := by linarith
  rw [zero r T hs]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Share.one_pos hu hs.le).le hv)
    (factor_pos _).le).trans ?_
  rw [one,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hk : 2 ≤ √T := by rw [← root_four]; exact sqrt_le_sqrt ht
  unfold factor
  rcases le_total (√s) 1 with he|he
  · rw [max_eq_left he]
    nlinarith [sq_sqrt hu.le]
  rw [max_eq_right he]
  nlinarith [sq_nonneg (√T-√s),sq_sqrt hs.le,sq_sqrt hu.le]

def five : ℝ := 40^5

theorem expansion (r : Range A B) (ht : 4 ≤ T) (hs : 0 < s) :
    Expansion (five * product A B T 0 s) (fun h => product A B T h s) := by
  have hk : (1:ℝ) ∈ Icc (0:ℝ) 3 := ⟨by norm_num,by norm_num⟩
  have hl : (2:ℝ) ∈ Icc (0:ℝ) 3 := ⟨by norm_num,by norm_num⟩
  have hu : 0 < T := by linarith
  have h := constant (s^2*(B-A)^2) (by positivity)
  have h₁ := (h.step r.pos hs hk).step r.upper hs hk
  have h₂ := ((h₁.step r.pos hs hl).step r.upper hs hl).step hu hs (rate_range B T)
  refine h₂.weaken ?_
  simp only [five,product,pole,mul_zero,add_zero,one_mul]
  exact le_of_eq (by ring)
end
end QED.ChainPilot.Twin.Line.Nodes.Taylor
end
