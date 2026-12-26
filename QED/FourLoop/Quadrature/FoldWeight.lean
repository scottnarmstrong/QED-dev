/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerMass
public import QED.FourLoop.Quadrature.CornerDuffy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Folding a squared Stieltjes transform onto a single spectral kernel
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
open QFT.Corner
namespace QFT.Fold
noncomputable section

variable {f g : ℝ → ℝ} {A B q x t y : ℝ}
/-- The density is specified in the reciprocal fourth root of spectral mass.
The scaling estimate applies even when the larger argument lies outside support. -/
structure Suitable (f : ℝ → ℝ) (A : ℝ) : Prop where
  positive : 0 ≤ A
  measurable : Measurable f
  vanish : ∀ r, 1 ≤ r → f r = 0
  bound : ∀ r, 0 < r → |f r| ≤ A
  scale : ∀ r, 0 < r → ∀ t ∈ J, |f r - f (r*t^2)| ≤ A * √(1-t^4)

namespace Suitable
theorem add (h : Suitable f A) (k : Suitable g B) :
    Suitable (fun r => f r + g r) (A+B) where
  positive := add_nonneg h.positive k.positive
  measurable := h.measurable.add k.measurable
  vanish r hr := by rw [h.vanish r hr,k.vanish r hr,add_zero]
  bound r hr := (abs_add_le _ _).trans (add_le_add (h.bound r hr) (k.bound r hr))
  scale r hr t ht := by
    rw [add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.scale r hr t ht) (k.scale r hr t ht))

theorem mul (h : Suitable f A) (c : ℝ) : Suitable (fun r => c*f r) (|c| * A) where
  positive := mul_nonneg (abs_nonneg _) h.positive
  measurable := measurable_const.mul h.measurable
  vanish r hr := by rw [h.vanish r hr,mul_zero]
  bound r hr := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bound r hr) (abs_nonneg _)
  scale r hr t ht := by
    rw [← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.scale r hr t ht) (abs_nonneg _)

end Suitable

def flux (f : ℝ → ℝ) (r t : ℝ) := r*f r - r*t^4*f (r*t^2)

def weight (f : ℝ → ℝ) (u : ℝ × ℝ) :=
  32 * f u.1 * flux f (u.1/u.2) u.2 / (1-u.2^4)

def applyTo (f h : ℝ → ℝ) (u : ℝ × ℝ) := weight f u * h u.1

def fold (f h : ℝ → ℝ) := ∫ u, applyTo f h u ∂square

theorem gaps (ht : t ∈ J) :
    0 < 1-t ∧ 1-t ≤ 1-t^4 ∧ 1-t^4 ≤ √(1-t^4) := by
  have h₁ := sub_pos.mpr ht.2
  have h₂ : 1-t ≤ 1-t^4 := by
    have hu := pow_le_of_le_one ht.1.le ht.2.le (by decide : (4:ℕ) ≠ 0)
    linarith
  have h₃ := h₁.le.trans h₂
  exact ⟨h₁,h₂,le_sqrt_of_sq_le (by nlinarith [show 0 ≤ t^4 by positivity])⟩

theorem flux_bound (h : Suitable f A) (hx : 0 < x) (ht : t ∈ J) :
    |flux f x t| ≤ 2*A * √(1-t^4) := by
  have hp := h.positive
  have hh := ht.1
  have hg := gaps ht
  have hk := hg.1.trans_le hg.2.1
  by_cases H : 1 ≤ x*t^2
  · have he := pow_le_one₀ hh.le ht.2.le (n:=2)
    have h₁ : 1 ≤ x := H.trans (mul_le_of_le_one_right hx.le he)
    rw [flux,h.vanish _ h₁,h.vanish _ H,mul_zero,mul_zero,sub_zero,abs_zero]
    positivity
  have H' : x*t^4 ≤ 1 := by
    rw [show 4=2+2 from rfl,pow_add,← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hh.le ht.2.le)).trans
      (not_le.mp H).le
  have h₀ : |x*f x| ≤ A := by
    rcases le_total 1 x with hs|hs
    · rw [h.vanish _ hs,mul_zero,abs_zero]
      exact hp
    rw [abs_mul,abs_of_pos hx]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (h.bound x hx)
  rw [show flux f x t =
    (1-t^4)*(x*f x) + x*t^4*(f x-f (x*t^2)) by unfold flux;ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (x*t^4),abs_of_pos hk,abs_of_nonneg (by positivity : 0 ≤ x*t^4)]
  refine (add_le_add (mul_le_mul hg.2.2 h₀ (abs_nonneg _) (by positivity))
    ((mul_le_of_le_one_left (abs_nonneg _) H').trans (h.scale x hx t ht))).trans_eq ?_
  ring

theorem weight_meas (h : Suitable f A) : Measurable (weight f) := by
  have hh := h.measurable
  unfold weight flux
  fun_prop

theorem weight_bound (h : Suitable f A) (hx : x ∈ J) (ht : t ∈ J) :
    |weight f (x,t)| ≤ 64*A^2 / √(1-t) := by
  have hg := gaps ht
  have ha := h.positive
  have hp := hg.1.trans_le hg.2.1
  have hu := div_pos hx.1 ht.1
  have hl := Real.sqrt_pos.mpr hg.1
  have hs := Real.sqrt_pos.mpr hp
  dsimp [weight]
  rw [abs_div,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<32)]
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (h.bound x hx.1) (by norm_num : (0:ℝ) ≤ 32))
    (flux_bound h hu ht) (abs_nonneg _) (by positivity)) hp.le).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 64*A^2) hl (sqrt_le_sqrt hg.2.1))
  rw [div_le_div_iff₀ hp hs]
  have he := Real.sq_sqrt hp.le
  linear_combination 64*A^2*he

end
end QFT.Fold
end
