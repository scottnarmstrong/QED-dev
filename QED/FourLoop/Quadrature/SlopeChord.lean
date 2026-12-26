/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeLift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Center estimate for a bounded-degree complex polynomial on a real interval
-/

@[expose] public section
open Polynomial Complex Set
namespace QFT.Slopes
noncomputable section

def rate (d : ℕ) : ℝ := 2*((2*d+1)*(2*d)+d+1)
theorem rate_one (d : ℕ) : 1 ≤ rate d := by unfold rate;nlinarith

variable {p : ℂ[X]} {d : ℕ} {M t : ℝ}

theorem center (hp : p.natDegree ≤ d) (hm : 0 ≤ M)
    (h : ∀ x : ℝ, |x| ≤ 1 → ‖p.eval (x:ℂ)‖ ≤ M) (ht : |t| ≤ 1) :
    ‖p.eval (t:ℂ) - p.eval 0‖ ≤ rate d * M * |t| := by
  have hu := up_unit ht
  have hl := circle_variation lift_degree hm (lift_le hp h) hu norm_I
  rw [lift_eq hp hu,lift_eq hp norm_I,up_re,I_re,ofReal_zero] at hl
  have hc := chord hu norm_I d
  have hz := h 0 (by simp)
  rw [ofReal_zero] at hz
  have he : ‖p.eval (t:ℂ) - p.eval 0‖ =
      ‖(up t ^ d * p.eval (t:ℂ) - I ^ d * p.eval 0) - (up t ^ d - I ^ d)*p.eval 0‖ := by
    rw [show up t ^ d * p.eval (t:ℂ) - I ^ d * p.eval 0 - (up t ^ d - I ^ d)*p.eval 0 =
      up t ^ d * (p.eval (t:ℂ) - p.eval 0) by ring,norm_mul,norm_pow,hu,one_pow,one_mul]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add hl (mul_le_mul hc hz (norm_nonneg _) (by positivity))).trans ?_
  push_cast
  calc
    _ = (((2*(d:ℝ)+1)*(2*d)+d)*M) * ‖up t-I‖ := by ring
    _ ≤ (((2*(d:ℝ)+1)*(2*d)+d)*M) * (2*|t|) :=
      mul_le_mul_of_nonneg_left (up_dist ht) (by positivity)
    _ ≤ rate d * M * |t| := by
      unfold rate
      nlinarith only [mul_nonneg hm (abs_nonneg t)]

def OnSegment (d : ℕ) (f : ℝ → ℂ) :=
  ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ x : ℝ, |x| ≤ 1 → f x = p.eval (x:ℂ)

theorem OnSegment.variation {f : ℝ → ℂ} (hf : OnSegment d f) (hm : 0 ≤ M)
    (h : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ M) (ht : |t| ≤ 1) :
    ‖f t - f 0‖ ≤ rate d * M * |t| := by
  obtain ⟨p,hp,he⟩ := hf
  rw [he _ ht,he _ (by simp),ofReal_zero]
  exact center hp hm (fun x hx => (he _ hx) ▸ h _ hx) ht

theorem quotient {f g : ℝ → ℂ} (hg : OnSegment d g)
    (hf : OnSegment d (fun x => f x*g x))
    (hm : 0 ≤ M) (h0 : 0 < ‖g 0‖)
    (h : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ M ∧ ‖g x‖ ≤ 2*‖g 0‖)
    (ht : |t| ≤ 1) : ‖f t - f 0‖ ≤ 4 * rate d * M * |t| := by
  have h₁ := hg.variation (by positivity) (fun x hx => (h x hx).2) ht
  have h₂ := hf.variation (show 0 ≤ M*(2*‖g 0‖) by positivity)
    (fun x hx => by rw [norm_mul]; exact mul_le_mul (h x hx).1 (h x hx).2 (norm_nonneg _) hm) ht
  apply le_of_mul_le_mul_right _ h0
  rw [← norm_mul,show (f t - f 0)*g 0 = (f t*g t - f 0*g 0)-f t*(g t-g 0) by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add h₂ (mul_le_mul (h t ht).1 h₁ (norm_nonneg _) hm)).trans_eq (by ring)

end
end QFT.Slopes
end
