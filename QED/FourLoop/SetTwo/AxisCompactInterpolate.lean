/-
Released under Apache 2.0.
-/
module

public import QED.GradedProof.RPi4DecInterp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A movable interpolation window with a fixed margin
-/

@[expose] public section

open Set
open scoped Real
open QED.GradedProof.RPi4
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
noncomputable section

/-- The value budget scales as `t²`. The second-difference budget need only stay bounded.
Translating the symmetric estimate to one endpoint gives a uniform `O(t)` Lipschitz bound. -/
theorem window {δ S A B t : ℝ} {f : ℝ → ℂ} (hδ : 0 < δ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < t) (ht1 : t ≤ 1)
    (hval : ∀ z ∈ Icc (-(2*δ)) (S + 2*δ), ‖f z‖ ≤ A*t^2)
    (htwo : ∀ z h, z ∈ Icc (-(2*δ)) (S + 2*δ) →
      z + 2*h ∈ Icc (-(2*δ)) (S + 2*δ) →
      ‖f (z + 2*h) - 2*f (z+h) + f z‖ ≤ B*h^2)
    {x y : ℝ} (hx : x ∈ Icc 0 S) (hy : y ∈ Icc 0 S) :
    ‖f x - f y‖ ≤ (4*A/δ + B*δ)*t*|x-y| := by
  have sub : Icc 0 S ⊆ Icc (-(2*δ)) (S + 2*δ) := Icc_subset_Icc (by linarith) (by linarith)
  have tr : ∀ u : ℝ, |u| ≤ 2*δ → y + u ∈ Icc (-(2*δ)) (S + 2*δ) := by
    intro u hu
    obtain ⟨h1, h2⟩ := abs_le.mp hu
    constructor <;> linarith [hy.1, hy.2]
  by_cases hd : |x-y| ≤ δ
  · have hp := dec_norm_sub_le_of_twoDiff (f := fun u => f (y+u)) (A := A*t^2)
      (show 0 < δ*t by positivity) (mul_le_of_le_one_right hδ.le ht1) hb
      (fun u hu => hval _ (tr u hu)) (fun u h hu hv => by
        simpa only [add_assoc] using htwo (y+u) h (tr u hu)
          (by rw [add_assoc]; exact tr _ hv)) (s := 0) (by simp [hδ.le]) hd
    rw [show y+(x-y) = x by ring, add_zero, sub_zero] at hp
    refine hp.trans_eq ?_
    field_simp
  refine (norm_sub_le _ _).trans ((add_le_add (hval _ (sub hx)) (hval _ (sub hy))).trans ?_)
  have hh : t^2 ≤ t := by nlinarith
  calc
    _ ≤ 4*A*t := by nlinarith [mul_le_mul_of_nonneg_left hh ha, mul_nonneg ha ht.le]
    _ = (4*A/δ)*t*δ := by field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hb hδ.le)) ht.le) (le_of_not_ge hd) hδ.le
      (by positivity)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
end
