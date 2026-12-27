/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHeightValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sufficient bounds for the centered spectator, including its triple pole
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Difference
noncomputable section
open Ward.Host
open Probe (right bend contract)
variable {a b x y A B U M T K : ℝ} {H : ℝ → ℝ} {P : Params}

structure Range (A B : ℝ) : Prop where
  pos : 0 < A
  low : A ≤ 1
  high : 4 ≤ B

structure Control (A B M : ℝ) (H : ℝ → ℝ) : Prop where
  sign : 0 ≤ M
  size : ∀ x, A ≤ x → |H x| ≤ M
  first : |A * right H A| ≤ M
  last : |B * right H B| ≤ M
  near : ∀ x ∈ Icc (B/2) (2*B), |B^2 * bend H B x| ≤ M

theorem Range.upper (h : Range A B) : 0 < B := by linarith [h.high]

theorem Range.gap (h : Range A B) : A < B := by linarith [h.low,h.high]

theorem recover (H : ℝ → ℝ) (a x : ℝ) :
    (x-a) * Probe.slope H a x = H x - H a := by
  by_cases hx : x = a
  · simp [hx]
  rw [Probe.slope,ite_eq_right hx,mul_div_cancel₀ _ (sub_ne_zero.mpr hx)]

theorem recover_bend (H : ℝ → ℝ) (a x : ℝ) :
    (x-a) * bend H a x = right H a - Probe.slope H a x := by
  rw [bend,mul_neg,recover,neg_sub,show Probe.slope H a a = right H a from ite_eq_left rfl]

theorem secant (h : Control A B M H) (ha : A ≤ a) (hx : A ≤ x) :
    |x-a| * |Probe.slope H a x| ≤ 2*M := by
  rw [← abs_mul,recover,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h.size x hx) (h.size a ha))

theorem error (hs : |a * right H a| ≤ M) (x : ℝ) :
    |x-a| * |a * bend H a x| ≤ M + |a * Probe.slope H a x| := by
  rw [← abs_mul,mul_left_comm,recover_bend,mul_sub]
  exact (abs_sub _ _).trans (add_le_add_left hs _)
end
end QED.ChainPilot.Twin.Difference
end
