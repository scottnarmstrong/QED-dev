/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinDifferenceRegions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform contraction bound with a vanishing low-end remainder
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Difference
noncomputable section
open Ward.Host
open Probe (right bend contract)
variable {a b x y A B U M T K : ℝ} {H : ℝ → ℝ} {P : Params}

def mixed (A B U : ℝ) (H : ℝ → ℝ) :=
  2*A*B/(B-A) * (Probe.slope H A U - Probe.slope H B U)

def residue (A B U : ℝ) (H : ℝ → ℝ) :=
  A^2 * bend H A U - mixed A B U H

theorem mixed_bound (d : Range A B) (h : Control A B M H) (hu : 4 ≤ U) :
    |mixed A B U H| ≤ 8*M*A := by
  have hs : |Probe.slope H A U| ≤ M := by
    have hi : 2 ≤ |U-A| := by linarith [le_abs_self (U-A),d.low]
    have he := (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans
      (secant h le_rfl (show A ≤ U by linarith [d.low]))
    linarith
  have ht : |Probe.slope H B U| ≤ M := by
    have hi := (heavy d h hu).1
    rw [abs_mul,abs_of_pos d.upper] at hi
    linarith [mul_le_mul_of_nonneg_right d.high (abs_nonneg (Probe.slope H B U))]
  have he : |2*A*B/(B-A)| ≤ 4*A := by
    have := d.pos
    have := d.upper
    have hf := sub_pos.mpr d.gap
    rw [abs_of_pos (by positivity),div_le_iff₀ hf]
    nlinarith [mul_le_mul_of_nonneg_left (show 2*A ≤ B by linarith [d.low,d.high]) d.pos.le]
  rw [mixed,abs_mul]
  refine (mul_le_mul he ((abs_sub ..).trans (add_le_add hs ht))
    (abs_nonneg _) (by linarith [d.pos])).trans_eq ?_
  ring

theorem residue_bound (d : Range A B) (h : Control A B M H) (hu : 4 ≤ U) :
    |residue A B U H| ≤ 10*M*A := by
  have he := error h.first U
  have hl := mul_le_mul_of_nonneg_right (show 1 ≤ |U-A| by
    linarith [d.low,le_abs_self (U-A)]) (abs_nonneg (A*bend H A U))
  have ht : |A * bend H A U| ≤ 2*M := by linarith [(light d h hu).1]
  rw [residue,sq,mul_assoc]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_pos d.pos]
  linarith [mul_le_mul_of_nonneg_left ht d.pos.le,mixed_bound d h hu]

theorem bound (d : Range A B) (h : Control A B M H) (hu : 4 ≤ U) :
    |contract A B U H| ≤ 19*M := by
  change |A^2 * bend H A U + B^2 * bend H B U - mixed A B U H| ≤ _
  refine (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (light d h hu).2 (heavy d h hu).2)) (mixed_bound d h hu) |>.trans ?_)
  linarith [mul_le_mul_of_nonneg_left d.low h.sign]
end
end QED.ChainPilot.Twin.Difference
end
