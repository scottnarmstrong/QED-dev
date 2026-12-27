/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinDifferenceBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Direct secants in the separated regions and a stable estimate at coincidence
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Difference
noncomputable section
open Ward.Host
open Probe (right bend contract)
variable {a b x y A B U M T K : ℝ} {H : ℝ → ℝ} {P : Params}

theorem light (d : Range A B) (h : Control A B M H) (hu : 4 ≤ U) :
    |A * Probe.slope H A U| ≤ M ∧ |A^2 * bend H A U| ≤ M := by
  have hi : 2*A ≤ |U-A| := by linarith [d.low,le_abs_self (U-A)]
  have hs : |A * Probe.slope H A U| ≤ M := by
    have he := (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans
      (secant h le_rfl (show A ≤ U by linarith [d.low]))
    rw [abs_mul,abs_of_pos d.pos]
    linarith
  have he := (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans (error h.first U)
  refine ⟨hs,?_⟩
  rw [sq,mul_assoc,abs_mul,abs_of_pos d.pos]
  linarith

theorem away (d : Range A B) (h : Control A B M H) (hu : 4 ≤ U) (hx : B/2 ≤ |U-B|) :
    |B * Probe.slope H B U| ≤ 4*M ∧ |B^2 * bend H B U| ≤ 10*M := by
  have hs : |B * Probe.slope H B U| ≤ 4*M := by
    have he := (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans
      (secant h d.gap.le (show A ≤ U by linarith [d.low]))
    rw [abs_mul,abs_of_pos d.upper]
    linarith
  have he := (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans (error h.last U)
  refine ⟨hs,?_⟩
  rw [sq,mul_assoc,abs_mul,abs_of_pos d.upper]
  linarith

theorem close (d : Range A B) (h : Control A B M H) (hx : U ∈ Icc (B/2) (2*B)) :
    |B * Probe.slope H B U| ≤ 2*M := by
  have h₁ : |U-B| ≤ B := abs_le.mpr ⟨by linarith [hx.1,d.upper],by linarith [hx.2]⟩
  have h₂ : |B * right H B - B * Probe.slope H B U| ≤ M := by
    rw [← mul_sub,← recover_bend,mul_left_comm,abs_mul]
    refine (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans ?_
    simpa only [sq,mul_assoc,abs_mul,abs_of_pos d.upper] using h.near U hx
  have h₃ := abs_sub_le (B*Probe.slope H B U) (B*right H B) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at h₃
  linarith [h.last]

theorem heavy (d : Range A B) (h : Control A B M H) (hu : 4 ≤ U) :
    |B * Probe.slope H B U| ≤ 4*M ∧ |B^2 * bend H B U| ≤ 10*M := by
  rcases le_or_gt (B/2) |U-B| with he | he
  · exact away d h hu he
  obtain ⟨h₁,h₂⟩ := abs_lt.mp he
  have hx : U ∈ Icc (B/2) (2*B) := ⟨by linarith,by linarith [d.upper]⟩
  exact ⟨(close d h hx).trans (by linarith [h.sign]), (h.near U hx).trans (by linarith [h.sign])⟩
end
end QED.ChainPilot.Twin.Difference
end
