/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineMild
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pointwise control by the two crossed trace coefficients
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set QED.WickModel
open scoped Real
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.UnitVPLink (photonD)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
noncomputable section
open Resolvent (Fits Rule)
variable {P : Params} {f g : ℂ → ℂ} {z : ℂ} {r B C K a b s t x y : ℝ}
variable {R S : ℝ → ℝ} {ι : Type} {l : Filter ι}

open Tube.Second (threshold threshold_pos)

open QED.ChainProof.SetCRegDisp (vpPhotonT)
variable {J : (ℝ → ℝ) → ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {M : (ℝ → ℝ) → Ω → ℝ}

theorem Mild.estimate (h : Mild C R) {E F G K b : ℝ} (hb : 0 < b)
    (hE : 0 < E) (hK : E ≤ K) :
    |-(F / b ^ 2) * deriv R (K/b) - (G / b) * R (K/b)| ≤
      C * (3 * (|F| / (E * Real.sqrt (E*b))) + |G| / Real.sqrt (E*b)) := by
  have hK0 := hE.trans_le hK
  have hs := div_pos hK0 hb
  have hr : b * Real.sqrt (K/b) = Real.sqrt (K*b) := by
    rw [Real.sqrt_div hK0.le,Real.sqrt_mul hK0.le]
    have h' := Real.sq_sqrt hb.le
    field_simp
    nlinarith
  have hl := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hK hb.le)
  have hc := h.sign
  calc
    _ ≤ |F| / b ^ 2 * (3*C / (K/b * Real.sqrt (K/b))) +
        |G| / b * (C / Real.sqrt (K/b)) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,abs_neg,abs_div,abs_of_pos (sq_pos_of_pos hb)]
        exact mul_le_mul_of_nonneg_left (h.slope _ hs) (by positivity)
      · rw [abs_mul,abs_div,abs_of_pos hb]
        exact mul_le_mul_of_nonneg_left (h.value _ hs) (by positivity)
    _ = C * (3 * (|F| / (K * Real.sqrt (K*b))) + |G| / Real.sqrt (K*b)) := by
      rw [← hr]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg _)
        (by positivity) (mul_le_mul hK hl (by positivity) hK0.le)) (by norm_num))
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hl)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
