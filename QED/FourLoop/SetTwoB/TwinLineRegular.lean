/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLineBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import all QED.FourLoop.SetTwo.RayErrorCurve

/-!
# For local integrals a regular line has a common integrable envelope
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open QED.ChainPilot.Marked.Coil.Panel.Ports
open Share (locus one two one_deriv two_deriv)
open Ward.Host (bareValue)
variable {a b c C K T s t x y p q N M A B U : ℝ} {P : Params}
variable {R S V : ℝ → ℝ}

theorem Regular.congr (h : Regular R) (m : Measurable S) (e : EqOn R S (Ioi (0:ℝ))) :
    Regular S := by
  obtain ⟨C,hC⟩ := h.decay
  exact ⟨m,C,SpectralLift.Damped.Ray.move_curve hC e⟩

theorem Regular.smooth (h : Regular R) (hs : 0 < s) : DifferentiableAt ℝ R s :=
  h.decay.choose_spec.smooth _ hs

theorem Regular.good (h : Regular R) : Share.Good R := by
  obtain ⟨C,hC⟩ := h.decay
  have hn := hC.nonneg
  refine ⟨C+|R 0|,⟨⟨by positivity,h.meas,?_⟩,hC.smooth,?_⟩⟩
  · intro s hs
    rw [Real.norm_eq_abs,← div_eq_mul_inv]
    rcases hs.eq_or_lt with rfl|hs
    · simpa using hn
    exact (hC.bound _ hs).trans
      ((div_le_div_of_nonneg_left hn (by positivity : 0 < 1+s^2) (by nlinarith)).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)))
  intro s hs
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left (hC.slope _ hs) hs.le).trans ?_
  have hy : s ≤ (1+s)^3 := by nlinarith [pow_nonneg hs.le 3]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hy hn,mul_nonneg (abs_nonneg (R 0))
    (show 0 ≤ (1+s)^3 by positivity)]
end
end QED.ChainPilot.Twin.Line
end
