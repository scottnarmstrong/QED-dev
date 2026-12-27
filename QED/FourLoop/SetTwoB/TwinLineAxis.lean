/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLineRegular
public import QED.FourLoop.SetTwoB.TwinLineTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Only positive arguments contribute to the four local responses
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

theorem ordinary (ha : 0 < a) (hb : 0 < b) : Regular (photonD a b) := by
  refine ((two_regular (sq_pos_of_pos ha) (sq_pos_of_pos hb)).smul (b^2-a^2)).congr
    (by unfold photonD; fun_prop) ?_
  intro s hs
  rw [photonD,one_div,one_div]
  exact Share.site_difference (sq_pos_of_pos ha) (sq_pos_of_pos hb) (le_of_lt hs)

theorem tail_eq (h : EqOn R S (Ioi (0:ℝ))) (ha : 0 ≤ a) : photonTail R a = photonTail S a :=
  setIntegral_congr_fun measurableSet_Ioi (fun _ hx => h (add_pos_of_nonneg_of_pos ha hx))

theorem shell_eq (h : EqOn R S (Ioi (0:ℝ))) :
    seShellVal R 1 = seShellVal S 1 ∧ seShellSlope R 1 = seShellSlope S 1 := by
  simp only [seShellVal,seShellSlope,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  constructor
  · refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [tail_eq h (shell_pos hx).le]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [tail_eq h (shell_pos hx).le,h (shell_pos hx)]

theorem local_same (h : EqOn R S (Ioi (0:ℝ))) (V : ℝ → ℝ) :
    Share.correction R V = Share.correction S V := by
  have hv : Centered.val R = Centered.val S := by
    simp only [← Centered.value_as_val]
    exact integral_congr_ae (value_chart.sites.mono fun _ hx => pair_congr hx h)
  have hm : Centered.massVal R = Centered.massVal S := by
    simp only [← Centered.mass_as_val]
    exact integral_congr_ae (mass_chart.sites.mono fun _ hx => pair_congr hx h)
  simp only [Share.correction,Share.credit,hv,hm,(shell_eq h).1,(shell_eq h).2]
end
end QED.ChainPilot.Twin.Line
end
