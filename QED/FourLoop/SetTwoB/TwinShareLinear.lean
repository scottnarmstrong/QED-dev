/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinShareRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Linearity and congruence on the positive radial axis
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Share
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainPilot.Centered (val massVal)
variable {U A B X : ℝ}

open QED.ChainPilot.Marked.Coil.Panel.Ports
open Single (Envelope Varies)
open Ward.Host.Probe (contract right bend)
variable {S V : ℝ → ℝ} {K c : ℝ}

theorem add (h : Good S) (k : Good V) (R : ℝ → ℝ) :
    correction R (S+V) = correction R S + correction R V := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  simp only [correction,credit,h.add_value k,h.add_mass k,h.sum_value k.toEnvelope,
    h.sum_slope k.toEnvelope]
  ring

theorem scale (h : Good S) (R : ℝ → ℝ) (c : ℝ) : correction R (c • S) = c * correction R S := by
  obtain ⟨_,h⟩ := h
  have hv : val (c • S) = c * val S := by
    simp only [← Centered.value_as_val,← integral_const_mul,valueAt,Pi.smul_apply,smul_eq_mul,
      mul_left_comm c]
  have hm : massVal (c • S) = c * massVal S := by
    simp only [← Centered.mass_as_val,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hs := shell_pos hx
    have hd : deriv (c • S) (shellArg 1 x) = c * deriv S (shellArg 1 x) :=
      ((h.smooth _ hs).hasDerivAt.const_mul c).deriv
    simp only [massAt,Pi.smul_apply,smul_eq_mul,hd]
    ring
  simp only [correction,credit,hv,hm,Single.scale_value,Single.scale_slope]
  ring

theorem sub (h : Good S) (k : Good V) (R : ℝ → ℝ) :
    correction R (S-V) = correction R S - correction R V := by
  have he := add h (k.smul (-1)) R
  rw [scale k] at he
  simpa only [neg_one_smul,neg_one_mul,sub_eq_add_neg] using he

theorem shells (e : ∀ u, 0 ≤ u → S u = V u) (m : ℝ) :
    seShellVal S m = seShellVal V m ∧ seShellSlope S m = seShellSlope V m := by
  constructor
  · refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [Single.tail_eq e (shellArg_nonneg m hx)]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  have ha := shellArg_nonneg m hx
  simp only [Single.tail_eq e ha,e _ ha]

theorem same (e : ∀ u, 0 ≤ u → S u = V u) (R : ℝ → ℝ) : correction R S = correction R V := by
  have hp : EqOn S V (Ioi 0) := fun _ hu => e _ (le_of_lt hu)
  have hv : val S = val V := by
    simp only [← Centered.value_as_val]
    exact integral_congr_ae (value_chart.sites.mono fun _ h => pair_congr h hp)
  have hm : massVal S = massVal V := by
    simp only [← Centered.mass_as_val]
    exact integral_congr_ae (mass_chart.sites.mono fun _ h => pair_congr h hp)
  simp only [correction,credit,hv,hm,(shells e 1).1,(shells e 1).2]
end
end QED.ChainPilot.Twin.Share
end
