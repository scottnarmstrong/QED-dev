/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinShareBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds for charge and differentiated-mass rows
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

theorem Bound.charge (h : Bound C S) : ∀ᵐ x ∂interval, ‖valueAt S x‖ ≤ C := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hs := shell_pos hx
  rw [valueAt,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  have ht : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (h.bound hs.le)

theorem Bound.insertion (h : Bound C S) : ∀ᵐ x ∂interval, ‖massAt S x‖ ≤ C+C := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hs := shell_pos hx
  rw [massAt,norm_mul,Real.norm_of_nonneg hx.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx.2.le).trans
    ((norm_add_le ..).trans (add_le_add (h.bound hs.le) (h.slope _ hs)))

theorem Bound.charge_int (h : Bound C S) : Integrable (valueAt S) interval :=
  (integrableOn_const (C:=C) measure_Ioo_lt_top.ne).mono'
    (value_chart.meas _ h.measurable) h.charge

theorem Bound.insertion_int (h : Bound C S) : Integrable (massAt S) interval :=
  (integrableOn_const (C:=C+C) measure_Ioo_lt_top.ne).mono'
    (mass_chart.meas _ h.measurable) h.insertion

theorem Bound.add_value (h : Bound C S) (k : Bound K V) : val (S+V) = val S + val V := by
  simp only [← Centered.value_as_val]
  rw [← integral_add h.charge_int k.charge_int]
  simp only [valueAt,Pi.add_apply,mul_add]

theorem Bound.add_mass (h : Bound C S) (k : Bound K V) :
    massVal (S+V) = massVal S + massVal V := by
  simp only [← Centered.mass_as_val]
  rw [← integral_add h.insertion_int k.insertion_int]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hs := shell_pos hx
  simp only [massAt,Pi.add_apply,deriv_add (h.smooth _ hs) (k.smooth _ hs)]
  ring
end
end QED.ChainPilot.Twin.Share
end
