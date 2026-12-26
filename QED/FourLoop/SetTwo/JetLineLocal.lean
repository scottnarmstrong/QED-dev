/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineCoincident
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The charge and mass samples on the unit interval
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

open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitVPLink
open QED.TwoLoop.UnitSCLimit
variable {T : ℝ}

abbrev interval := volume.restrict (Ioo (0:ℝ) 1)

def valueAt (R : ℝ → ℝ) (x : ℝ) := x^2 * R (shellArg 1 x)

def massAt (R : ℝ → ℝ) (x : ℝ) :=
  x * (R (shellArg 1 x) + shellArg 1 x * deriv R (shellArg 1 x))

theorem shell_pos (hx : x ∈ Ioo (0:ℝ) 1) : 0 < shellArg 1 x := scOut_shell_pos hx

theorem value_chart : Chart interval valueAt := by
  refine ⟨?_,fun R hr => ?_,fun C _ => ⟨_,integrableOn_const (C := C)
    (measure_Ioo_lt_top.ne),?_⟩⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := shell_pos hx
    exact ⟨_,_,0,x^2,0,0,h,h,fun R => by simp [valueAt]⟩
  · exact ((measurable_id.pow_const 2).mul (hr.comp (measurable_shellArg 1))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  intro R h
  have hs := shell_pos hx
  rw [valueAt,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have ht : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans
    ((h.bound _ hs).trans (div_le_self h.nonneg (one_le_pow₀ (by linarith))))
theorem mass_chart : Chart interval massAt := by
  refine ⟨?_,fun R hr => ?_,fun C _ => ⟨_,integrableOn_const (C := C+C)
    (measure_Ioo_lt_top.ne),?_⟩⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := shell_pos hx
    exact ⟨_,_,x * shellArg 1 x,x,0,0,h,h,fun R => by unfold massAt;ring⟩
  · have := measurable_shellArg 1
    have := measurable_deriv R
    unfold massAt
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  intro R h
  have hs := shell_pos hx
  have hc := h.nonneg
  rw [massAt,abs_mul,abs_of_pos hx.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hx.2.le).trans
    ((abs_add_le ..).trans (add_le_add ((h.bound _ hs).trans
      (div_le_self hc (one_le_pow₀ (by linarith)))) ?_))
  rw [abs_mul,abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left (h.slope _ hs) hs.le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hs.le 3]) hc

end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
