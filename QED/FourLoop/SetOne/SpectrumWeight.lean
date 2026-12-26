/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectrumBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The spectral weight has an integrable zero-prescription specialization
-/

@[expose] public section
open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.ChainPilot.Spectral QED.OrderNine
namespace QED.ChainPilot.Dispersion.Continuation
noncomputable section
variable {P : Params} {D : Ct} {m M x ε s : ℝ} {z : ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
open QFT.Fold.Extension (height)
open QED.TwoLoop.VPHalfAtAssembly
variable (d : Density m μ) (r : ℕ)

theorem zero_integrable : Integrable (d.w 0) μ := by
  obtain ⟨h,hi,hw⟩ := d.majorant
  let p := fun n : ℕ => (1:ℝ) / (n+1:ℝ)
  have hp : Tendsto p atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < p n by unfold p; positivity⟩
  have hh (n : ℕ) := hw (p n) (by unfold p; positivity)
    (by unfold p; rw [div_le_iff₀ (by positivity),one_mul];simp)
  have hm (n : ℕ) := (hh n).1
  have hl : ∀ᵐ t ∂μ, Tendsto (fun n => d.w (p n) t) atTop (𝓝 (d.w 0 t)) :=
    d.lim.mono fun t ht => ht.comp hp
  refine hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_
  filter_upwards [hl,ae_all_iff.mpr (fun n => (hh n).2)] with t ht h
  exact le_of_tendsto ht.norm (Eventually.of_forall h)

def term (z : ℂ) (t : Ω) := d.w 0 t * ((pole (d.M t) (d.x t) 0 z)^r)⁻¹

def atom (z : ℂ) := ∫ t, term d r z t ∂μ

theorem section_meas (z : ℂ) : AEStronglyMeasurable (term d r z) μ := by
  have hM := d.mass
  have hx := d.arg
  refine (zero_integrable d).aestronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_)
  unfold pole B
  fun_prop

theorem section_bound (hm : 0 < m) (hz : z ∈ region m) :
    ∀ᵐ t ∂μ, ‖term d r z t‖ ≤ ‖d.w 0 t‖ * ((m^2/4)⁻¹^r) := by
  filter_upwards [d.lo,d.mem] with t ht hu
  rw [term,norm_mul,← inv_pow,norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (reciprocal hm ht hu le_rfl hz) r) (norm_nonneg _)

theorem section_int (hm : 0 < m) (hz : z ∈ region m) : Integrable (term d r z) μ :=
  ((zero_integrable d).norm.mul_const _).mono' (section_meas d r z) (section_bound d r hm hz)

theorem analytic (hm : 0 < m) : AnalyticOnNhd ℂ (atom d r) (region m) := by
  refine QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated (opened _)
    (fun z _ => section_meas d r z) ?_ ?_
  · filter_upwards [d.lo,d.mem] with t ht hu z hz
    refine analyticAt_const.mul (AnalyticAt.inv (AnalyticAt.pow ?_ r)
      (pow_ne_zero _ (nz hm ht hu le_rfl hz)))
    unfold pole
    exact (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).sub analyticAt_const
  intro z hz
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp ((opened m).mem_nhds hz)
  exact ⟨a,ha,_,(zero_integrable d).norm.mul_const _,fun ζ hζ => section_bound d r hm (hb hζ)⟩
end
end QED.ChainPilot.Dispersion.Continuation
end
