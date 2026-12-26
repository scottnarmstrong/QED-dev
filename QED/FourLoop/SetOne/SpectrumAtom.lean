/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectrumWeight
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Match every atom to its prescription limit on the real section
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

theorem large_real (hm : 0 < m) (hM : m ≤ M) (hx : x ∈ Ioo (0:ℝ) 1)
    (he : 0 ≤ ε) (hs : -(m^2) < s) : m^2/4 ≤ ‖den M x ε s‖ := by
  rw [← at_real]
  exact large hm hM hx he (real hs)

theorem atom_real (s : ℝ) : atom d r s = d.val r 0 s := by
  simp only [atom,term,at_real,Density.val,Density.line]

theorem approach (hm : 0 < m) (hs : -(m^2) < s) :
    Tendsto (fun ε => d.val r ε s) (𝓝[>] 0) (𝓝 (atom d r s)) := by
  rw [atom_real]
  obtain ⟨h,hi,hw⟩ := d.majorant
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => h t * ((m^2/4)⁻¹^r)) ?_ ?_ (hi.mul_const _) ?_
  · exact ev_pos_le_one.mono fun _ he => (d.line_integrable r he.1 he.2 s).aestronglyMeasurable
  · filter_upwards [ev_pos_le_one] with ε he
    filter_upwards [d.lo,d.mem,(hw ε he.1 he.2).2] with t ht hu hv
    rw [Density.line,norm_mul,← inv_pow,norm_pow]
    exact mul_le_mul hv (pow_le_pow_left₀ (norm_nonneg _) (by
      rw [norm_inv]
      exact inv_anti₀ (by positivity) (large_real hm ht hu he.1.le hs)) r)
      (by positivity) ((norm_nonneg _).trans hv)
  · filter_upwards [d.lo,d.mem,d.lim] with t ht hu hv
    have hl : Continuous (fun ε => den (d.M t) (d.x t) ε s) := by unfold den; fun_prop
    have h0 : den (d.M t) (d.x t) 0 s ≠ 0 := by
      rw [← at_real]
      exact nz hm ht hu le_rfl (real hs)
    exact hv.mul ((hl.continuousWithinAt.tendsto.pow r).inv₀ (pow_ne_zero _ h0))

theorem atom_bound (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ region m, ‖atom d r z‖ ≤ C := by
  refine ⟨∫ t, ‖d.w 0 t‖ * ((m^2/4)⁻¹^r) ∂μ,integral_nonneg (fun _ => by positivity),fun z hz => ?_⟩
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (section_int d r hm hz).norm ((zero_integrable d).norm.mul_const _)
      (section_bound d r hm hz))
end
end QED.ChainPilot.Dispersion.Continuation
end
