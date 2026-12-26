/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Spectral factors on an arbitrary finite measure space

The weight can depend on the prescription and only needs an integrable
majorant. The lower mass bound and the open parameter interval are
almost-everywhere conditions.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
namespace QED.ChainPilot.Dispersion
noncomputable section


structure Density (m : ℝ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) where
  M : Ω → ℝ
  x : Ω → ℝ
  w : ℝ → Ω → ℂ
  mass : Measurable M
  arg : Measurable x
  lo : ∀ᵐ t ∂μ, m ≤ M t
  mem : ∀ᵐ t ∂μ, x t ∈ Ioo (0:ℝ) 1
  majorant : ∃ h : Ω → ℝ, Integrable h μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    AEStronglyMeasurable (w ε) μ ∧ ∀ᵐ t ∂μ, ‖w ε t‖ ≤ h t
  lim : ∀ᵐ t ∂μ, Tendsto (fun ε => w ε t) (𝓝[>] 0) (𝓝 (w 0 t))

variable {m M x ε s : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def den (M x ε s : ℝ) := (vacuumPolarizationFeynmanMass M s x : ℂ) - (ε:ℂ)*I

theorem den_im (M x s : ℝ) (hε : 0 < ε) : (den M x ε s).im < 0 := by
  simpa [den] using hε

theorem den_bound (M x s : ℝ) (hε : 0 < ε) : ‖(den M x ε s)⁻¹‖ ≤ ε⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ hε (by simpa [den,abs_of_pos hε] using Complex.abs_im_le_norm (den M x ε s))

theorem den_large (hm : 0 < m) (hM : m ≤ M) (hx : x ∈ Ioo (0:ℝ) 1)
    (ε : ℝ) (hs : 0 ≤ s) : m^2 ≤ ‖den M x ε s‖ := by
  refine le_trans ?_ (Complex.re_le_norm (den M x ε s))
  simp only [den, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
  exact (pow_le_pow_left₀ hm.le hM 2).trans
    (le_add_of_nonneg_right (mul_nonneg (b_pos hx).le hs))

namespace Density

variable (d : Density m μ) (r : ℕ)

def line (ε s : ℝ) (t : Ω) : ℂ :=
  d.w ε t * ((den (d.M t) (d.x t) ε s)^r)⁻¹

def val : Scalar := fun ε s => ∫ t, d.line r ε s t ∂μ

theorem weight_integrable (hε : 0 < ε) (h1 : ε ≤ 1) : Integrable (d.w ε) μ := by
  obtain ⟨_,hi,h⟩ := d.majorant
  exact Integrable.mono' hi (h ε hε h1).1 (h ε hε h1).2

theorem measure (ε s : ℝ) : Measurable fun t => den (d.M t) (d.x t) ε s := by
  have := d.mass
  have := d.arg
  unfold den vacuumPolarizationFeynmanMass
  fun_prop

theorem line_integrable (hε : 0 < ε) (h1 : ε ≤ 1) (s : ℝ) :
    Integrable (d.line r ε s) μ := by
  have hw := d.weight_integrable hε h1
  refine Integrable.mono' (hw.norm.mul_const (ε⁻¹^r)) (hw.aestronglyMeasurable.mul
    (((d.measure ε s).pow_const r).inv.aestronglyMeasurable)) (ae_of_all _ fun t => ?_)
  rw [line,norm_mul,← inv_pow,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (den_bound _ _ _ hε) r)
    (norm_nonneg _)

theorem tendsto (hm : 0 < m) (hs : 0 ≤ s) :
    Tendsto (fun ε => d.val r ε s) (𝓝[>] 0) (𝓝 (d.val r 0 s)) := by
  obtain ⟨h,hi,hw⟩ := d.majorant
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => h t * ((m^2)⁻¹^r)) ?_ ?_ (hi.mul_const _) ?_
  · exact ev_pos_le_one.mono fun _ he => (d.line_integrable r he.1 he.2 s).aestronglyMeasurable
  · filter_upwards [ev_pos_le_one] with ε he
    filter_upwards [d.lo,d.mem,(hw ε he.1 he.2).2] with t ht hu hv
    rw [line,norm_mul,← inv_pow,norm_pow]
    exact mul_le_mul hv (pow_le_pow_left₀ (norm_nonneg _) (by
      rw [norm_inv]
      exact inv_anti₀ (sq_pos_of_pos hm) (den_large hm ht hu _ hs)) r)
      (by positivity) ((norm_nonneg _).trans hv)
  · filter_upwards [d.lo,d.mem,d.lim] with t ht hu hv
    have hl : Continuous (fun ε => den (d.M t) (d.x t) ε s) := by unfold den; fun_prop
    exact hv.mul ((hl.continuousWithinAt.tendsto.pow r).inv₀
      (pow_ne_zero _ (norm_pos_iff.mp ((sq_pos_of_pos hm).trans_le (den_large hm ht hu _ hs)))))

end Density
end
end QED.ChainPilot.Dispersion
end
