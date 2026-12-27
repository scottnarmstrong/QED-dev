/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Removing the cutoff

If the spectral density is absolutely integrable against the two dressed photons, the value of the
six diagrams is one eighth of its integral. That it is integrable is proved in
`QED.FourLoop.SetTwoB.TwinSpaceDecay` (`Decay.spectral_integrable`).
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainPilot.Same.Folded
open QFT.Corner (J μ square inside both)
namespace QED.ChainPilot.Twin.Space
noncomputable section
open Line (width width_nn)
variable {s t τ u : ℝ}

/-- The integrand of the dressed photon. -/
def dressRow (s u : ℝ) : ℝ := profile 1 u / u * (1 / (s + mass u))

theorem dressRow_bound (hs : 0 < s) (hu : u ∈ J) : 0 ≤ dressRow s u ∧ dressRow s u ≤ 1 / 12 := by
  have h₀ := hu.1
  have h₁ := profile_nn u
  have h₂ := (le_abs_self _).trans (Trim.profile_le hu)
  have hm := mass_pos hu
  refine ⟨mul_nonneg (div_nonneg h₁ h₀.le) (by positivity), ?_⟩
  have h₃ : 1 / (s + mass u) ≤ u ^ 4 / 4 := by
    rw [show u ^ 4 / 4 = 1 / mass u by rw [mass, one_div_div]]
    exact one_div_le_one_div_of_le hm (by linarith)
  calc dressRow s u ≤ profile 1 u / u * (u ^ 4 / 4) :=
        mul_le_mul_of_nonneg_left h₃ (div_nonneg h₁ h₀.le)
    _ = profile 1 u * u ^ 3 / 4 := by field_simp
    _ ≤ 1 / 3 * 1 / 4 := by
        gcongr
        exact pow_le_one₀ h₀.le hu.2.le
    _ = 1 / 12 := by norm_num

theorem dressRow_meas (s : ℝ) : Measurable (dressRow s) :=
  (profile_meas.div measurable_id).mul (measurable_const.div (measurable_const.add mass_meas))

theorem dressRow_int (hs : 0 < s) : Integrable (dressRow s) μ := by
  refine (integrable_const (1 / 12)).mono' (dressRow_meas s).aestronglyMeasurable ?_
  filter_upwards [inside] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (dressRow_bound hs hu).1]
  exact (dressRow_bound hs hu).2

theorem dressing_eq (s : ℝ) : dressing s = 4 * ∫ u, dressRow s u ∂μ := rfl

/-- The cut integrand lies between zero and the full one. -/
theorem cut_bound (hτ : τ ∈ J) (hs : 0 < s) (hu : u ∈ J) :
    0 ≤ ramp τ u * gap (mass u) (mass τ) s ∧
      ramp τ u * gap (mass u) (mass τ) s ≤ dressRow s u := by
  rcases ramp_cases hτ u with h | ⟨h, hm⟩
  · rw [h, zero_mul]
    exact ⟨le_rfl, (dressRow_bound hs hu).1⟩
  have h₁ := gap_nn hs (mass_pos hu) hm
  refine ⟨mul_nonneg (ramp_nn hu τ) h₁, ?_⟩
  rw [h, dressRow]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (profile_nn u) hu.1.le)
  have := mass_pos hτ
  exact sub_le_self _ (by positivity)

theorem cut_meas (τ s : ℝ) : Measurable fun u => ramp τ u * gap (mass u) (mass τ) s :=
  (ramp_meas τ).mul (gap_meas mass_meas measurable_const _)

theorem dressed_bound (hτ : τ ∈ J) (hs : 0 < s) : 0 ≤ dressed τ s ∧ dressed τ s ≤ dressing s := by
  have hb : ∀ᵐ u ∂μ, 0 ≤ ramp τ u * gap (mass u) (mass τ) s ∧
      ramp τ u * gap (mass u) (mass τ) s ≤ dressRow s u := by
    filter_upwards [inside] with u hu using cut_bound hτ hs hu
  have hi : Integrable (fun u => ramp τ u * gap (mass u) (mass τ) s) μ := by
    refine (dressRow_int hs).mono' (cut_meas τ s).aestronglyMeasurable ?_
    filter_upwards [hb] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact hu.2
  refine ⟨mul_nonneg (by norm_num) (integral_nonneg_of_ae (hb.mono fun _ h => h.1)), ?_⟩
  exact mul_le_mul_of_nonneg_left
    (integral_mono_ae hi (dressRow_int hs) (hb.mono fun _ h => h.2)) (by norm_num)

theorem small_range : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ∈ J :=
  Ioo_mem_nhdsGT zero_lt_one

theorem mass_tends : Tendsto mass (𝓝[>] (0 : ℝ)) atTop := by
  have h : Tendsto (fun z : ℝ => z ^ 4) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using pow_pos hz 4⟩
    simpa using ((continuous_pow 4).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact (tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop (by norm_num : (0 : ℝ) < 4)

theorem dressed_tends (hs : 0 < s) :
    Tendsto (fun τ => dressed τ s) (𝓝[>] 0) (𝓝 (dressing s)) := by
  rw [dressing_eq]
  refine Tendsto.const_mul 4 (tendsto_integral_filter_of_dominated_convergence (dressRow s)
    (.of_forall fun τ => (cut_meas τ s).aestronglyMeasurable) ?_ (dressRow_int hs) ?_)
  · filter_upwards [small_range] with τ hτ
    filter_upwards [inside] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (cut_bound hτ hs hu).1]
    exact (cut_bound hτ hs hu).2
  filter_upwards [inside] with u hu
  have h₁ : Tendsto (fun τ => 1 / (s + mass τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_atTop_add_const_left _ s mass_tends).const_div_atTop 1
  have h₂ : Tendsto (fun τ => profile 1 u / u * (1 / (s + mass u) - 1 / (s + mass τ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (dressRow s u)) := by
    simpa only [sub_zero, dressRow] using (h₁.const_sub (1 / (s + mass u))).const_mul
      (profile 1 u / u)
  refine h₂.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hu.1] with τ hτ
  rw [ramp, indicator_of_mem (show u ∈ Ioc τ 1 from ⟨hτ.2, hu.2.le⟩), gap]

theorem error_tends : Tendsto (fun τ => 8 * width / 9 * τ ^ 2 *
    (1 + log (1 / τ) + log (1 / τ) ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h₀ : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ : Tendsto (fun τ : ℝ => log τ * τ) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h := ((((h₀.pow 2).sub (h₁.mul h₀)).add (h₁.pow 2)).const_mul (8 * width / 9))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    add_zero] at h
  refine h.congr fun τ => ?_
  rw [one_div, log_inv]
  ring

/-- The complete value is the limit of the regulated spectral integrals. -/
theorem spectral_limit (h : Steps) : Tendsto (fun τ =>
    (∫ z in quadrant, rho z.1 z.2 * (dressed τ z.1 * dressed τ z.2)) / 8) (𝓝[>] (0 : ℝ))
      (𝓝 Twin.result) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ error_tends
  filter_upwards [small_range] with τ hτ
  rw [Real.dist_eq, abs_sub_comm]
  exact (spectral_cut h hτ).2

theorem quadrant_pos : ∀ᵐ z : ℝ × ℝ ∂volume.restrict quadrant, 0 < z.1 ∧ 0 < z.2 :=
  ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

/-- **The spectral formula without a cutoff**, under absolute integrability. -/
theorem spectral (h : Steps) (hi : IntegrableOn
    (fun z : ℝ × ℝ => rho z.1 z.2 * (dressing z.1 * dressing z.2)) quadrant) :
    Twin.result =
      (∫ z in quadrant, rho z.1 z.2 * (dressing z.1 * dressing z.2)) / 8 := by
  refine tendsto_nhds_unique (spectral_limit h) (Tendsto.div_const ?_ 8)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.norm ?_
  · filter_upwards [small_range] with τ hτ using (spectral_cut h hτ).1.aestronglyMeasurable
  · filter_upwards [small_range] with τ hτ
    filter_upwards [quadrant_pos] with z hz
    obtain ⟨a₀, a₁⟩ := dressed_bound hτ hz.1
    obtain ⟨b₀, b₁⟩ := dressed_bound hτ hz.2
    rw [norm_mul, norm_mul (rho z.1 z.2) (dressing z.1 * dressing z.2)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (rho z.1 z.2))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg a₀ b₀),
      abs_of_nonneg (mul_nonneg (a₀.trans a₁) (b₀.trans b₁))]
    exact mul_le_mul a₁ b₁ b₀ (a₀.trans a₁)
  filter_upwards [quadrant_pos] with z hz
  exact ((dressed_tends hz.1).mul (dressed_tends hz.2)).const_mul _
end
end QED.ChainPilot.Twin.Space
end
