/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceJoin
public import QED.FourLoop.SetTwoB.TwinTrimSquare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The complete value from the spectral density with an explicit cutoff

Photon masses above the cutoff are removed and the remaining ones are subtracted at the cutoff.
The error is bounded by the estimate for the regulated values, so no decay of the spectral density
is needed. If the density is absolutely integrable against the two dressed photons, the cutoff can
be removed.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainPilot.Same.Folded
open QFT.Corner (J μ square inside both)
namespace QED.ChainPilot.Twin.Space
noncomputable section
open Line (width width_nn box)
open Trim (profile_le)
variable {s t a x b y τ u v : ℝ}

/-! ### Resolvent differences -/

theorem gap_nn (hs : 0 < s) (ha : 0 < a) (hx : a ≤ x) : 0 ≤ gap a x s :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))

theorem gap_pos (hs : 0 < s) (ha : 0 < a) (hx : a < x) : 0 < gap a x s :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) (by linarith))

theorem gap_anti (hs : 0 < s) (ha : 0 < a) (hb : a ≤ b) : gap b x s ≤ gap a x s :=
  sub_le_sub_right (one_div_le_one_div_of_le (by linarith) (by linarith)) _

/-- The spectral weight of one vacuum polarization above the lower limit `τ`. -/
def ramp (τ u : ℝ) : ℝ := (Ioc τ 1).indicator (fun u => profile 1 u / u) u

/-- The photon with one vacuum polarization, cut at the squared mass `mass τ`. -/
def dressed (τ s : ℝ) : ℝ := 4 * ∫ u, ramp τ u * gap (mass u) (mass τ) s ∂μ

/-- The photon with one vacuum polarization. -/
def dressing (s : ℝ) : ℝ := 4 * ∫ u, profile 1 u / u * (1 / (s + mass u)) ∂μ

theorem profile_nn (u : ℝ) : 0 ≤ profile 1 u := positive_profile le_rfl u

theorem profile_meas : Measurable (profile 1) := (profile_suitable le_rfl).measurable

theorem mass_meas : Measurable mass := by unfold mass; fun_prop

theorem ramp_meas (τ : ℝ) : Measurable (ramp τ) :=
  (profile_meas.div measurable_id).indicator measurableSet_Ioc

theorem ramp_nn (hu : u ∈ J) (τ : ℝ) : 0 ≤ ramp τ u := by
  rw [ramp]
  by_cases h : u ∈ Ioc τ 1
  · rw [indicator_of_mem h]
    exact div_nonneg (profile_nn u) hu.1.le
  · rw [indicator_of_notMem h]

theorem ramp_le (hu : u ∈ J) (τ : ℝ) :
    ramp τ u ≤ 1 / 3 * Moments.clip τ 1 (fun x => x⁻¹) u := by
  rw [ramp, Moments.clip]
  by_cases h : u ∈ Ioc τ 1
  · rw [indicator_of_mem h, indicator_of_mem h, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (profile_le hu))
      (inv_nonneg.mpr hu.1.le)
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

theorem ramp_bound (hτ : τ ∈ J) (hu : u ∈ J) : ramp τ u ≤ 1 / 3 * τ⁻¹ := by
  refine (ramp_le hu τ).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Moments.clip]
  by_cases h : u ∈ Ioc τ 1
  · rw [indicator_of_mem h]
    exact inv_anti₀ hτ.1 h.1.le
  · rw [indicator_of_notMem h]
    exact inv_nonneg.mpr hτ.1.le

theorem ramp_int (hτ : τ ∈ J) : Integrable (ramp τ) μ := by
  refine (integrable_const (1 / 3 * τ⁻¹)).mono' (ramp_meas τ).aestronglyMeasurable ?_
  filter_upwards [inside] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nn hu τ)]
  exact ramp_bound hτ hu

theorem ramp_size (hτ : τ ∈ J) : ∫ u, ramp τ u ∂μ ≤ log (1 / τ) / 3 := by
  have h := (Moments.reciprocal hτ.1 hτ.2.le le_rfl).mul (1 / 3)
  refine (integral_mono_ae (ramp_int hτ) h.1 ?_).trans_eq (h.2.trans (by ring))
  filter_upwards [inside] with u hu
  exact ramp_le hu τ

theorem ramp_size_nn (τ : ℝ) : 0 ≤ ∫ u, ramp τ u ∂μ :=
  integral_nonneg_of_ae (by filter_upwards [inside] with u hu using ramp_nn hu τ)

/-- Below the cutoff the weight vanishes; above it the photon mass is below the cutoff mass. -/
theorem ramp_cases (hτ : τ ∈ J) (u : ℝ) :
    ramp τ u = 0 ∨ (ramp τ u = profile 1 u / u ∧ mass u ≤ mass τ) := by
  rw [ramp]
  by_cases h : u ∈ Ioc τ 1
  · exact .inr ⟨indicator_of_mem h _, div_le_div_of_nonneg_left (by norm_num)
      (pow_pos hτ.1 4) (pow_le_pow_left₀ hτ.1.le h.1.le 4)⟩
  · exact .inl (indicator_of_notMem h _)

theorem mass_large (hτ : τ ∈ J) : 4 < mass τ := by
  rw [mass, lt_div_iff₀ (pow_pos hτ.1 4)]
  exact mul_lt_of_lt_one_right (by norm_num) (pow_lt_one₀ hτ.1.le hτ.2 (by norm_num))

theorem mass_root (τ : ℝ) : √(mass τ) = 2 / τ ^ 2 := by
  rw [mass, Real.sqrt_div (by norm_num), Line.root_four, show τ ^ 4 = (τ ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

/-! ### Exchange of the spectral and the momentum integrals -/

/-- The integrand in the two spectral variables and the two photon squares. -/
def joint (τ : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ramp τ p.1.1 * gap (mass p.1.1) (mass τ) p.2.1 *
    (ramp τ p.1.2 * gap (mass p.1.2) (mass τ) p.2.2) * rho p.2.1 p.2.2

theorem gap_meas {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (x : ℝ) : Measurable fun z => gap (f z) x (g z) := by
  unfold gap
  fun_prop

theorem joint_int (h : Steps) (hτ : τ ∈ J) :
    Integrable (joint τ) (square.prod (volume.restrict quadrant)) := by
  have hm := mass_large hτ
  have hg := ((box_spectral h le_rfl hm.le le_rfl hm.le).1.comp_snd square)
  let q := fun u s => ramp τ u * (gap (mass u) (mass τ) s / gap 4 (mass τ) s)
  have hq : Measurable fun z : ℝ × ℝ => q z.1 z.2 :=
    ((ramp_meas τ).comp measurable_fst).mul
      ((gap_meas (mass_meas.comp measurable_fst) measurable_snd _).div
        (gap_meas measurable_const measurable_snd _))
  have hb (u s : ℝ) (hu : u ∈ J) (hs : 0 < s) : |q u s| ≤ 1 / 3 * τ⁻¹ := by
    have h₀ := gap_pos hs (by norm_num) hm
    rcases ramp_cases hτ u with he | ⟨-, he⟩
    · have hp := hτ.1
      simp only [q, he, zero_mul, abs_zero]
      positivity
    have h₁ := gap_nn hs (mass_pos hu) he
    rw [abs_of_nonneg (mul_nonneg (ramp_nn hu τ) (div_nonneg h₁ h₀.le))]
    exact (mul_le_of_le_one_right (ramp_nn hu τ) ((div_le_one h₀).mpr
      (gap_anti hs (by norm_num) (supported hu)))).trans (ramp_bound hτ hu)
  have hr : ∀ᵐ p ∂square.prod (volume.restrict quadrant),
      (p.1.1 ∈ J ∧ p.1.2 ∈ J) ∧ 0 < p.2.1 ∧ 0 < p.2.2 := by
    have h₂ : ∀ᵐ w ∂volume.restrict quadrant, 0 < w.1 ∧ 0 < w.2 :=
      ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    exact (Measure.quasiMeasurePreserving_fst.ae both).and
      (Measure.quasiMeasurePreserving_snd.ae h₂)
  refine (hg.bdd_mul (f := fun p => q p.1.1 p.2.1 * q p.1.2 p.2.2)
    (c := 1 / 3 * τ⁻¹ * (1 / 3 * τ⁻¹)) ?_ ?_).congr ?_
  · exact ((hq.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).mul (hq.comp ((measurable_snd.comp
        measurable_fst).prodMk (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
  · filter_upwards [hr] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb _ _ hp.1.1 hp.2.1) (hb _ _ hp.1.2 hp.2.2) (abs_nonneg _)
      ((abs_nonneg _).trans (hb _ _ hp.1.1 hp.2.1))
  · filter_upwards [hr] with p hp
    have h₁ := (gap_pos hp.2.1 (by norm_num) hm).ne'
    have h₂ := (gap_pos hp.2.2 (by norm_num) hm).ne'
    simp only [joint, q]
    field_simp

/-- The spectral average of the regulated values. -/
def boxed (τ : ℝ) (z : ℝ × ℝ) : ℝ :=
  ramp τ z.1 * ramp τ z.2 * (8 * box (mass z.1) (mass z.2) (mass τ) (mass τ))

theorem joint_first (h : Steps) (hτ : τ ∈ J) {z : ℝ × ℝ} (hz : z.1 ∈ J ∧ z.2 ∈ J) :
    2 * ∫ w in quadrant, joint τ (z, w) = boxed τ z := by
  have he : (fun w : ℝ × ℝ => joint τ (z, w)) = fun w => ramp τ z.1 * ramp τ z.2 *
      (rho w.1 w.2 * (gap (mass z.1) (mass τ) w.1 * gap (mass z.2) (mass τ) w.2)) := by
    funext w
    simp only [joint]
    ring
  rw [he, integral_const_mul, boxed]
  rcases ramp_cases hτ z.1 with h₁ | ⟨-, h₁⟩
  · simp [h₁]
  rcases ramp_cases hτ z.2 with h₂ | ⟨-, h₂⟩
  · simp [h₂]
  rw [(box_spectral h (supported hz.1) h₁ (supported hz.2) h₂).2]
  ring

theorem joint_second (τ : ℝ) (w : ℝ × ℝ) :
    ∫ z, joint τ (z, w) ∂square = rho w.1 w.2 * (dressed τ w.1 * dressed τ w.2) / 16 := by
  simp only [joint]
  rw [integral_mul_const, integral_prod_mul (fun u => ramp τ u * gap (mass u) (mass τ) w.1)
    (fun u => ramp τ u * gap (mass u) (mass τ) w.2), dressed, dressed]
  ring

theorem boxed_value (h : Steps) (hτ : τ ∈ J) :
    Integrable (boxed τ) square ∧
      IntegrableOn (fun z => rho z.1 z.2 * (dressed τ z.1 * dressed τ z.2)) quadrant ∧
      ∫ z, boxed τ z ∂square =
        (∫ z in quadrant, rho z.1 z.2 * (dressed τ z.1 * dressed τ z.2)) / 8 := by
  have hi := joint_int h hτ
  have he : (fun z => 2 * ∫ w in quadrant, joint τ (z, w)) =ᵐ[square] boxed τ := by
    filter_upwards [both] with z hz using joint_first h hτ hz
  refine ⟨(hi.integral_prod_left.const_mul 2).congr he, ?_, ?_⟩
  · refine (hi.integral_prod_right.const_mul 16).congr (.of_forall fun w => ?_)
    simp only [joint_second]
    ring
  rw [← integral_congr_ae he, integral_const_mul, ← integral_prod _ hi, integral_prod_symm _ hi]
  simp only [joint_second, integral_div]
  ring

/-- Removing the cutoff from the regulated values. -/
theorem boxed_error (h : Steps) (hτ : τ ∈ J) :
    |Trim.truncated τ - ∫ z, boxed τ z ∂square| ≤ 8 * width / 9 * τ ^ 2 * log (1 / τ) ^ 2 := by
  have hr : ∀ z : ℝ × ℝ, z.1 ∈ J ∧ z.2 ∈ J →
      Trim.keep τ z = ramp τ z.1 * ramp τ z.2 * (8 * Line.limit (mass z.1) (mass z.2)) := by
    intro z hz
    rw [Trim.keep, ramp, ramp]
    by_cases h₁ : z.1 ∈ Ioc τ 1
    · by_cases h₂ : z.2 ∈ Ioc τ 1
      · rw [indicator_of_mem (show z ∈ Ioc τ 1 ×ˢ Ioc τ 1 from ⟨h₁, h₂⟩), indicator_of_mem h₁,
          indicator_of_mem h₂, Trim.main, test, kernel]
        have := hz.1.1.ne'
        have := hz.2.1.ne'
        field_simp
      · rw [indicator_of_notMem (show z ∉ Ioc τ 1 ×ˢ Ioc τ 1 from fun k => h₂ k.2),
          indicator_of_notMem h₂, mul_zero, zero_mul]
    · rw [indicator_of_notMem (show z ∉ Ioc τ 1 ×ˢ Ioc τ 1 from fun k => h₁ k.1),
        indicator_of_notMem h₁, zero_mul, zero_mul]
  have hw := width_nn
  have hb : ∀ᵐ z ∂square, ‖Trim.keep τ z - boxed τ z‖ ≤
      8 * width * τ ^ 2 * (ramp τ z.1 * ramp τ z.2) := by
    filter_upwards [both] with z hz
    rw [hr z hz, boxed, ← mul_sub, ← mul_sub, Real.norm_eq_abs, abs_mul (_ * _), abs_mul 8,
      abs_of_nonneg (mul_nonneg (ramp_nn hz.1 τ) (ramp_nn hz.2 τ)),
      abs_of_pos (show (0 : ℝ) < 8 by norm_num), abs_sub_comm]
    have hk := Line.box_error (mass_pos hz.1) (mass_pos hz.2) (mass_large hτ).le le_rfl le_rfl
    rw [mass_root τ] at hk
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (by norm_num))
      (mul_nonneg (ramp_nn hz.1 τ) (ramp_nn hz.2 τ))).trans_eq ?_
    have := hτ.1.ne'
    field_simp
  have hi : Integrable (fun z : ℝ × ℝ => 8 * width * τ ^ 2 * (ramp τ z.1 * ramp τ z.2)) square :=
    ((ramp_int hτ).mul_prod (ramp_int hτ)).const_mul _
  rw [Trim.truncated, ← integral_sub (Trim.keep_int τ) (boxed_value h hτ).1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi hb).trans ?_
  rw [integral_const_mul, integral_prod_mul (ramp τ) (ramp τ)]
  have hs := ramp_size hτ
  have hn := ramp_size_nn τ
  calc _ ≤ 8 * width * τ ^ 2 * (log (1 / τ) / 3 * (log (1 / τ) / 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hs hs hn (hn.trans hs)) (by positivity)
    _ = _ := by ring

/-- **The complete value with an explicit cutoff.** The regulated spectral integral converges
absolutely, and its distance from the value of the six diagrams is bounded by the square of the
cutoff variable up to logarithms. -/
theorem spectral_cut (h : Steps) (hτ : τ ∈ J) :
    IntegrableOn (fun z => rho z.1 z.2 * (dressed τ z.1 * dressed τ z.2)) quadrant ∧
      |Twin.result - (∫ z in quadrant, rho z.1 z.2 * (dressed τ z.1 * dressed τ z.2)) / 8| ≤
        8 * width / 9 * τ ^ 2 * (1 + log (1 / τ) + log (1 / τ) ^ 2) := by
  obtain ⟨-, hi, he⟩ := boxed_value h hτ
  refine ⟨hi, ?_⟩
  rw [← he]
  refine (abs_sub_le _ (Trim.truncated τ) _).trans
    ((add_le_add (Trim.bound hτ) (boxed_error h hτ)).trans_eq ?_)
  ring
end
end QED.ChainPilot.Twin.Space
end
