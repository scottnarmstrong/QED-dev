module

public import QED.FourLoop.MuonTau.PhotonMixed
public import QED.FourLoop.SetTwo.HostMixReading

/-! Spectral lift with independent pole scale and mass subtraction. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open OrderNine (Regulated)
open ChainPilot.KS (Physical)
open ChainPilot.Marked.Coil.Panel.Ports.Single
open TraceLine
open SpectralLift
open QFT.Corner (μ J mass sigma rhoRoot lambdaRoot inside mass_lower mass_meas)
open Chain ChainProof.SetCK ChainProof.SetCRegDisp ChainProof.SetAKS
open ChainPilot

/-- The loop scale and the on-shell subtraction logarithm need not coincide. -/
def shiftedProfile (L z : ℝ) : ℝ := Insert.profile 1 z + (3/4)*(1-z^2)*L

theorem shiftedProfile_spec (L : ℝ) {z : ℝ} (hz : z ∈ J) :
    shiftedProfile L z = 2*z/(1-z^2) * ksSpecRho L z := by
  have h := Insert.profile_spec 1 hz
  unfold shiftedProfile
  rw [h, ksSpecRho, Real.log_one, ksSpecRho, ksRhoDm]
  have h₀ := hz.1
  have h₁ : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
  field_simp
  ring

theorem shiftedProfile_damped (L : ℝ) : Insert.Damped (shiftedProfile L) := by
  have hm : Measurable (shiftedProfile L) := by
    unfold shiftedProfile
    have hprof := Insert.profile_meas 1
    fun_prop
  refine ⟨hm, (Insert.spectral_size.1.add (integrable_const |L|)).mono'
    (((measurable_norm.comp hm).div (Real.continuous_sqrt.measurable.comp mass_meas)).aestronglyMeasurable) ?_⟩
  filter_upwards [inside] with z hz
  have hk : 0 ≤ 3/4*(1-z^2) := by nlinarith [hz.1,hz.2]
  have hl : 3/4*(1-z^2) ≤ 1 := by nlinarith
  have ht := Insert.mass_one hz
  have hh := Insert.profile_bound (s := 1) le_rfl hz
  rw [Real.log_one, add_zero] at hh
  rw [Real.norm_eq_abs, Insert.damp, abs_of_nonneg (by positivity), shiftedProfile]
  refine (div_le_div_of_nonneg_right (abs_add_le _ _) (zero_le_one.trans ht)).trans ?_
  rw [add_div, abs_mul, abs_of_nonneg hk]
  exact add_le_add hh ((div_le_self (by positivity) ht).trans
    (mul_le_of_le_one_left (abs_nonneg _) hl))

/-- The weighted pole integral of any damped profile. -/
def liftWeighted (P : Params) (s : ℝ) (w : ℝ → ℝ) :=
  SpectralLift.integral μ (fun z => w z / site s z) (site s) (poles P)

theorem liftWeighted_weight {s : ℝ} (hs : 1 ≤ s) {w : ℝ → ℝ}
    (hw : Insert.Damped w) : Integrable (fun z => w z / site s z) μ := by
  refine hw.2.mono' ((hw.1.div (site_meas s)).aestronglyMeasurable) ?_
  filter_upwards [inside] with z hz
  have hu : 4 ≤ site s z := Insert.supported hs hz
  have hl := mass_lower hz
  have h : Real.sqrt (mass z) ≤ site s z := by
    refine le_trans (b := mass z) (Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩) ?_
    · nlinarith
    · exact le_mul_of_one_le_left (by linarith) hs
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < site s z by linarith),Insert.damp]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr (by linarith)) h

theorem liftWeighted_fits {P : Params} (hp : Regulated P) {s : ℝ} (hs : 1 ≤ s)
    {w : ℝ → ℝ} (hw : Insert.Damped w) : Resolvent.Fits P (liftWeighted P s w) :=
  ⟨⟨_, (family hp).test (liftWeighted_weight hs hw) (site_meas _)⟩,
    (family hp).holomorphic (liftWeighted_weight hs hw) (site_meas _)⟩

theorem liftWeighted_axis {P : Params} (hp : Regulated P) {s : ℝ} (hs : 1 ≤ s)
    (w : ℝ → ℝ) {q : ℝ} (_hq : 0 ≤ q) :
    liftWeighted P s w ↑(P.m^2*q : ℝ) =
      ↑(strength P * ∫ z, w z * (q/(q + site s z)) ∂μ : ℝ) := by
  rw [← integral_const_mul]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := μ)
    (f := fun z => strength P * (w z * (q/(q + site s z)))))
  unfold liftWeighted SpectralLift.integral
  apply integral_congr_ae
  filter_upwards [inside] with z hz
  have h : 4 ≤ site s z := Insert.supported hs hz
  have hu : (site s z:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  simp only [poles,max_eq_right h,signal_eq hp,Complex.real_smul]
  change _ = Complex.ofReal (strength P * (w z * (q/(q + site s z))))
  push_cast
  field_simp

theorem liftWeighted_reading {P : Params} (hp : ChainPilot.KS.Physical P) {s : ℝ} (hs : 1 ≤ s)
    {w : ℝ → ℝ} (hw : Insert.Damped w) :
    Frame.formula P (liftWeighted P s w) = Insert.reg (Insert.outer P) s w (P.mγ,P.Λ) := by
  rw [liftWeighted,(family hp.toRegulated).commute (Frame.closed hp)
    (liftWeighted_weight hs hw) (site_meas _)]
  unfold Insert.reg
  apply integral_congr_ae
  filter_upwards [inside,avoid_site hs ((P.mγ/P.m)^2),avoid_site hs ((P.Λ/P.m)^2)]
    with z hz ha hb
  have h : 4 ≤ site s z := Insert.supported hs hz
  have ht := admitted hp.toRegulated h
  have h0 : site s z ≠ 0 := by linarith
  unfold poles
  rw [max_eq_right h,(Frame.closed hp).real (eligible hp.toRegulated ht) _,
    Frame.all_masses hp ht,Cubic.host_original hp.he hp.hm hp.hγ hp.hL h ha hb,
    ← mul_assoc,div_mul_cancel₀ _ h0]
  rfl

end QED.FourLoop.MuonTau

end

end
