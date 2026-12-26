/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Kernel
public import QED.ChainProof.SetCRegDispShellKer
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The shell value and the shell slope in the variable of the share formulas

With `K = m² x² / (1 - x)` the radial integrals at the mass shell are the functionals `seShellVal`
and `seShellSlope` of the photon function; the slope contains in addition half of the full tail
`∫₀^∞ R`, which comes from the longitudinal part of the photon.
-/

@[expose] public section
open MeasureTheory Set Real Filter Topology
open QED.ChainProof.SetCRegDisp QED.TwoLoop.UnitVPLink
namespace QED.FourLoop.Shares
noncomputable section

variable {m K x : ℝ} {R : ℝ → ℝ}

/-- The inverse of `x ↦ m² x² / (1 - x)`. -/
def fraction (m K : ℝ) := (√(K^2+4*m^2*K)-K)/(2*m^2)

theorem fraction_measurable (m : ℝ) : Measurable (fraction m) := by
  unfold fraction
  fun_prop

theorem fraction_pos (hm : 0 < m) (hK : 0 < K) : 0 < fraction m K := by
  have h : K < √(K^2+4*m^2*K) := lt_sqrt_of_sq_lt (by have : 0 < 4*m^2*K := by positivity
                                                      linarith)
  exact div_pos (by linarith) (by positivity)

theorem fraction_lt (hm : 0 < m) (hK : 0 < K) : fraction m K < 1 := by
  rw [fraction,div_lt_one (by positivity)]
  have h : √(K^2+4*m^2*K) < K+2*m^2 := (sqrt_lt' (by positivity)).mpr (by nlinarith [pow_pos hm 4])
  linarith

theorem root_eq (hm : 0 < m) : √(K^2+4*m^2*K) = K+2*m^2*fraction m K := by
  rw [fraction]
  field_simp
  ring

theorem fraction_quad (hm : 0 < m) (hK : 0 < K) :
    K*(1-fraction m K) = m^2*fraction m K^2 := by
  have h := sq_sqrt (show 0 ≤ K^2+4*m^2*K by positivity)
  rw [root_eq hm] at h
  have hh : (4*m^2)*(K*(1-fraction m K)) = (4*m^2)*(m^2*fraction m K^2) := by linear_combination -h
  exact mul_left_cancel₀ (by positivity) hh

theorem arg_fraction (hm : 0 < m) (hK : 0 < K) : shellArg m (fraction m K) = K := by
  have h1 := fraction_lt hm hK
  have h := fraction_quad hm hK
  have : 1-fraction m K ≠ 0 := by linarith
  rw [shellArg,photonVar,← mul_div_assoc,div_eq_iff this]
  exact h.symm

theorem fraction_arg (hm : 0 < m) (hx : x ∈ Ioo (0:ℝ) 1) : fraction m (shellArg m x) = x := by
  have h1 : 0 < 1-x := by linarith [hx.2]
  have h0 := hx.1
  have hs : √(shellArg m x^2+4*m^2*shellArg m x) = m^2*x*(2-x)/(1-x) := by
    rw [sqrt_eq_iff_mul_self_eq (by unfold shellArg photonVar; positivity)
      (div_nonneg (mul_nonneg (by positivity) (by linarith)) h1.le)]
    unfold shellArg photonVar
    field_simp
    ring
  rw [fraction,hs]
  unfold shellArg photonVar
  field_simp
  ring

theorem arg_pos (hm : 0 < m) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < shellArg m x := by
  have h1 : 0 < 1-x := by linarith [hx.2]
  have h0 := hx.1
  unfold shellArg photonVar
  positivity

theorem arg_deriv (m : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (shellArg m) (m^2*(x*(2-x)/(1-x)^2)) x := by
  have h1 : 1-x ≠ 0 := by linarith [hx.2]
  have h := ((hasDerivAt_pow 2 x).div ((hasDerivAt_id x).const_sub 1) h1).const_mul (m^2)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem arg_mono (hm : 0 < m) : StrictMonoOn (shellArg m) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx => (arg_deriv m hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(arg_deriv m hx).deriv]
  have h1 : 0 < 1-x := by linarith [hx.2]
  have h2 : 0 < 2-x := by linarith [hx.2]
  have h0 := hx.1
  positivity

theorem arg_image (hm : 0 < m) : shellArg m '' Ioo 0 1 = Ioi 0 := by
  ext K
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact arg_pos hm hx
  · intro hK
    exact ⟨fraction m K,⟨fraction_pos hm hK,fraction_lt hm hK⟩,arg_fraction hm hK⟩

theorem arg_lt (hm : 0 < m) (hx : x ∈ Ioo (0:ℝ) 1) (hK : 0 < K) :
    shellArg m x < K ↔ x < fraction m K := by
  have h := (arg_mono hm).lt_iff_lt hx ⟨fraction_pos hm hK,fraction_lt hm hK⟩
  rwa [arg_fraction hm hK] at h

/-! ### Kernels at the shell -/

theorem gap_shell (m K : ℝ) : gap m (-m) K = K := by unfold gap; ring

theorem cut_shell (hm : 0 < m) : cut m (-m) K = K+2*m^2*fraction m K := by
  rw [cut,gap_shell,neg_sq,root_eq hm]

theorem flip_shell (hm : 0 < m) (hK : 0 < K) : flip m (-m) K = fraction m K/(2*K) := by
  have h := fraction_quad hm hK
  have h0 := fraction_pos hm hK
  rw [flip,gap_shell,cut_shell hm,inv_eq_one_div,div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2*h

theorem kappa_shell (hm : 0 < m) (hK : 0 < K) :
    kappa m (-m) K = -m*(fraction m K+fraction m K^2/2) := by
  rw [kappa,flip_shell hm hK,gap_shell]
  field_simp
  ring

theorem kappaD_shell (hm : 0 < m) (hK : 0 < K) :
    kappaD m (-m) K = 2*(1+fraction m K)*(1-fraction m K)^2/(2-fraction m K) -
      (fraction m K-fraction m K^2/2) + 1/2 := by
  have h := fraction_quad hm hK
  have h0 := fraction_pos hm hK
  have h1 : 0 < 1-fraction m K := by linarith [fraction_lt hm hK]
  have h2 : 0 < 2-fraction m K := by linarith
  have hk : K = m^2*fraction m K^2/(1-fraction m K) := by
    rw [eq_div_iff h1.ne']
    exact h
  have hc : cut m (-m) K = m^2*fraction m K*(2-fraction m K)/(1-fraction m K) := by
    rw [cut_shell hm,eq_div_iff h1.ne']
    linear_combination h
  rw [kappaD,flipD,flip_shell hm hK,gap_shell,hc]
  set y := fraction m K
  clear_value y
  subst hk
  field_simp
  ring

/-! ### Exchange of the two integrations -/

theorem tail_eq (R : ℝ → ℝ) (a : ℝ) : photonTail R a = ∫ K in Ioi a, R K := by
  have h := (measurePreserving_add_left volume a).setIntegral_preimage_emb
    (measurableEmbedding_addLeft a) R (Ioi a)
  rw [← h,photonTail]
  congr 2
  ext u
  simp

/-- The region between the two variables. -/
def wedge (m : ℝ) : Set (ℝ × ℝ) := {p | shellArg m p.1 < p.2}

theorem wedge_measurable (m : ℝ) : MeasurableSet (wedge m) :=
  measurableSet_lt ((measurable_shellArg m).comp measurable_fst) measurable_snd

theorem wedge_integrable (hR : IntegrableOn R (Ioi 0)) {w : ℝ → ℝ} (hw : Continuous w) :
    Integrable ((wedge m).indicator fun p : ℝ × ℝ => w p.1*R p.2)
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioi 0))) := by
  have hi : Integrable w (volume.restrict (Ioo 0 1)) :=
    (hw.integrableOn_Icc (a:=0) (b:=1)).mono_set Ioo_subset_Icc_self
  exact (hi.mul_prod hR).indicator (wedge_measurable m)

theorem tail_section (hm : 0 < m) (hx : x ∈ Ioo (0:ℝ) 1) (w : ℝ → ℝ) :
    ∫ K in Ioi (0:ℝ), (wedge m).indicator (fun p : ℝ × ℝ => w p.1*R p.2) (x,K) =
      w x*photonTail R (shellArg m x) := by
  have ha := arg_pos hm hx
  have he (K : ℝ) : (wedge m).indicator (fun p : ℝ × ℝ => w p.1*R p.2) (x,K) =
      (Ioi (shellArg m x)).indicator (fun K => w x*R K) K := by
    by_cases h : shellArg m x < K
    · rw [indicator_of_mem (show (x,K) ∈ wedge m from h),indicator_of_mem (show K ∈ Ioi _ from h)]
    · rw [indicator_of_notMem (show (x,K) ∉ wedge m from h),
        indicator_of_notMem (show K ∉ Ioi _ from h)]
  simp only [he]
  rw [setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,sup_eq_right.mpr ha.le,
    integral_const_mul,tail_eq]

/-- **Tails against a weight in `x` are moments of `R` in `K`.** -/
theorem tail_moment (hm : 0 < m) (hR : IntegrableOn R (Ioi 0)) {w W : ℝ → ℝ} (hw : Continuous w)
    (hW : ∀ x, HasDerivAt W (w x) x) (h0 : W 0 = 0) :
    IntervalIntegrable (fun x => w x*photonTail R (shellArg m x)) volume 0 1 ∧
    ∫ x in (0:ℝ)..1, w x*photonTail R (shellArg m x) = ∫ K in Ioi (0:ℝ), R K*W (fraction m K) := by
  have hi := wedge_integrable (m:=m) hR hw
  have hl : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)),
      ∫ K in Ioi (0:ℝ), (wedge m).indicator (fun p : ℝ × ℝ => w p.1*R p.2) (x,K) =
        w x*photonTail R (shellArg m x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using tail_section hm hx w
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hi.integral_prod_left.congr hl
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← integral_congr_ae hl,← integral_prod _ hi,integral_prod_symm _ hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun K hK => ?_
  have hK' : 0 < K := hK
  have h1 := fraction_lt hm hK'
  have h2 := fraction_pos hm hK'
  have he : ∀ x ∈ Ioo (0:ℝ) 1, (wedge m).indicator (fun p : ℝ × ℝ => w p.1*R p.2) (x,K) =
      (Iio (fraction m K)).indicator (fun x => w x*R K) x := by
    intro x hx
    have ha := arg_lt hm hx hK'
    by_cases h : shellArg m x < K
    · rw [indicator_of_mem (show (x,K) ∈ wedge m from h),
        indicator_of_mem (show x ∈ Iio _ from ha.mp h)]
    · rw [indicator_of_notMem (show (x,K) ∉ wedge m from h),
        indicator_of_notMem (show x ∉ Iio _ from fun hh => h (ha.mpr hh))]
  rw [setIntegral_congr_fun measurableSet_Ioo he,setIntegral_indicator measurableSet_Iio,
    Ioo_inter_Iio,min_eq_right h1.le,integral_mul_const,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le h2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hW x) (hw.intervalIntegrable _ _),
    h0,sub_zero,mul_comm]

/-- **Change of variables.** -/
theorem point_moment (hm : 0 < m) (hR : IntegrableOn R (Ioi 0)) :
    IntervalIntegrable (fun x => 2*m^2*x*(1+x)*R (shellArg m x)) volume 0 1 ∧
    ∫ x in (0:ℝ)..1, 2*m^2*x*(1+x)*R (shellArg m x) = ∫ K in Ioi (0:ℝ),
      R K*(2*(1+fraction m K)*(1-fraction m K)^2/(2-fraction m K)) := by
  let G := fun K => R K*(2*(1+fraction m K)*(1-fraction m K)^2/(2-fraction m K))
  have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (shellArg m) (m^2*(x*(2-x)/(1-x)^2)) (Ioo 0 1) x :=
    fun x hx => (arg_deriv m hx).hasDerivWithinAt
  have hj := (arg_mono hm).injOn
  have he : ∀ x ∈ Ioo (0:ℝ) 1, |m^2*(x*(2-x)/(1-x)^2)| • G (shellArg m x) =
      2*m^2*x*(1+x)*R (shellArg m x) := by
    intro x hx
    have h1 : 0 < 1-x := by linarith [hx.2]
    have h2 : 0 < 2-x := by linarith [hx.2]
    have h0 := hx.1
    simp only [G,fraction_arg hm hx,smul_eq_mul]
    rw [abs_of_pos (by positivity)]
    field_simp
  have hG : IntegrableOn G (Ioi 0) := by
    refine (hR.norm.mul_const 4).mono' (hR.aestronglyMeasurable.mul ?_) ?_
    · have := fraction_measurable m
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with K hK
      have h1 := fraction_lt hm hK
      have h2 := fraction_pos hm hK
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) (by linarith)),
        div_le_iff₀ (by linarith)]
      nlinarith [mul_pos h2 (sub_pos.mpr h1),sq_nonneg (1-fraction m K)]
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hj G
  have hv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hj G
  rw [arg_image hm] at hi hv
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (integrableOn_congr_fun he measurableSet_Ioo).mp (hi.mp hG)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← setIntegral_congr_fun measurableSet_Ioo he]
  exact hv.symm

/-- **The value at the shell.** -/
theorem radial_shell (hm : 0 < m) (hR : IntegrableOn R (Ioi 0)) :
    radial R m (-m) = -m*seShellVal R m := by
  have h := (tail_moment hm hR (w:=fun x => 1+x) (W:=fun x => x+x^2/2) (by fun_prop)
    (fun x => (((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
      (by norm_num))) (by norm_num)).2
  rw [seShellVal,h,← integral_const_mul,radial]
  refine setIntegral_congr_fun measurableSet_Ioi fun K hK => ?_
  simp only [kappa_shell hm hK]
  ring

/-- **The slope at the shell.** -/
theorem radialD_shell (hm : 0 < m) (hR : IntegrableOn R (Ioi 0)) :
    radialD R m (-m) = seShellSlope R m+photonTail R 0/2 := by
  have h1 := tail_moment hm hR (w:=fun x => 1-x) (W:=fun x => x-x^2/2) (by fun_prop)
    (fun x => (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
      (by norm_num))) (by norm_num)
  have h2 := point_moment hm hR
  have b (K : ℝ) (hK : 0 < K) : 0 < fraction m K ∧ fraction m K < 1 :=
    ⟨fraction_pos hm hK,fraction_lt hm hK⟩
  have hf := fraction_measurable m
  have hu {V : ℝ → ℝ} (hv : Measurable V) (hb : ∀ K, 0 < K → |V K| ≤ 4) :
      IntegrableOn (fun K => R K*V K) (Ioi 0) := by
    refine (hR.norm.mul_const 4).mono' (hR.aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with K hK
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb K hK) (norm_nonneg _)
  have i1 : IntegrableOn (fun K => R K*(fraction m K-fraction m K^2/2)) (Ioi 0) :=
    hu (by fun_prop) fun K hK => abs_le.mpr ⟨by nlinarith [b K hK],by nlinarith [b K hK]⟩
  have i2 : IntegrableOn (fun K => R K*(2*(1+fraction m K)*(1-fraction m K)^2/(2-fraction m K)))
      (Ioi 0) := by
    refine hu (by fun_prop) fun K hK => ?_
    obtain ⟨p,q⟩ := b K hK
    rw [abs_of_nonneg (div_nonneg (by positivity) (by linarith)),div_le_iff₀ (by linarith)]
    nlinarith [mul_pos p (sub_pos.mpr q),sq_nonneg (1-fraction m K)]
  have i3 : IntegrableOn (fun K => R K*(2*(1+fraction m K)*(1-fraction m K)^2/(2-fraction m K))-
      R K*(fraction m K-fraction m K^2/2)) (Ioi 0) := i2.sub i1
  rw [seShellSlope,intervalIntegral.integral_sub h2.1 h1.1,h1.2,h2.2,tail_eq,
    ← integral_sub i2 i1,← integral_div,← integral_add i3 (hR.div_const 2),radialD]
  refine setIntegral_congr_fun measurableSet_Ioi fun K hK => ?_
  simp only [kappaD_shell hm hK]
  ring

end
end QED.FourLoop.Shares
end
