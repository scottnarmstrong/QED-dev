/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Angle
public import QED.FourLoop.Shares.Polar
public import Mathlib.Analysis.Calculus.ParametricIntegral
import QED.DimReg.OneLoopBridgeNum
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The radial kernel of a one-loop self-energy at rest

An electron at rest with `p̸ = z`, `-m < z < 0`, and a photon function `Q(K)` of the Euclidean
photon momentum. The rest matrix element of the integrand is `Q(K) · rest m z K (i x₀)`. Its angular
average is `kappa m z K`, so the four-dimensional integral is `2π² ∫₀^∞ K Q(K) kappa m z K dK`. The
kernel and its `z`-derivative are bounded uniformly up to the mass shell `z = -m`, so value and
slope at the shell are the integrals of the kernels there.
-/

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace QED.FourLoop.Shares
noncomputable section

variable {m z K : ℝ} {R : ℝ → ℝ}

/-- `K + m² - z²`. -/
def gap (m z K : ℝ) := K+m^2-z^2
/-- `√(gap² + 4 z² K)`. -/
def cut (m z K : ℝ) := √(gap m z K^2+4*z^2*K)
def flip (m z K : ℝ) := (gap m z K+cut m z K)⁻¹

/-- The angular average of the rest matrix element. -/
def kappa (m z K : ℝ) :=
  K*flip m z K*(-(3*m+z)+z*(3*K-gap m z K)*flip m z K)

/-- The rest matrix element of the electron line between the photon ends, with photon energy `k`. -/
def rest (m z K : ℝ) (k : ℂ) : ℂ :=
  (-3*m*K-K*z+3*K*k+2*z*k^2)/(gap m z K+2*z*k)

theorem cut_sq (hK : 0 ≤ K) : cut m z K^2 = gap m z K^2+4*z^2*K := sq_sqrt (by positivity)

theorem cut_root (hK : 0 ≤ K) : cut m z K = root (gap m z K) (2*z*√K) := by
  rw [cut,root,mul_pow,mul_pow,sq_sqrt hK]
  norm_num

theorem rest_split {a k : ℂ} {K m z : ℂ} (hz : z ≠ 0) (hd : a+2*z*k ≠ 0) :
    (-3*m*K-K*z+3*K*k+2*z*k^2)/(a+2*z*k) =
      (-(3*m+z)*K+a*(a-3*K)/(2*z))*(a+2*z*k)⁻¹+(3*K-a)/(2*z)+k := by
  obtain ⟨d,h⟩ : ∃ d, d = a+2*z*k := ⟨_,rfl⟩
  have ha : a = d-2*z*k := by rw [h]; ring
  rw [← h] at hd ⊢
  rw [ha]
  field_simp
  ring

theorem angular (ha : 0 < gap m z K) (hz : z ≠ 0) (hK : 0 < K) :
    ∫ t in (0:ℝ)..π, (sin t^2) • rest m z K (Complex.I*((√K*cos t:ℝ):ℂ)) =
      ((π*kappa m z K:ℝ):ℂ) := by
  set a := gap m z K with hga
  have h := average ha (2*z*√K)
  rw [← cut_root hK.le] at h
  have hsq := cut_sq (m:=m) (z:=z) hK.le
  have hs : 0 ≤ cut m z K := sqrt_nonneg _
  have hden (t : ℝ) : (a:ℂ)+Complex.I*((2*z*√K*cos t:ℝ):ℂ) ≠ 0 := by
    intro hh
    have := congrArg Complex.re hh
    simp at this
    exact ha.ne' this
  have hz' : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have he (t : ℝ) : (sin t^2) • rest m z K (Complex.I*((√K*cos t:ℝ):ℂ)) =
      ((-(3*m+z)*K+a*(a-3*K)/(2*z):ℝ):ℂ) *
        (((sin t^2:ℝ):ℂ) * ((a:ℂ)+Complex.I*((2*z*√K*cos t:ℝ):ℂ))⁻¹) +
      (((3*K-a)/(2*z)*sin t^2:ℝ):ℂ) + Complex.I*((√K*(sin t^2*cos t):ℝ):ℂ) := by
    have hd := hden t
    have hk : (a:ℂ)+2*z*(Complex.I*((√K*cos t:ℝ):ℂ)) = (a:ℂ)+Complex.I*((2*z*√K*cos t:ℝ):ℂ) := by
      push_cast
      ring
    rw [Complex.real_smul,rest,← hga,rest_split hz' (hk ▸ hd),hk]
    push_cast
    ring
  have hc (t : ℝ) := hden t
  have i1 : Continuous fun t : ℝ => ((-(3*m+z)*K+a*(a-3*K)/(2*z):ℝ):ℂ) *
        (((sin t^2:ℝ):ℂ) * ((a:ℂ)+Complex.I*((2*z*√K*cos t:ℝ):ℂ))⁻¹) := by
    refine continuous_const.mul (Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) hc))
  have i2 : Continuous fun t : ℝ => (((3*K-a)/(2*z)*sin t^2:ℝ):ℂ) := by fun_prop
  have i3 : Continuous fun t : ℝ => Complex.I*((√K*(sin t^2*cos t):ℝ):ℂ) := by fun_prop
  have i4 : Continuous fun t : ℝ => ((-(3*m+z)*K+a*(a-3*K)/(2*z):ℝ):ℂ) *
        (((sin t^2:ℝ):ℂ) * ((a:ℂ)+Complex.I*((2*z*√K*cos t:ℝ):ℂ))⁻¹) +
      (((3*K-a)/(2*z)*sin t^2:ℝ):ℂ) := i1.add i2
  simp only [he]
  rw [intervalIntegral.integral_add (i4.intervalIntegrable _ _) (i3.intervalIntegrable _ _),
    intervalIntegral.integral_add (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,h,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_sin_sq,
    integral_sin_sq_mul_cos]
  simp only [sin_zero,cos_zero,sin_pi,cos_pi]
  have hj : 0 < a+cut m z K := by linarith
  have hx : (-(3*m+z)*K+a*(a-3*K)/(2*z))*(π/(a+cut m z K)) + (3*K-a)/(2*z)*(π/2) =
      π*kappa m z K := by
    rw [kappa,flip,← hga]
    field_simp
    linear_combination (3*K-a)*hsq
  rw [← hx]
  push_cast
  ring

/-! ### Bounds -/

/-- The kernel's derivative in `z`. -/
def flipD (m z K : ℝ) :=
  -(flip m z K^2*(-2*z+2*z*(2*K-gap m z K)/cut m z K))
def kappaD (m z K : ℝ) :=
  K*flipD m z K*(-(3*m+z)+z*(3*K-gap m z K)*flip m z K) +
  K*flip m z K*(-1+(3*K-gap m z K)*flip m z K+2*z^2*flip m z K+z*(3*K-gap m z K)*flipD m z K)

theorem cut_pos (hz : z ≠ 0) (hK : 0 < K) : 0 < cut m z K := sqrt_pos.mpr (by positivity)

theorem sum_pos (hz : z ≠ 0) (hK : 0 < K) : 0 < gap m z K+cut m z K := by
  have h : |gap m z K| < cut m z K := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg _) (by have : 0 < 4*z^2*K := by positivity
                                         linarith)
  linarith [(abs_lt.mp h).1]

theorem gap_deriv (m z K : ℝ) : HasDerivAt (fun z => gap m z K) (-2*z) z := by
  have h := ((hasDerivAt_pow 2 z).const_sub (K+m^2))
  refine h.congr_deriv ?_
  norm_num

theorem cut_deriv (hz : z ≠ 0) (hK : 0 < K) :
    HasDerivAt (fun z => cut m z K) (2*z*(2*K-gap m z K)/cut m z K) z := by
  have h := (((gap_deriv m z K).pow 2).add
    (((hasDerivAt_pow 2 z).const_mul 4).mul_const K)).sqrt
      (by have : 0 < 4*z^2*K := by positivity
          exact (by simp only [Pi.add_apply,Pi.pow_apply]; positivity))
  refine h.congr_deriv ?_
  have hc := (cut_pos (m:=m) hz hK).ne'
  simp only [Pi.add_apply,Pi.pow_apply]
  rw [show √(gap m z K^2+4*z^2*K) = cut m z K from rfl]
  field_simp
  norm_num
  ring

theorem flip_deriv (hz : z ≠ 0) (hK : 0 < K) :
    HasDerivAt (fun z => flip m z K) (flipD m z K) z := by
  refine (((gap_deriv m z K).add (cut_deriv hz hK)).inv (sum_pos hz hK).ne').congr_deriv ?_
  simp only [Pi.add_apply,flipD,flip,inv_pow]
  rw [neg_div,div_eq_inv_mul]

theorem kappa_deriv (hz : z ≠ 0) (hK : 0 < K) :
    HasDerivAt (fun z => kappa m z K) (kappaD m z K) z := by
  have hf := flip_deriv (m:=m) hz hK
  have h1 := hf.const_mul K
  have h2 : HasDerivAt (fun z => -(3*m+z)) (-1) z := ((hasDerivAt_id z).const_add (3*m)).neg
  have h3 : HasDerivAt (fun z => 3*K-gap m z K) (2*z) z :=
    ((gap_deriv m z K).const_sub (3*K)).congr_deriv (by ring)
  have h4 := ((hasDerivAt_id z).mul h3).mul hf
  refine (h1.mul (h2.add h4)).congr_deriv ?_
  simp only [Pi.add_apply,Pi.mul_apply,kappaD,id]
  ring

structure Near (m z : ℝ) : Prop where
  mass : 0 < m
  low : -m ≤ z
  high : z ≤ -(m/2)

theorem Near.ne (h : Near m z) : z ≠ 0 := by
  have := h.mass; have := h.high
  intro hz
  linarith

theorem Near.wide (h : Near m z) (K : ℝ) : K ≤ gap m z K := by
  have := h.mass; have := h.high; have := h.low
  unfold gap
  nlinarith

structure Small (m z K : ℝ) : Prop where
  pos : 0 < flip m z K
  one : K*flip m z K ≤ 1
  two : gap m z K*flip m z K ≤ 1
  square : K*flip m z K^2 ≤ 1/m^2
  deriv : |flipD m z K| ≤ 8*m*flip m z K^2

theorem Near.small (h : Near m z) (hK : 0 < K) : Small m z K := by
  have hm := h.mass
  have hg := h.wide K
  have hc := cut_pos (m:=m) h.ne hK
  have hs := sum_pos (m:=m) h.ne hK
  have hq := cut_sq (m:=m) (z:=z) hK.le
  have hz2 : m^2 ≤ 4*z^2 := by nlinarith [h.high,h.low]
  have hzm : |z| ≤ m := abs_le.mpr ⟨h.low,by linarith [h.high]⟩
  have hzk : 0 ≤ 4*z^2*K := by positivity
  have hga : gap m z K ≤ cut m z K := le_sqrt_of_sq_le (by linarith)
  have hp : 0 < flip m z K := inv_pos.mpr hs
  have hu : (gap m z K+cut m z K)*flip m z K = 1 := mul_inv_cancel₀ hs.ne'
  refine ⟨hp,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · rw [le_div_iff₀ (by positivity)]
    have : K*m^2 ≤ (gap m z K+cut m z K)^2 := by nlinarith
    calc K*flip m z K^2*m^2 = (K*m^2)*flip m z K^2 := by ring
      _ ≤ (gap m z K+cut m z K)^2*flip m z K^2 := by gcongr
      _ = 1 := by rw [← mul_pow,hu,one_pow]
  · rw [flipD,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : |2*z*(2*K-gap m z K)/cut m z K| ≤ 6*m := by
      rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,abs_mul,abs_mul,abs_two]
      have h2 : |2*K-gap m z K| ≤ 3*cut m z K := abs_le.mpr ⟨by linarith,by linarith⟩
      calc 2*|z| * |2*K-gap m z K| ≤ 2*m*(3*cut m z K) := by gcongr
        _ = _ := by ring
    calc _ ≤ |-2*z|+|2*z*(2*K-gap m z K)/cut m z K| := abs_add_le _ _
      _ ≤ 2*m+6*m := by
        gcongr
        rw [abs_mul,abs_neg,abs_two]
        linarith
      _ = _ := by ring

theorem Near.bend (h : Near m z) (hK : 0 < K) : |3*K-gap m z K| * flip m z K ≤ 4 := by
  have hs := h.small hK
  have hg := h.wide K
  have : |3*K-gap m z K| ≤ 3*K+gap m z K := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith [hs.pos,hs.one,hs.two]

theorem Near.outer (h : Near m z) (hK : 0 < K) :
    |-(3*m+z)+z*(3*K-gap m z K)*flip m z K| ≤ 8*m := by
  have hm := h.mass
  have hzm : |z| ≤ m := abs_le.mpr ⟨h.low,by linarith [h.high]⟩
  have hs := h.small hK
  have h1 : |z*(3*K-gap m z K)*flip m z K| ≤ m*4 := by
    rw [abs_mul,abs_mul,abs_of_pos hs.pos,mul_assoc]
    exact mul_le_mul hzm (h.bend hK) (mul_nonneg (abs_nonneg _) hs.pos.le) hm.le
  have h2 : |-(3*m+z)| ≤ 4*m := by
    rw [abs_neg]
    exact abs_le.mpr ⟨by linarith [h.low],by linarith [h.high]⟩
  exact (abs_add_le _ _).trans (by linarith)

theorem Near.bound (h : Near m z) (hK : 0 < K) : |kappa m z K| ≤ 8*m := by
  have hs := h.small hK
  have hm := h.mass
  rw [kappa,abs_mul,abs_of_pos (mul_pos hK hs.pos)]
  calc _ ≤ 1*(8*m) := mul_le_mul hs.one (h.outer hK) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem Near.slope (h : Near m z) (hK : 0 < K) : |kappaD m z K| ≤ 103 := by
  have hs := h.small hK
  have hm := h.mass
  have hzm : |z| ≤ m := abs_le.mpr ⟨h.low,by linarith [h.high]⟩
  have hb := h.bend hK
  have hsq : m*(K*flip m z K^2)*m ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hs.square (sq_nonneg m)
    rw [mul_one_div_cancel (by positivity)] at this
    linarith
  have hd : K*|flipD m z K| * m ≤ 8 := by
    calc K*|flipD m z K| * m ≤ K*(8*m*flip m z K^2)*m := by gcongr; exact hs.deriv
      _ = 8*(m*(K*flip m z K^2)*m) := by ring
      _ ≤ _ := by linarith
  have h1 : |K*flipD m z K*(-(3*m+z)+z*(3*K-gap m z K)*flip m z K)| ≤ 64 := by
    rw [abs_mul,abs_mul,abs_of_pos hK]
    calc _ ≤ K*|flipD m z K| * (8*m) := by gcongr; exact h.outer hK
      _ = 8*(K*|flipD m z K| * m) := by ring
      _ ≤ _ := by linarith
  have h2 : |K*flip m z K*(-1+(3*K-gap m z K)*flip m z K)| ≤ 5 := by
    rw [abs_mul,abs_of_pos (mul_pos hK hs.pos)]
    have : |-1+(3*K-gap m z K)*flip m z K| ≤ 5 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg,abs_one,abs_mul,abs_of_pos hs.pos]
      linarith
    calc _ ≤ 1*5 := mul_le_mul hs.one this (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h3 : |K*flip m z K*(2*z^2*flip m z K)| ≤ 2 := by
    have hz2 : z^2 ≤ m^2 := sq_le_sq' h.low (by linarith [h.high])
    have hp : 0 ≤ K*flip m z K^2 := by positivity
    rw [show K*flip m z K*(2*z^2*flip m z K) = 2*z^2*(K*flip m z K^2) by ring,
      abs_of_nonneg (by positivity)]
    calc _ ≤ 2*m^2*(K*flip m z K^2) := by gcongr
      _ = 2*(m*(K*flip m z K^2)*m) := by ring
      _ ≤ _ := by linarith
  have h4 : |K*flip m z K*(z*(3*K-gap m z K)*flipD m z K)| ≤ 32 := by
    rw [show K*flip m z K*(z*(3*K-gap m z K)*flipD m z K) =
      K*(z*(((3*K-gap m z K)*flip m z K)*flipD m z K)) by ring,abs_mul,abs_mul,abs_mul,abs_mul,
      abs_of_pos hK,abs_of_pos hs.pos]
    have h5 := mul_le_mul_of_nonneg_right hb (abs_nonneg (flipD m z K))
    have h6 := mul_le_mul hzm h5 (by have := hs.pos.le; positivity) hm.le
    calc _ ≤ K*(m*(4*|flipD m z K|)) := mul_le_mul_of_nonneg_left h6 hK.le
      _ = 4*(K*|flipD m z K| * m) := by ring
      _ ≤ _ := by linarith
  rw [kappaD,show K*flip m z K*(-1+(3*K-gap m z K)*flip m z K+2*z^2*flip m z K+
      z*(3*K-gap m z K)*flipD m z K) = K*flip m z K*(-1+(3*K-gap m z K)*flip m z K) +
      K*flip m z K*(2*z^2*flip m z K) + K*flip m z K*(z*(3*K-gap m z K)*flipD m z K) by ring]
  refine (abs_add_le _ _).trans ?_
  have := (abs_add_le (K*flip m z K*(-1+(3*K-gap m z K)*flip m z K) +
      K*flip m z K*(2*z^2*flip m z K)) (K*flip m z K*(z*(3*K-gap m z K)*flipD m z K)))
  have := abs_add_le (K*flip m z K*(-1+(3*K-gap m z K)*flip m z K))
      (K*flip m z K*(2*z^2*flip m z K))
  linarith

theorem flipD_continuous (hz : z ≠ 0) (hK : 0 < K) : ContinuousAt (fun z => flipD m z K) z := by
  have h1 := (flip_deriv (m:=m) hz hK).continuousAt
  have h2 := (gap_deriv m z K).continuousAt
  have h3 := (cut_deriv (m:=m) hz hK).continuousAt
  have h4 : ContinuousAt (fun z : ℝ => -2*z) z := by fun_prop
  have h5 : ContinuousAt (fun z : ℝ => 2*z) z := by fun_prop
  exact ((h1.pow 2).mul (h4.add ((h5.mul (continuousAt_const.sub h2)).div h3
    (cut_pos hz hK).ne'))).neg

theorem kappaD_continuous (hz : z ≠ 0) (hK : 0 < K) : ContinuousAt (fun z => kappaD m z K) z := by
  have h0 := flipD_continuous (m:=m) hz hK
  have h1 := (flip_deriv (m:=m) hz hK).continuousAt
  have h2 := (gap_deriv m z K).continuousAt
  have hi : ContinuousAt (fun z : ℝ => z) z := continuousAt_id
  have hc (c : ℝ) : ContinuousAt (fun _ : ℝ => c) z := continuousAt_const
  have hb := (hc (3*K)).sub h2
  exact (((hc K).mul h0).mul ((((hc (3*m)).add hi).neg).add ((hi.mul hb).mul h1))).add
    (((hc K).mul h1).mul ((((hc (-1)).add (hb.mul h1)).add
      (((hc 2).mul (hi.pow 2)).mul h1)).add ((hi.mul hb).mul h0)))

/-! ### The radial integral -/

/-- The radial integral of the photon function `R(K) = K Q(K)`. -/
def radial (R : ℝ → ℝ) (m z : ℝ) := ∫ K in Ioi (0:ℝ), R K*kappa m z K
def radialD (R : ℝ → ℝ) (m z : ℝ) := ∫ K in Ioi (0:ℝ), R K*kappaD m z K

theorem kappa_measurable (m z : ℝ) : Measurable (kappa m z) := by
  unfold kappa flip cut gap
  fun_prop

theorem kappaD_measurable (m z : ℝ) : Measurable (kappaD m z) := by
  unfold kappaD flipD flip cut gap
  fun_prop

variable (hR : IntegrableOn R (Ioi 0))
include hR

theorem radial_integrable (h : Near m z) : IntegrableOn (fun K => R K*kappa m z K) (Ioi 0) := by
  refine (hR.norm.mul_const (8*m)).mono'
    (hR.aestronglyMeasurable.mul (kappa_measurable m z).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with K hK
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.bound hK) (norm_nonneg _)

theorem radial_deriv (h : Near m z) (h1 : -m < z) (h2 : z < -(m/2)) :
    HasDerivAt (radial R m) (radialD R m z) z := by
  have hs : Ioo (-m) (-(m/2)) ∈ 𝓝 z := Ioo_mem_nhds h1 h2
  have hn (y : ℝ) (hy : y ∈ Ioo (-m) (-(m/2))) : Near m y := ⟨h.mass,hy.1.le,hy.2.le⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound:=fun K => ‖R K‖*103)
    (F:=fun z K => R K*kappa m z K) (F':=fun z K => R K*kappaD m z K) hs ?_
    (radial_integrable hR h) ?_ ?_ (hR.norm.mul_const _) ?_).2
  · exact Eventually.of_forall fun y =>
      hR.aestronglyMeasurable.mul (kappa_measurable m y).aestronglyMeasurable
  · exact hR.aestronglyMeasurable.mul (kappaD_measurable m z).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with K hK y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hn y hy).slope hK) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with K hK y hy
    exact (kappa_deriv (hn y hy).ne hK).const_mul _

omit hR in
theorem near_right (hm : 0 < m) : ∀ᶠ y in 𝓝[>] (-m), Near m y := by
  filter_upwards [Ioo_mem_nhdsGT (show -m < -(m/2) by linarith)] with y hy
  exact ⟨hm,hy.1.le,hy.2.le⟩

theorem radial_limit (hm : 0 < m) : Tendsto (radial R m) (𝓝[>] (-m)) (𝓝 (radial R m (-m))) := by
  have h0 : Near m (-m) := ⟨hm,le_rfl,by linarith⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun K => ‖R K‖*(8*m)) ?_ ?_
    (hR.norm.mul_const _) ?_
  · exact Eventually.of_forall fun y =>
      hR.aestronglyMeasurable.mul (kappa_measurable m y).aestronglyMeasurable
  · filter_upwards [near_right hm] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with K hK
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hy.bound hK) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with K hK
    exact ((kappa_deriv h0.ne hK).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul _

theorem radialD_limit (hm : 0 < m) :
    Tendsto (radialD R m) (𝓝[>] (-m)) (𝓝 (radialD R m (-m))) := by
  have h0 : Near m (-m) := ⟨hm,le_rfl,by linarith⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun K => ‖R K‖*103) ?_ ?_
    (hR.norm.mul_const _) ?_
  · exact Eventually.of_forall fun y =>
      hR.aestronglyMeasurable.mul (kappaD_measurable m y).aestronglyMeasurable
  · filter_upwards [near_right hm] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with K hK
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hy.slope hK) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with K hK
    exact ((kappaD_continuous h0.ne hK).tendsto.mono_left nhdsWithin_le_nhds).const_mul _

/-- **The one-sided slope at the shell is the integral of the slope kernel.** -/
theorem radial_right (hm : 0 < m) :
    HasDerivWithinAt (radial R m) (radialD R m (-m)) (Ici (-m)) (-m) := by
  have hd (y : ℝ) (hy : y ∈ Ioo (-m) (-(m/2))) : HasDerivAt (radial R m) (radialD R m y) y :=
    radial_deriv hR ⟨hm,hy.1.le,hy.2.le⟩ hy.1 hy.2
  have hs : Ioo (-m) (-(m/2)) ∈ 𝓝[>] (-m) := Ioo_mem_nhdsGT (by linarith)
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioo (-m) (-(m/2)))
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) ?_ hs ?_
  · exact (radial_limit hR hm).mono_left (nhdsWithin_mono _ fun y hy => hy.1)
  · refine (radialD_limit hR hm).congr' ?_
    filter_upwards [hs] with y hy using (hd y hy).deriv.symm

end
end QED.FourLoop.Shares
end
