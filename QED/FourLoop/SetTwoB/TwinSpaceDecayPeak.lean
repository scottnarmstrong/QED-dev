/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceDecayMean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The average of the inverse square of the common line

The average of `1 / |C|²` over the directions is at most `1 / (m |t - s|)`, where `m` is the
larger square, and near equal squares it is at most of order `1 / (m √|t - s|)`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Decay
noncomputable section
open RotMean AverageMean

variable {s t : ℝ} {F G P Q H : Letters → ℂ}

/-- The square of the sum of the two momenta. -/
def whole (x : Letters) : ℂ := x 0 + x 1 + x 2

/-- The real part of the common line. -/
def re₂ (s t : ℝ) (w : ℝ × ℝ × ℝ) : ℝ := (lineC (point s t w)).re
/-- The imaginary part of the common line. -/
def im₂ (s t : ℝ) (w : ℝ × ℝ × ℝ) : ℝ := (lineC (point s t w)).im

theorem whole_eq (s t : ℝ) (w : ℝ × ℝ × ℝ) : whole (point s t w) = (re₂ s t w : ℂ) :=
  square_real s t w

theorem im_eq (s t : ℝ) (w : ℝ × ℝ × ℝ) : im₂ s t w = 2 * (√s * cos w.1 + √t * cos w.2.1) := by
  simp only [im₂, lineC, point, Fin.isValue, Matrix.cons_val]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_re]
  ring

theorem sides_eq (s t : ℝ) (w : ℝ × ℝ × ℝ) :
    point s t w 3 + point s t w 4 = (im₂ s t w : ℂ) * Complex.I := by
  rw [im_eq]
  simp only [point, Fin.isValue, Matrix.cons_val]
  push_cast
  ring

theorem lineC_split (s t : ℝ) (w : ℝ × ℝ × ℝ) :
    lineC (point s t w) = (re₂ s t w : ℂ) + (im₂ s t w : ℂ) * Complex.I :=
  (Complex.re_add_im _).symm

theorem im_sq_le (hs : 0 < s) (ht : 0 < t) (w : ℝ × ℝ × ℝ) : im₂ s t w ^ 2 ≤ 4 * re₂ s t w := by
  have h₁ := sq_sqrt hs.le
  have h₂ := sq_sqrt ht.le
  have e : re₂ s t w - (√s * cos w.1 + √t * cos w.2.1) ^ 2 =
      (√s * sin w.1 + √t * sin w.2.1 * cos w.2.2) ^ 2 + (√t * sin w.2.1 * sin w.2.2) ^ 2 := by
    rw [re₂, lineC_re]
    linear_combination (-1 : ℝ) * h₁ - h₂ + (√s) ^ 2 * (-sin_sq_add_cos_sq w.1) +
      (√t) ^ 2 * (-sin_sq_add_cos_sq w.2.1) +
      (√t) ^ 2 * sin w.2.1 ^ 2 * (-sin_sq_add_cos_sq w.2.2)
  rw [im_eq]
  nlinarith [sq_nonneg (√s * sin w.1 + √t * sin w.2.1 * cos w.2.2),
    sq_nonneg (√t * sin w.2.1 * sin w.2.2)]

theorem norm_lineC_sq (s t : ℝ) (w : ℝ × ℝ × ℝ) :
    ‖lineC (point s t w)‖ ^ 2 = re₂ s t w ^ 2 + im₂ s t w ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, re₂, im₂]
  ring

theorem re_pos (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (w : ℝ × ℝ × ℝ) : 0 < re₂ s t w :=
  lineC_pos hs ht h w

theorem whole_ne (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (w : ℝ × ℝ × ℝ) :
    whole (point s t w) ≠ 0 := square_ne hs ht h w

theorem whole_cont (s t : ℝ) : Continuous fun w => whole (point s t w) :=
  ((point_cont s t 0).add (point_cont s t 1)).add (point_cont s t 2)

/-- The average of the inverse fourth power of the sum of the momenta. -/
theorem whole_sq (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    mean (fun x => (whole x ^ 2)⁻¹) s t = ((1 / (max s t * |t - s|) : ℝ) : ℂ) := by
  have hi : ∀ w, HasDerivAt (fun z : ℂ => ((s : ℂ) + t + z)⁻¹)
      (-(((s : ℂ) + t + point s t w 2) ^ 2)⁻¹) (point s t w 2) := fun w => by
    have := ((hasDerivAt_id (point s t w 2)).const_add ((s : ℂ) + t)).fun_inv
      (whole_ne hs ht h w)
    simpa [neg_div, one_div] using this
  have c2 : Continuous fun w => (whole (point s t w) ^ 2)⁻¹ :=
    ((whole_cont s t).pow 2).inv₀ fun w => pow_ne_zero 2 (whole_ne hs ht h w)
  have c1 : Continuous fun w => (whole (point s t w))⁻¹ :=
    (whole_cont s t).inv₀ (whole_ne hs ht h)
  have hc := chain_other (s := s) (t := t) (fun z => ((s : ℂ) + t + z)⁻¹)
    (fun z => -(((s : ℂ) + t + z) ^ 2)⁻¹) (fun _ => 1) hi c2.neg continuous_const
  have hp := plane₂ hs ht hc
  have hm := square_mean hs ht h
  have e : mean (fun x => (((t - s) ^ 2 : ℝ) : ℂ) * (whole x ^ 2)⁻¹ +
      (((s + t : ℝ) : ℂ) * (whole x)⁻¹ + (-2) * 1)) s t = 0 := by
    rw [← hp]
    refine mean_congr fun w => ?_
    have hw := whole_ne hs ht h w
    have h2 : point s t w 2 = whole (point s t w) - s - t := by
      rw [whole, point_zero, point_one]; ring
    have h3 : (s : ℂ) + t + point s t w 2 = whole (point s t w) := by
      rw [whole, point_zero, point_one]
    simp only [h3]
    rw [point_zero, point_one, h2]
    field_simp
    push_cast
    ring
  rw [mean_add (F := fun x => (((t - s) ^ 2 : ℝ) : ℂ) * (whole x ^ 2)⁻¹)
    (G := fun x => ((s + t : ℝ) : ℂ) * (whole x)⁻¹ + (-2) * 1) (continuous_const.mul c2)
      ((continuous_const.mul c1).add continuous_const),
    mean_add (F := fun x => ((s + t : ℝ) : ℂ) * (whole x)⁻¹) (G := fun _ => (-2) * 1)
      (continuous_const.mul c1) continuous_const, mean_mul, mean_mul, mean_mul (-2) (fun _ => 1),
    mean_one] at e
  change _ * mean (fun x => (whole x ^ 2)⁻¹) s t + (_ * mean (fun x => (x 0 + x 1 + x 2)⁻¹) s t +
    _) = 0 at e
  rw [hm] at e
  have hd : t - s ≠ 0 := sub_ne_zero.2 h.symm
  have hd' : (((t - s) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hd
  refine mul_left_cancel₀ hd' ?_
  have hr : (t - s) ^ 2 * (1 / (max s t * |t - s|)) = 2 - (s + t) * (1 / max s t) := by
    have ha : |t - s| ≠ 0 := abs_ne_zero.2 hd
    have hx : max s t ≠ 0 := (lt_max_of_lt_left hs).ne'
    rw [← sq_abs (t - s)]
    field_simp
    rcases le_total s t with h | h
    · rw [max_eq_right h, abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonpos (by linarith)]; ring
  rw [← Complex.ofReal_mul, hr]
  push_cast at e ⊢
  linear_combination e

/-- The logarithm of the common line over the fourth power of the sum of the momenta. -/
def curl (x : Letters) : ℂ := Complex.log (lineC x) * (whole x ^ 2)⁻¹

theorem curl_chain (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) : Chain s t curl
    (fun x => (lineC x)⁻¹ * (whole x ^ 2)⁻¹)
    (fun x => (lineC x)⁻¹ * (whole x ^ 2)⁻¹ -
      Complex.log (lineC x) * (2 * whole x) * ((whole x ^ 2) ^ 2)⁻¹) := by
  have hC (w : ℝ × ℝ × ℝ) : lineC (point s t w) ∈ Complex.slitPlane := .inl (lineC_pos hs ht h w)
  have hw (w : ℝ × ℝ × ℝ) := pow_ne_zero 2 (whole_ne hs ht h w)
  have cC := lineC_cont s t
  have cl : Continuous fun w => Complex.log (lineC (point s t w)) := cC.clog hC
  have ci : Continuous fun w => (lineC (point s t w))⁻¹ := cC.inv₀ (lineC_ne hs ht h)
  have cr := whole_cont s t
  have cj := (cr.pow 2).inv₀ hw
  have ck := ((cr.pow 2).pow 2).inv₀ fun w => pow_ne_zero 2 (hw w)
  refine ⟨cl.mul cj, ci.mul cj, (ci.mul cj).sub ((cl.mul (continuous_const.mul cr)).mul ck),
    fun a b c => ?_, fun a b c => ?_⟩
  · have h₁ := (lineC_first s t a b c).clog_real (hC _)
    have h₂ := (((inner_first s t a b c).const_add ((s : ℂ) + t)).fun_pow 2).fun_inv (hw (a, b, c))
    refine (h₁.fun_mul h₂).congr_deriv ?_
    simp only [whole, point_zero, point_one]
    push_cast
    ring
  · have h₁ := (lineC_last s t a b c).clog_real (hC _)
    have h₂ := (((inner_last s t a b c).const_add ((s : ℂ) + t)).fun_pow 2).fun_inv (hw (a, b, c))
    refine (h₁.fun_mul h₂).congr_deriv ?_
    simp only [whole, point_zero, point_one]
    push_cast
    ring

theorem lineC_flip (x : Letters) : lineC (RotMean.flip x) = lineC x := by
  simp only [lineC, RotMean.flip, Fin.isValue, Matrix.cons_val]; ring

theorem whole_flip (x : Letters) : whole (RotMean.flip x) = whole x := by
  simp only [whole, RotMean.flip, Fin.isValue, Matrix.cons_val]; ring

/-- The rotation of the fixed direction applied to the logarithm. -/
theorem curl_mean (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    mean (fun x => (4 * whole x + (x 3 + x 4) ^ 2) * ((lineC x)⁻¹ * (whole x ^ 2)⁻¹) +
      3 * (x 3 + x 4) * curl x) s t = 0 := by
  have half {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
      mean (fun x => (4 * x 0 + x 3 ^ 2) * ((lineC x)⁻¹ * (whole x ^ 2)⁻¹) +
        (2 * x 2 + x 3 * x 4) * ((lineC x)⁻¹ * (whole x ^ 2)⁻¹) + 3 * x 3 * curl x) s t = 0 := by
    have h₂ := curl_chain ht hs h.symm
    refine spin (F := curl) (P := fun x => (lineC x)⁻¹ * (whole x ^ 2)⁻¹)
      (H := fun x => (lineC x)⁻¹ * (whole x ^ 2)⁻¹) hs (curl_chain hs ht h) ?_
    have e : (fun x => curl (RotMean.flip x)) = curl := funext fun x => by
      simp only [curl, lineC_flip, whole_flip]
    simpa only [e, lineC_flip, whole_flip] using h₂
  have h₁ := half hs ht h
  have h₂ := half ht hs h.symm
  rw [mean_flip] at h₂
  simp only [curl, lineC_flip, whole_flip] at h₁ h₂
  have c := curl_chain hs ht h
  have c₀ := c.cont
  have c₁ := c.contP
  have p (i : Fin 5) := point_cont s t i
  have n (k : ℂ) : Continuous fun _ : ℝ × ℝ × ℝ => k := continuous_const
  have hadd := mean_add (s := s) (t := t)
    (F := fun x => (4 * x 0 + x 3 ^ 2) * ((lineC x)⁻¹ * (whole x ^ 2)⁻¹) +
        (2 * x 2 + x 3 * x 4) * ((lineC x)⁻¹ * (whole x ^ 2)⁻¹) +
          3 * x 3 * (Complex.log (lineC x) * (whole x ^ 2)⁻¹))
    (G := fun x => (4 * RotMean.flip x 0 + RotMean.flip x 3 ^ 2) *
        ((lineC x)⁻¹ * (whole x ^ 2)⁻¹) + (2 * RotMean.flip x 2 +
          RotMean.flip x 3 * RotMean.flip x 4) * ((lineC x)⁻¹ * (whole x ^ 2)⁻¹) +
        3 * RotMean.flip x 3 * (Complex.log (lineC x) * (whole x ^ 2)⁻¹))
    ((((((n 4).mul (p 0)).add ((p 3).pow 2)).mul c₁).add
      ((((n 2).mul (p 2)).add ((p 3).mul (p 4))).mul c₁)).add (((n 3).mul (p 3)).mul c₀))
    ((((((n 4).mul (p 1)).add ((p 4).pow 2)).mul c₁).add
      ((((n 2).mul (p 2)).add ((p 4).mul (p 3))).mul c₁)).add (((n 3).mul (p 4)).mul c₀))
  rw [h₁, h₂, add_zero] at hadd
  rw [← hadd]
  refine mean_congr fun w => ?_
  simp only [curl, whole, RotMean.flip, Fin.isValue, Matrix.cons_val]
  ring

/-- The average of the inverse square of the modulus of the common line. -/
def peak (s t : ℝ) : ℝ := (mean (fun x => (((‖lineC x‖ ^ 2)⁻¹ : ℝ) : ℂ)) s t).re

theorem peak_cont (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    Continuous fun w => (((‖lineC (point s t w)‖ ^ 2)⁻¹ : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (((lineC_cont s t).norm.pow 2).inv₀ fun w =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (lineC_ne hs ht h w)))

/-- The bound away from equal squares. -/
theorem peak_far (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    peak s t ≤ 1 / (max s t * |t - s|) := by
  have c2 : Continuous fun w => (whole (point s t w) ^ 2)⁻¹ :=
    ((whole_cont s t).pow 2).inv₀ fun w => pow_ne_zero 2 (whole_ne hs ht h w)
  have hm := mean_re_mono (F := fun x => (((‖lineC x‖ ^ 2)⁻¹ : ℝ) : ℂ))
    (G := fun x => (whole x ^ 2)⁻¹) (peak_cont hs ht h) c2 fun w => by
    have hr := re_pos hs ht h w
    rw [whole_eq, norm_lineC_sq, Complex.ofReal_re, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      Complex.ofReal_re]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (im₂ s t w)])
  rwa [whole_sq hs ht h, Complex.ofReal_re] at hm

/-- The bound near equal squares. -/
theorem peak_near (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    peak s t ≤ (1 / 4 + 3 * π / 4 / √|t - s|) / max s t := by
  have hd : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 h.symm)
  set d := √|t - s| with hdd
  have hd0 : 0 < d := sqrt_pos.2 hd
  have hd2 : d ^ 2 = |t - s| := sq_sqrt hd.le
  have hx : 0 < max s t := lt_max_of_lt_left hs
  have c2 : Continuous fun w => (whole (point s t w) ^ 2)⁻¹ :=
    ((whole_cont s t).pow 2).inv₀ fun w => pow_ne_zero 2 (whole_ne hs ht h w)
  have c1 : Continuous fun w => (whole (point s t w))⁻¹ :=
    (whole_cont s t).inv₀ (whole_ne hs ht h)
  have c := curl_chain hs ht h
  have p (i : Fin 5) := point_cont s t i
  have n (k : ℂ) : Continuous fun _ : ℝ × ℝ × ℝ => k := continuous_const
  let T : Letters → ℂ := fun x => (4 * whole x + (x 3 + x 4) ^ 2) *
    ((lineC x)⁻¹ * (whole x ^ 2)⁻¹) + 3 * (x 3 + x 4) * curl x
  have cT : Continuous fun w => T (point s t w) :=
    ((((n 4).mul (whole_cont s t)).add (((p 3).add (p 4)).pow 2)).mul c.contP).add
      (((n 3).mul ((p 3).add (p 4))).mul c.cont)
  let κ : ℝ := 1 / 4 + 3 * π / 8 / d
  let ν : ℝ := 3 * π / 8 * d
  let V : Letters → ℂ := fun x => (1 / 4 : ℂ) * T x +
    ((κ : ℂ) * (whole x)⁻¹ + (ν : ℂ) * (whole x ^ 2)⁻¹)
  have cV : Continuous fun w => V (point s t w) :=
    ((n _).mul cT).add (((n _).mul c1).add ((n _).mul c2))
  have hV : mean V s t = ((κ * (1 / max s t) + ν * (1 / (max s t * |t - s|)) : ℝ) : ℂ) := by
    change mean (fun x => (1 / 4 : ℂ) * T x +
      ((κ : ℂ) * (whole x)⁻¹ + (ν : ℂ) * (whole x ^ 2)⁻¹)) s t = _
    rw [mean_add (F := fun x => (1 / 4 : ℂ) * T x) ((n _).mul cT)
      (((n _).mul c1).add ((n _).mul c2)), mean_mul, curl_mean hs ht h,
      mean_add (F := fun x => (κ : ℂ) * (whole x)⁻¹) ((n _).mul c1) ((n _).mul c2),
      mean_mul, mean_mul, whole_sq hs ht h]
    change _ + (_ * mean (fun x => (x 0 + x 1 + x 2)⁻¹) s t + _) = _
    rw [square_mean hs ht h]
    push_cast
    ring
  have hm := mean_re_mono (F := fun x => (((‖lineC x‖ ^ 2)⁻¹ : ℝ) : ℂ)) (peak_cont hs ht h) cV
    fun w => ?_
  · rw [hV, Complex.ofReal_re] at hm
    refine hm.trans_eq ?_
    simp only [κ, ν]
    rw [← hd2]
    field_simp
    ring
  -- the pointwise comparison
  have hr := re_pos hs ht h w
  have hq := im_sq_le hs ht w
  set r := re₂ s t w with hrd
  set q := im₂ s t w with hqd
  have hn : 0 < r ^ 2 + q ^ 2 := by positivity
  set θ := Complex.arg (lineC (point s t w)) with hθ
  have hθ1 : |θ| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 hr.le
  have e : (V (point s t w)).re = 1 / 4 * ((4 * r - q ^ 2) / (r * (r ^ 2 + q ^ 2)) -
      3 * q * θ / r ^ 2) + (κ / r + ν / r ^ 2) := by
    have hi : (lineC (point s t w))⁻¹ = ((r / (r ^ 2 + q ^ 2) : ℝ) : ℂ) -
        ((q / (r ^ 2 + q ^ 2) : ℝ) : ℂ) * Complex.I := by
      have hne := lineC_ne hs ht h w
      rw [lineC_split] at hne ⊢
      have hn' : ((r : ℂ) ^ 2 + (q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hn.ne'
      refine inv_eq_of_mul_eq_one_right ?_
      push_cast
      field_simp
      linear_combination -(q : ℂ) ^ 2 * Complex.I_sq
    have hl : Complex.log (lineC (point s t w)) =
        ((Real.log ‖lineC (point s t w)‖ : ℝ) : ℂ) + (θ : ℂ) * Complex.I := rfl
    simp only [V, T, curl]
    rw [whole_eq, sides_eq, hi, hl]
    set ℓ := Real.log ‖lineC (point s t w)‖
    have hI := Complex.I_sq
    have e1 : (1 / 4 : ℂ) * ((4 * (r : ℂ) + ((q : ℂ) * Complex.I) ^ 2) *
        ((((r / (r ^ 2 + q ^ 2) : ℝ) : ℂ) - ((q / (r ^ 2 + q ^ 2) : ℝ) : ℂ) * Complex.I) *
          ((r : ℂ) ^ 2)⁻¹) + 3 * ((q : ℂ) * Complex.I) *
            (((ℓ : ℂ) + (θ : ℂ) * Complex.I) * ((r : ℂ) ^ 2)⁻¹)) +
          ((κ : ℂ) * (r : ℂ)⁻¹ + (ν : ℂ) * ((r : ℂ) ^ 2)⁻¹) =
        ((1 / 4 * ((4 * r - q ^ 2) / (r * (r ^ 2 + q ^ 2)) - 3 * q * θ / r ^ 2) +
          (κ / r + ν / r ^ 2) : ℝ) : ℂ) +
        ((1 / 4 * (-(4 * r - q ^ 2) * q / ((r ^ 2 + q ^ 2) * r ^ 2) + 3 * q * ℓ / r ^ 2) : ℝ) : ℂ) *
          Complex.I := by
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hn' : ((r : ℂ) ^ 2 + (q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast
      field_simp
      linear_combination (norm := ring_nf) 0 * hI
      simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I from Complex.I_pow_three]
      ring
    rw [e1, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  rw [Complex.ofReal_re, norm_lineC_sq, e]
  have h1 : 1 / (r ^ 2 + q ^ 2) = 1 / 4 * ((4 * r - q ^ 2) / (r * (r ^ 2 + q ^ 2))) +
      q ^ 2 / (4 * r * (r ^ 2 + q ^ 2)) := by
    field_simp
    ring
  have h2 : q ^ 2 / (4 * r * (r ^ 2 + q ^ 2)) ≤ 1 / 4 / r := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hr (pow_pos hr 2)]
  -- `q ≤ 2 √r ≤ r / d + d`
  have h3 : |q| ≤ r / d + d := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have : (r / d + d) ^ 2 = 4 * r + (r / d - d) ^ 2 := by
      field_simp
      ring
    rw [this]
    nlinarith [sq_nonneg (r / d - d)]
  have h4 : q * θ ≤ (r / d + d) * (π / 2) :=
    (le_abs_self _).trans ((abs_mul q θ).trans_le (mul_le_mul h3 hθ1 (abs_nonneg _) (by
      positivity)))
  have h5 : 1 / 4 * (3 * q * θ / r ^ 2) ≤ 3 * π / 8 / d / r + ν / r ^ 2 := by
    have : 3 * π / 8 / d / r + ν / r ^ 2 = 1 / 4 * (3 * ((r / d + d) * (π / 2)) / r ^ 2) := by
      simp only [ν]
      field_simp
      ring
    rw [this]
    have : 3 * q * θ ≤ 3 * ((r / d + d) * (π / 2)) := by linarith
    gcongr
  have h6 : κ / r = 1 / 4 / r + 3 * π / 8 / d / r := by simp only [κ]; ring
  rw [← one_div, h1, h6]
  linarith

end
end QED.ChainPilot.Twin.Space.Decay
end
