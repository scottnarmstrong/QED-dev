/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceGoals
import QED.FourLoop.SetTwoB.TwinLocalResult
import QED.ChainProof.SetCRegDispShellConv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The one-loop local readings as integrals over the photon square

The four one-loop readings of a photon difference are integrals over a Feynman parameter `x`, with
the photon taken at the square `s = x² / (1 - x)`. This change of variables turns them into
integrals over `s`; the densities are elementary functions of `s` and `√(s² + 4 s)`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCRegDisp
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.TwoLoop.UnitVPLink (photonVar photonD)
namespace QED.ChainPilot.Twin.Space.Local
noncomputable section

variable {a b x : ℝ}

/-- The denominator of the shell parametrization, `x² + (1 - x) a`. -/
def quad (a x : ℝ) : ℝ := x ^ 2 + (1 - x) * a

theorem quad_pos (ha : 0 < a) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < quad a x := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · simp [quad, ← h, ha]
  · have : 0 ≤ (1 - x) * a := mul_nonneg (sub_nonneg.2 hx.2) ha.le
    unfold quad
    positivity

theorem quad_cont (a : ℝ) : Continuous (quad a) := by unfold quad; fun_prop

theorem quad_deriv (a x : ℝ) : HasDerivAt (quad a) (2 * x - a) x := by
  unfold quad
  refine ((hasDerivAt_pow 2 x).add (((hasDerivAt_const x (1 : ℝ)).sub
    (hasDerivAt_id x)).mul_const a)).congr_deriv ?_
  simp
  ring

/-- The derivative of the photon square with respect to the parameter. -/
def speed (x : ℝ) : ℝ := x * (2 - x) / (1 - x) ^ 2

theorem photonVar_deriv (hx : x < 1) : HasDerivAt photonVar (speed x) x := by
  have h : 1 - x ≠ 0 := (sub_pos.2 hx).ne'
  refine ((hasDerivAt_pow 2 x).div ((hasDerivAt_const x (1 : ℝ)).sub
    (hasDerivAt_id x)) h).congr_deriv ?_
  simp only [speed, Pi.sub_apply, id_eq, Nat.cast_ofNat]
  field_simp
  ring

theorem speed_pos (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < speed x :=
  div_pos (mul_pos hx.1 (by linarith [hx.2])) (pow_pos (sub_pos.2 hx.2) 2)

theorem photonVar_strict : StrictMonoOn photonVar (Ioo 0 1) := by
  intro x hx y hy hxy
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have h2 : 0 < 1 - y := sub_pos.2 hy.2
  unfold photonVar
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [hx.1, hy.1, mul_pos hx.1 hy.1, mul_pos (sub_pos.2 hxy) (add_pos hx.1 hy.1)]

theorem disc_shell (hx : x ∈ Ioo (0 : ℝ) 1) :
    disc (photonVar x) = x * (2 - x) / (1 - x) := by
  have h : 0 < 1 - x := sub_pos.2 hx.2
  have h2 : 0 ≤ x * (2 - x) / (1 - x) :=
    div_nonneg (mul_nonneg hx.1.le (by linarith [hx.2])) h.le
  rw [disc, ← Real.sqrt_sq h2]
  congr 1
  unfold photonVar
  field_simp
  ring

theorem phi_shell (hx : x ∈ Ioo (0 : ℝ) 1) : phi (photonVar x) = (1 - x) / x := by
  have h : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h0 : x ≠ 0 := hx.1.ne'
  have e : photonVar x + x * (2 - x) / (1 - x) = 2 * x / (1 - x) := by
    unfold photonVar
    field_simp
    ring
  rw [phi, disc_shell hx, e]
  field_simp

theorem image_shell : photonVar '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  ext s
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact div_pos (pow_pos hx.1 2) (sub_pos.2 hx.2)
  · intro hs
    have hs : 0 < s := hs
    set d := √(s ^ 2 + 4 * s) with hd
    have hq : d ^ 2 = s ^ 2 + 4 * s := Real.sq_sqrt (by positivity)
    have h0 : 0 ≤ d := Real.sqrt_nonneg _
    have h1 : s < d := by nlinarith
    have h2 : d < s + 2 := by nlinarith
    refine ⟨(d - s) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    unfold photonVar
    rw [div_eq_iff (by linarith)]
    nlinarith

/-- **Change of variables** from the photon square to the shell parameter. -/
theorem chart (g h : ℝ → ℝ) (hh : ContinuousOn h (Icc 0 1))
    (he : ∀ x ∈ Ioo (0 : ℝ) 1, speed x * g (photonVar x) = h x) :
    IntegrableOn g (Ioi 0) ∧ ∫ s in Ioi (0 : ℝ), g s = ∫ x in (0 : ℝ)..1, h x := by
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt photonVar (speed x) (Ioo 0 1) x :=
    fun x hx => (photonVar_deriv hx.2).hasDerivWithinAt
  have hi := photonVar_strict.injOn
  have hE : EqOn (fun x => |speed x| • g (photonVar x)) h (Ioo 0 1) := fun x hx => by
    simp only [smul_eq_mul]
    rw [abs_of_pos (speed_pos hx), he x hx]
  constructor
  · rw [← image_shell, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi]
    exact ((hh.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun hE.symm
      measurableSet_Ioo
  · rw [← image_shell, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi,
      setIntegral_congr_fun measurableSet_Ioo hE, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]

/-- The photon difference on the shell. -/
def wave (a b x : ℝ) : ℝ := (1 - x) / quad a x - (1 - x) / quad b x

/-- The photon difference times the derivative of the square. -/
def flow (a b x : ℝ) : ℝ := (2 * x - a) / quad a x - (2 * x - b) / quad b x

theorem gap_shell (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    gap a b (photonVar x) = wave a b x := by
  have h : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h1 := (quad_pos ha (Ioo_subset_Icc_self hx)).ne'
  have h2 := (quad_pos hb (Ioo_subset_Icc_self hx)).ne'
  have e (c : ℝ) : photonVar x + c = quad c x / (1 - x) := by
    unfold photonVar quad
    field_simp
  rw [gap, e, e, wave, one_div_div, one_div_div]

theorem flow_shell (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    speed x * wave a b x = flow a b x := by
  have h : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h1 := (quad_pos ha (Ioo_subset_Icc_self hx)).ne'
  have h2 := (quad_pos hb (Ioo_subset_Icc_self hx)).ne'
  unfold speed wave flow
  field_simp
  unfold quad
  ring

theorem wave_cont (ha : 0 < a) (hb : 0 < b) : ContinuousOn (wave a b) (Icc 0 1) :=
  (ContinuousOn.div (by fun_prop) (quad_cont a).continuousOn fun _ hx => (quad_pos ha hx).ne').sub
    (ContinuousOn.div (by fun_prop) (quad_cont b).continuousOn fun _ hx => (quad_pos hb hx).ne')

theorem flow_cont (ha : 0 < a) (hb : 0 < b) : ContinuousOn (flow a b) (Icc 0 1) :=
  (ContinuousOn.div (by fun_prop) (quad_cont a).continuousOn fun _ hx => (quad_pos ha hx).ne').sub
    (ContinuousOn.div (by fun_prop) (quad_cont b).continuousOn fun _ hx => (quad_pos hb hx).ne')

theorem shell_eq (x : ℝ) : shellArg 1 x = photonVar x := by rw [shellArg, one_pow, one_mul]

/-- The logarithm of the ratio of the two denominators: the tail of the photon difference. -/
def tail (a b x : ℝ) : ℝ := log (quad b x) - log (quad a x)

theorem tail_cont (ha : 0 < a) (hb : 0 < b) : ContinuousOn (tail a b) (Icc 0 1) :=
  ((quad_cont b).continuousOn.log fun _ hx => (quad_pos hb hx).ne').sub
    ((quad_cont a).continuousOn.log fun _ hx => (quad_pos ha hx).ne')

theorem tail_deriv (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (tail a b) (-flow a b x) x := by
  refine (((quad_deriv b x).log (quad_pos hb hx).ne').sub
    ((quad_deriv a x).log (quad_pos ha hx).ne')).congr_deriv ?_
  unfold flow
  ring

theorem tail_one (a b : ℝ) : tail a b 1 = 0 := by simp [tail, quad]

theorem photonTail_shell (ha : 0 < a) (hab : a ≤ b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    photonTail (gap a b) (photonVar x) = tail a b x := by
  have hb := ha.trans_le hab
  have h : 0 < 1 - x := sub_pos.2 hx.2
  have h1 := quad_pos ha (Ioo_subset_Icc_self hx)
  have h2 := quad_pos hb (Ioo_subset_Icc_self hx)
  have hs : 0 < photonVar x := div_pos (pow_pos hx.1 2) h
  have hf : gap a b = photonD √a √b := by
    funext s
    rw [gap, photonD, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have e (c : ℝ) : photonVar x + c = quad c x / (1 - x) := by
    unfold photonVar quad
    field_simp
  rw [hf, photonTail_photonD (by positivity)
    (by rwa [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]), Real.sq_sqrt ha.le, Real.sq_sqrt hb.le,
    e, e, div_div_div_cancel_right₀ h.ne', Real.log_div h2.ne' h1.ne', tail]

/-- Integration by parts with a weight that vanishes at the origin. -/
theorem parts (ha : 0 < a) (hb : 0 < b) (w w' : ℝ → ℝ) (hw : ∀ x, HasDerivAt w (w' x) x)
    (hc : Continuous w') (h0 : w 0 = 0) :
    ∫ x in (0 : ℝ)..1, w' x * tail a b x = ∫ x in (0 : ℝ)..1, w x * flow a b x := by
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun x => (hw x).continuousAt
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := w) (v := tail a b)
    (u' := w') (v' := fun x => -flow a b x) (a := 0) (b := 1) (fun x _ => hw x)
    (fun x hx => tail_deriv ha hb (hu ▸ hx)) (hc.intervalIntegrable _ _)
    ((flow_cont ha hb).neg.intervalIntegrable_of_Icc zero_le_one)
  rw [tail_one, h0, mul_zero, zero_mul, sub_zero, zero_sub] at h
  simp only [mul_neg, intervalIntegral.integral_neg] at h
  linarith

/-! ### The four readings -/

theorem charge (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun s => s * locF s * gap a b s) (Ioi 0) ∧
      Centered.val (gap a b) = -(∫ s in Ioi (0 : ℝ), s * locF s * gap a b s) / 4 := by
  have hb := ha.trans_le hab
  obtain ⟨h1, h2⟩ := chart (fun s => s * locF s * gap a b s) (fun x => -4 * x ^ 2 * wave a b x)
    (ContinuousOn.mul (by fun_prop) (wave_cont ha hb)) (fun x hx => by
      have h : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
      have h0 : x ≠ 0 := hx.1.ne'
      have h3 : 2 - x ≠ 0 := by linarith [hx.2]
      simp only [gap_shell ha hb hx, locF, phi₂, phi_shell hx, disc_shell hx]
      rw [← mul_assoc, ← mul_assoc]
      congr 1
      unfold speed photonVar
      field_simp
      ring)
  refine ⟨h1, ?_⟩
  rw [h2, Centered.val]
  have e : (∫ x in (0 : ℝ)..1, valueAt (gap a b) x) = ∫ x in (0 : ℝ)..1, x ^ 2 * wave a b x := by
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [valueAt, shell_eq, gap_shell ha hb hx]
  rw [e]
  simp only [mul_assoc, intervalIntegral.integral_const_mul]
  ring

theorem shell (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun s => s * locM s * gap a b s) (Ioi 0) ∧
      seShellVal (gap a b) 1 = -(∫ s in Ioi (0 : ℝ), s * locM s * gap a b s) / 2 := by
  have hb := ha.trans_le hab
  obtain ⟨h1, h2⟩ := chart (fun s => s * locM s * gap a b s)
    (fun x => -2 * ((x + x ^ 2 / 2) * flow a b x))
    (ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (by fun_prop) (flow_cont ha hb)))
    (fun x hx => by
      have h : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
      have h0 : x ≠ 0 := hx.1.ne'
      simp only [gap_shell ha hb hx, locM, phi_shell hx, ← flow_shell ha hb hx]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      congr 1
      unfold speed photonVar
      field_simp
      ring)
  refine ⟨h1, ?_⟩
  have e : seShellVal (gap a b) 1 = ∫ x in (0 : ℝ)..1, (1 + x) * tail a b x := by
    simp only [seShellVal, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [shell_eq, photonTail_shell ha hab hx]
  rw [h2, e, parts ha hb (fun x => x + x ^ 2 / 2) (fun x => 1 + x) (fun x =>
    ((hasDerivAt_id' x).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by simp))
    (by fun_prop) (by simp), intervalIntegral.integral_const_mul]
  ring

theorem slope (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun s => s * locX s * gap a b s) (Ioi 0) ∧
      seShellSlope (gap a b) 1 = (∫ s in Ioi (0 : ℝ), s * locX s * gap a b s) / 2 := by
  have hb := ha.trans_le hab
  have c1 : ContinuousOn (fun x => 2 * x * (1 + x) * wave a b x) (Icc 0 1) :=
    ContinuousOn.mul (by fun_prop) (wave_cont ha hb)
  have c2 : ContinuousOn (fun x => (x - x ^ 2 / 2) * flow a b x) (Icc 0 1) :=
    ContinuousOn.mul (by fun_prop) (flow_cont ha hb)
  have c3 : ContinuousOn (fun x => (1 - x) * tail a b x) (Icc 0 1) :=
    ContinuousOn.mul (by fun_prop) (tail_cont ha hb)
  obtain ⟨h1, h2⟩ := chart (fun s => s * locX s * gap a b s)
    (fun x => 2 * (2 * x * (1 + x) * wave a b x - (x - x ^ 2 / 2) * flow a b x))
    (continuousOn_const.mul (c1.sub c2))
    (fun x hx => by
      have h : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
      have h0 : x ≠ 0 := hx.1.ne'
      have h3 : 2 - x ≠ 0 := by linarith [hx.2]
      have e : ∀ u v w W : ℝ, 2 * (u * W - v * (w * W)) = 2 * (u - v * w) * W := by
        intros; ring
      simp only [gap_shell ha hb hx, locX, phi₂, phi_shell hx, disc_shell hx,
        ← flow_shell ha hb hx]
      rw [e, ← mul_assoc, ← mul_assoc]
      congr 1
      unfold speed photonVar
      field_simp
      ring)
  refine ⟨h1, ?_⟩
  have e : seShellSlope (gap a b) 1 = ∫ x in (0 : ℝ)..1,
      (2 * x * (1 + x) * wave a b x - (1 - x) * tail a b x) := by
    simp only [seShellSlope, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [shell_eq, photonTail_shell ha hab hx, gap_shell ha hb hx]
    ring
  rw [h2, e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (c1.intervalIntegrable_of_Icc zero_le_one)
      (c3.intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_sub (c1.intervalIntegrable_of_Icc zero_le_one)
      (c2.intervalIntegrable_of_Icc zero_le_one),
    parts ha hb (fun x => x - x ^ 2 / 2) (fun x => 1 - x) (fun x =>
      ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by simp))
      (by fun_prop) (by simp)]
  ring

/-- The primitive used for the mass insertion. -/
def massPrim (a b x : ℝ) : ℝ := x ^ 2 * (1 - x) / (2 - x) * wave a b x

/-- The derivative of the weight in `massPrim`. -/
def massWeight (x : ℝ) : ℝ := (4 * x - 7 * x ^ 2 + 2 * x ^ 3) / (2 - x) ^ 2

theorem gap_deriv (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (wave a b) (speed x * deriv (gap a b) (photonVar x)) x := by
  have hs : 0 < photonVar x := div_pos (pow_pos hx.1 2) (sub_pos.2 hx.2)
  have hd : DifferentiableAt ℝ (gap a b) (photonVar x) := by
    unfold gap
    exact (DifferentiableAt.div (by fun_prop) (by fun_prop) (by positivity)).sub
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by positivity))
  have h := hd.hasDerivAt.comp x (photonVar_deriv hx.2)
  rw [mul_comm] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (gap_shell ha hb hy).symm

theorem weight_deriv (hx : x < 2) :
    HasDerivAt (fun x : ℝ => x ^ 2 * (1 - x) / (2 - x)) (massWeight x) x := by
  have h : 2 - x ≠ 0 := by linarith
  refine (((hasDerivAt_pow 2 x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x))).div
    ((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id' x)) h).congr_deriv ?_
  simp only [massWeight, Pi.mul_apply, Pi.sub_apply, Nat.cast_ofNat]
  congr 1
  ring

theorem mass (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun s => s * locN s * gap a b s) (Ioi 0) ∧
      Centered.massVal (gap a b) = -(∫ s in Ioi (0 : ℝ), s * locN s * gap a b s) / 8 := by
  have hb := ha.trans_le hab
  have h2x : ∀ x ∈ Icc (0 : ℝ) 1, 2 - x ≠ 0 := fun x hx => by linarith [hx.2]
  have cw : ContinuousOn massWeight (Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => pow_ne_zero 2 (h2x x hx)
  have cm : ContinuousOn (fun x => (x - massWeight x) * wave a b x) (Icc 0 1) :=
    (continuousOn_id.sub cw).mul (wave_cont ha hb)
  obtain ⟨h1, h2⟩ := chart (fun s => s * locN s * gap a b s)
    (fun x => -8 * ((x - massWeight x) * wave a b x)) (continuousOn_const.mul cm)
    (fun x hx => by
      have h : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
      have h0 : x ≠ 0 := hx.1.ne'
      have h3 : 2 - x ≠ 0 := by linarith [hx.2]
      simp only [gap_shell ha hb hx, locN, phi₂, phi₃, phi_shell hx, disc_shell hx]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      congr 1
      unfold speed photonVar massWeight
      field_simp
      ring)
  refine ⟨h1, ?_⟩
  have hR : gap a b = photonD √a √b := by
    funext s
    rw [gap, photonD, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  -- the integrand on the shell is continuous
  have cW (c : ℝ) (hc : 0 < c) : ContinuousOn (Site.W √c) (Icc 0 1) := by
    unfold Site.W
    refine ContinuousOn.div (by fun_prop)
      (by unfold QED.TwoLoop.UnitLLink.ladderInnerMass; fun_prop) fun x hx => ?_
    exact (sq_pos_of_pos (QED.TwoLoop.UnitLLink.ladderInnerMass_pos one_pos
      (Real.sqrt_pos.2 hc) hx)).ne'
  have im : IntervalIntegrable (massAt (gap a b)) volume 0 1 := by
    have h := (((cW a ha).sub (cW b hb)).integrableOn_Icc (μ := volume)).mono_set
      (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (h.congr_fun (fun x hx => ?_) measurableSet_Ioo)
    have hd := ((Site.oneTerm (shell_pos hx) √a).sub (Site.oneTerm (shell_pos hx) √b)).deriv
    change deriv (photonD √a √b) _ = _ at hd
    simp only [Pi.sub_apply]
    rw [hR, massAt, Site.D hx, hd, Site.shell hx, Site.shell hx, ← Site.insertion hx hsa,
      ← Site.insertion hx hsb]
    ring
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := massPrim a b) (f' := fun x => massAt (gap a b) x - (x - massWeight x) * wave a b x)
    ((ContinuousOn.div (by fun_prop) (by fun_prop) h2x).mul (wave_cont ha hb))
    (fun x hx => by
      have h : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
      have h3 : 2 - x ≠ 0 := by linarith [hx.2]
      refine ((weight_deriv (by linarith [hx.2])).mul (gap_deriv ha hb hx)).congr_deriv ?_
      rw [massAt, shell_eq, gap_shell ha hb hx]
      unfold speed photonVar
      field_simp
      ring)
    (im.sub (cm.intervalIntegrable_of_Icc zero_le_one))
  rw [intervalIntegral.integral_sub im (cm.intervalIntegrable_of_Icc zero_le_one)] at key
  simp only [massPrim, sub_self, mul_zero, zero_div, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at key
  rw [h2, Centered.massVal, intervalIntegral.integral_const_mul]
  linarith

/-- **The local readings**: the four one-loop readings of a photon difference are integrals over
the photon square with the stated densities. -/
theorem localReadings : LocalReadings :=
  ⟨fun _ _ ha hx => charge ha hx, fun _ _ ha hx => mass ha hx, fun _ _ ha hx => shell ha hx,
    fun _ _ ha hx => slope ha hx⟩
end
end QED.ChainPilot.Twin.Space.Local
end
