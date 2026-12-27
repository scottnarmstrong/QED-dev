/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopJointTensor
public import QED.FourLoop.SetOneD.Num.StartMassLimit
public import QED.FourLoop.SetThree.Num.Statement
import QED.DimReg.GaussTadpole
import QED.ThreeLoopE.SetESplitBlocks
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The value of the mass shift of group IV(b)

The mass insertion of the inner loop at zero momentum and the first mass counterterm have different
densities in the parameter `s` of the inner photon. The integral over `s` of their difference is
`massShift`.

* `massLoop_eq`: `massLoop s` as an integral over the square `u` of the momentum;
* `massRen_eq`: with `u = x² / (1 + x)` both densities are integrals of `exp (-s x² / (1 + x))`,
  and `4 massRen s` is one integral over `x > 0` with a positive integrand;
* `massShift_eq`: `massShift = 5 / 8`;
* `tadpole_value_irr`: the unit tadpole is `Γ(1 - d / 2)` for all irrational `d > 2`;
* `massOneValue_gamma`: the one-loop mass constant is `Γ(2 - d / 2) (d - 1) / (d - 3)`;
* `massShift_dim`: a quarter of this constant, minus the tadpole of the subtraction at zero
  momentum with traces in the dimension `d`, tends to `massShift` for irrational `d → 4`.
-/

public section

open MeasureTheory Set Filter Topology
open QED.TotalProof.Lbl
open QED.FourLoop.QuenchedLoop (massOne)
open QED.FourLoop.QuenchedLoop.Electron (massKernel massOne_eq)

namespace QED.FourLoop.LoopB.Joint

/-! ### The loop as an integral over the square of the momentum -/

private theorem laplace_one {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (3 - t) * Real.exp (-a * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (3 - t) * Real.exp (-a * t) = 3 / a - 1 / a ^ 2 := by
  have i0 : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have i1 : IntegrableOn (fun t : ℝ => t * Real.exp (-a * t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos ha
  have e0 : ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) = 1 / a := by
    rw [integral_exp_mul_Ioi (by linarith)]
    simp
  have e1 : ∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t) = 1 / a ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) two_pos ha
    rw [Real.Gamma_two, mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div_pow] at h
    rw [← h]
    refine integral_congr_ae (.of_forall fun t => ?_)
    norm_num
  have e (t : ℝ) : (3 - t) * Real.exp (-a * t) =
      3 * Real.exp (-a * t) - t * Real.exp (-a * t) := by ring
  simp only [e]
  refine ⟨(i0.const_mul 3).sub i1, ?_⟩
  rw [integral_sub (i0.const_mul 3) i1, integral_const_mul, e0, e1]
  ring

/-- If the integral of `w exp (-r q)` is `c / r²` for all `r > 0`, then the integral with the
factor `(3 q + 2) / (q + 1)²` is `c` times a number that depends only on the parameter. -/
private theorem mixture {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {q w : α → ℝ}
    (hq : Measurable q) (hw : Measurable w) (q0 : ∀ᵐ a ∂μ, 0 ≤ q a) {c : ℝ}
    (H : ∀ r : ℝ, 0 < r → Integrable (fun a => w a * Real.exp (-r * q a)) μ ∧
      ∫ a, w a * Real.exp (-r * q a) ∂μ = c * r ^ (-2 : ℝ)) {s : ℝ} (hs : 0 < s) :
    ∫ a, w a * Real.exp (-s * q a) * ((3 * q a + 2) / (q a + 1) ^ 2) ∂μ =
      c * ∫ t in Ioi (0 : ℝ), (3 - t) * Real.exp (-1 * t) * (s + t) ^ (-2 : ℝ) := by
  have hi : Integrable (fun x : ℝ × α => (3 - x.1) * Real.exp (-1 * x.1) *
      (w x.2 * Real.exp (-(s + x.1) * q x.2))) ((volume.restrict (Ioi 0)).prod μ) := by
    refine ((laplace_one one_pos).1.mul_prod (H s hs).1).mono (by fun_prop) ?_
    have h1 : ∀ᵐ x : ℝ × α ∂((volume.restrict (Ioi 0)).prod μ), x.1 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h1, Measure.quasiMeasurePreserving_snd.ae q0] with x hx hq
    simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
    have hx : 0 < x.1 := hx
    gcongr
    linarith
  have inner : ∀ᵐ a ∂μ, ∫ t in Ioi (0 : ℝ), (3 - t) * Real.exp (-1 * t) *
      (w a * Real.exp (-(s + t) * q a)) =
        w a * Real.exp (-s * q a) * ((3 * q a + 2) / (q a + 1) ^ 2) := by
    filter_upwards [q0] with a ha
    have e (t : ℝ) : (3 - t) * Real.exp (-1 * t) * (w a * Real.exp (-(s + t) * q a)) =
        w a * Real.exp (-s * q a) * ((3 - t) * Real.exp (-(q a + 1) * t)) := by
      have : Real.exp (-1 * t) * Real.exp (-(s + t) * q a) =
          Real.exp (-s * q a) * Real.exp (-(q a + 1) * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination (3 - t) * w a * this
    have hp : 0 < q a + 1 := by linarith
    simp only [e]
    rw [integral_const_mul, (laplace_one hp).2]
    congr 1
    field_simp
    ring
  rw [← integral_congr_ae inner, ← integral_integral_swap
    (f := fun (t : ℝ) (a : α) => (3 - t) * Real.exp (-1 * t) *
      (w a * Real.exp (-(s + t) * q a))) hi, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [integral_const_mul, (H (s + t) (by linarith)).2]
  ring

/-- **The mass insertion of the loop** as an integral over the square of the momentum. -/
theorem massLoop_eq {s : ℝ} (hs : 0 < s) : massLoop s =
    -(1 / 4) * ∫ u in Ioi (0 : ℝ), u * Real.exp (-s * u) * ((3 * u + 2) / (u + 1) ^ 2) := by
  have h1 := mixture (μ := (volume : Measure E4)) (q := sqE) (w := fun _ => 1)
    (by unfold sqE; fun_prop) measurable_const (.of_forall sqE_nonneg) (c := Real.pi ^ 2)
    (fun r hr => by
      simp only [one_mul]
      exact ⟨integrable_gaussE hr, integral_gaussE hr⟩) hs
  have h2 := mixture (μ := volume.restrict (Ioi (0 : ℝ))) (q := fun u => u) (w := fun u => u)
    measurable_id measurable_id
    ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) => hu.le) (c := 1)
    (fun r hr => by
      have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos hr
      refine ⟨by simpa [IntegrableOn] using hi, ?_⟩
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) two_pos hr
      rw [Real.Gamma_two, mul_one, one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h
      rw [one_mul, ← h]
      refine integral_congr_ae (.of_forall fun t => ?_)
      norm_num) hs
  simp only [one_mul] at h1 h2
  rw [massLoop, h2]
  simp only [gaussE]
  rw [h1]
  have := Real.pi_ne_zero
  field_simp

/-! ### The common variable -/

/-- The square of the momentum in terms of the ratio `x` of the two parameters. -/
private noncomputable def sq (x : ℝ) : ℝ := x ^ 2 / (1 + x)

/-- The derivative of `sq`. -/
private noncomputable def dsq (x : ℝ) : ℝ := (x ^ 2 + 2 * x) / (1 + x) ^ 2

private theorem sq_pos {x : ℝ} (hx : 0 < x) : 0 < sq x := by unfold sq; positivity

private theorem dsq_pos {x : ℝ} (hx : 0 < x) : 0 < dsq x := by unfold dsq; positivity

private theorem measurable_sq : Measurable sq := by unfold sq; fun_prop

private theorem hasDerivAt_sq {x : ℝ} (hx : 0 ≤ x) : HasDerivAt sq (dsq x) x := by
  have h0 : (1 + x) ≠ 0 := by positivity
  refine (((hasDerivAt_id' x).pow 2).div ((hasDerivAt_id' x).const_add 1) h0).congr_deriv ?_
  rw [dsq]
  congr 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private theorem injOn_sq : InjOn sq (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) h
  rw [sq, sq, div_eq_div_iff (by positivity) (by positivity)] at h
  have h1 : (x - y) * (x + y + x * y) = 0 := by linear_combination h
  have h2 : x + y + x * y ≠ 0 := by positivity
  linarith [(mul_eq_zero.1 h1).resolve_right h2]

private theorem image_sq : sq '' Ioi 0 = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact sq_pos hx
  · intro (hu : 0 < u)
    have hr := Real.sq_sqrt (show 0 ≤ u ^ 2 + 4 * u by positivity)
    have hp : 0 < (u + √(u ^ 2 + 4 * u)) / 2 := by positivity
    refine ⟨_, hp, ?_⟩
    rw [sq, div_eq_iff (by positivity)]
    linear_combination hr / 4

private theorem integral_sq (g : ℝ → ℝ) :
    ∫ u in Ioi (0 : ℝ), g u = ∫ x in Ioi (0 : ℝ), dsq x * g (sq x) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x (hx : x ∈ Ioi (0 : ℝ)) => (hasDerivAt_sq (le_of_lt hx)).hasDerivWithinAt) injOn_sq g
  rw [image_sq] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [abs_of_pos (dsq_pos hx), smul_eq_mul]

private theorem tendsto_sq : Tendsto sq atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [sq, le_div_iff₀ (by positivity)]
  simp only [id]
  nlinarith

/-- A primitive of the density of the counterterm without the exponential. -/
private noncomputable def prim (x : ℝ) : ℝ := (3 * x ^ 2 + 2 * x) / (1 + x) ^ 2

private theorem prim_mem {x : ℝ} (hx : 0 ≤ x) : 0 ≤ prim x ∧ prim x ≤ 3 := by
  refine ⟨by unfold prim; positivity, ?_⟩
  rw [prim, div_le_iff₀ (by positivity)]
  nlinarith

private theorem hasDerivAt_prim {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt prim ((2 + 4 * x) / (1 + x) ^ 3) x := by
  have h0 : (1 + x) ≠ 0 := by positivity
  refine ((((hasDerivAt_id' x).pow 2).const_mul 3).add ((hasDerivAt_id' x).const_mul 2)).div
    (((hasDerivAt_id' x).const_add 1).pow 2) (pow_ne_zero 2 h0) |>.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

section Density

variable {s : ℝ}

private theorem hasDerivAt_exp_sq {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun x => Real.exp (-s * sq x)) (-s * dsq x * Real.exp (-s * sq x)) x :=
  (((hasDerivAt_sq hx).const_mul (-s)).exp).congr_deriv (by ring)

private theorem tendsto_exp_sq (hs : 0 < s) :
    Tendsto (fun x => Real.exp (-s * sq x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_sq.const_mul_atTop_of_neg (by linarith))

private theorem integrable_dsq (hs : 0 < s) :
    IntegrableOn (fun x => dsq x * Real.exp (-s * sq x)) (Ioi 0) := by
  have h := integrableOn_Ioi_deriv_of_nonpos' (a := 0) (l := 0)
    (fun x (hx : x ∈ Ici (0 : ℝ)) => hasDerivAt_exp_sq (s := s) hx)
    (fun x hx => by
      have h1 := dsq_pos hx
      have h2 := Real.exp_pos (-s * sq x)
      have : 0 < s * dsq x * Real.exp (-s * sq x) := by positivity
      linarith) (tendsto_exp_sq hs)
  refine (h.const_mul (-s⁻¹)).congr (.of_forall fun x => ?_)
  simp only
  field_simp

private theorem integrable_dsq_mul (hs : 0 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∀ x, 0 < x → |f x| ≤ 3) :
    IntegrableOn (fun x => dsq x * Real.exp (-s * sq x) * f x) (Ioi 0) :=
  Integrable.mul_bdd (c := 3) (integrable_dsq hs) hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => h x hx)

/-- The density of the counterterm in the common variable. -/
private theorem counter_eq (hs : 0 < s) : ∫ b in Ioi (0 : ℝ), massKernel s b =
    ∫ x in Ioi (0 : ℝ), dsq x * Real.exp (-s * sq x) * prim x := by
  have hd (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :=
    ((hasDerivAt_prim hx).mul (hasDerivAt_exp_sq (s := s) hx)).const_mul s⁻¹
  have hpm : Measurable prim := by unfold prim; fun_prop
  have i2 := integrable_dsq_mul hs hpm fun x hx => by
    obtain ⟨h1, h2⟩ := prim_mem hx.le
    rwa [abs_of_nonneg h1]
  have i0 : IntegrableOn (fun x : ℝ => (2 + 4 * x) / (1 + x) ^ 3) (Ioi 0) := by
    have hl : Tendsto prim atTop (𝓝 3) := by
      have h1 : Tendsto (fun x : ℝ => (1 + x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
      have h2 := ((h1.pow 2).sub (h1.const_mul 4)).const_add 3
      norm_num at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [prim]
      field_simp
      ring
    exact integrableOn_Ioi_deriv_of_nonneg' (fun x hx => hasDerivAt_prim hx)
      (fun x (hx : 0 < x) => by positivity) hl
  have i1 : IntegrableOn
      (fun x : ℝ => s⁻¹ * ((2 + 4 * x) / (1 + x) ^ 3 * Real.exp (-s * sq x))) (Ioi 0) := by
    refine Integrable.const_mul (Integrable.mul_bdd (c := 1) i0
      (by have := measurable_sq; fun_prop : Measurable _).aestronglyMeasurable ?_) _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
    have := mul_pos hs (sq_pos hx)
    linarith
  have e (x : ℝ) : s⁻¹ * ((2 + 4 * x) / (1 + x) ^ 3 * Real.exp (-s * sq x) +
      prim x * (-s * dsq x * Real.exp (-s * sq x))) =
        s⁻¹ * ((2 + 4 * x) / (1 + x) ^ 3 * Real.exp (-s * sq x)) -
          dsq x * Real.exp (-s * sq x) * prim x := by
    field_simp
    ring
  have hl : Tendsto (fun x => s⁻¹ * (prim x * Real.exp (-s * sq x))) atTop (𝓝 0) := by
    have h1 := ((tendsto_exp_sq hs).const_mul 3).const_mul s⁻¹
    rw [mul_zero, mul_zero] at h1
    refine squeeze_zero' ?_ ?_ h1
    all_goals
      filter_upwards [eventually_ge_atTop 0] with x hx
      obtain ⟨p0, p3⟩ := prim_mem hx
    · positivity
    · gcongr
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (by
    simp only [e]
    exact i1.sub i2) hl
  simp only [e] at h
  rw [integral_sub i1 i2] at h
  have p0 : prim 0 = 0 := by simp [prim]
  simp only [Pi.mul_apply, p0, zero_mul, mul_zero, sub_zero] at h
  rw [← sub_eq_zero.1 h]
  have h2 := integral_comp_mul_left_Ioi (massKernel s) 0 hs
  rw [mul_zero, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hs.ne', ← integral_const_mul] at h2
  rw [← h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have h3 : -((s * x) ^ 2 / (s + s * x)) = -s * sq x := by
    rw [sq]
    field_simp
  simp only [massKernel, h3]
  field_simp

/-- The integral over the parameter of four times the difference of the densities, at fixed `x`. -/
private noncomputable def diff (x : ℝ) : ℝ :=
  (x + 2) * (4 * x ^ 3 + 6 * x ^ 2 + 5 * x + 2) / ((1 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2)

private theorem diff_pos {x : ℝ} (hx : 0 < x) : 0 < diff x := by unfold diff; positivity

private theorem measurable_diff : Measurable diff := by unfold diff; fun_prop

/-- **The mass insertion that is left** at the parameter `s`, as one integral. -/
private theorem massRen_eq (hs : 0 < s) : massRen s =
    1 / 4 * ∫ x in Ioi (0 : ℝ), sq x * diff x * Real.exp (-s * sq x) := by
  have hm := measurable_sq
  have i1 := integrable_dsq_mul hs (f := prim) (by unfold prim; fun_prop) fun x hx => by
    obtain ⟨h1, h2⟩ := prim_mem hx.le
    rwa [abs_of_nonneg h1]
  have i2 := integrable_dsq_mul hs (f := fun x => sq x * ((3 * sq x + 2) / (sq x + 1) ^ 2))
    (by fun_prop) fun x hx => by
      have h0 := sq_pos hx
      rw [abs_of_nonneg (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
  rw [massRen, massLoop_eq hs, massOne_eq hs, counter_eq hs, integral_sq]
  have e : ∫ x in Ioi (0 : ℝ), sq x * diff x * Real.exp (-s * sq x) =
      ∫ x in Ioi (0 : ℝ), (dsq x * Real.exp (-s * sq x) * prim x -
        dsq x * Real.exp (-s * sq x) * (sq x * ((3 * sq x + 2) / (sq x + 1) ^ 2))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    have h : sq x * diff x =
        dsq x * prim x - dsq x * (sq x * ((3 * sq x + 2) / (sq x + 1) ^ 2)) := by
      have h1 : sq x + 1 = (x ^ 2 + x + 1) / (1 + x) := by
        rw [sq]
        field_simp
        ring
      rw [h1]
      simp only [sq, diff, dsq, prim]
      field_simp
      ring
    rw [h]
    ring
  rw [e, integral_sub i1 i2]
  have e2 : ∫ x in Ioi (0 : ℝ), dsq x * (sq x * Real.exp (-s * sq x) *
      ((3 * sq x + 2) / (sq x + 1) ^ 2)) = ∫ x in Ioi (0 : ℝ),
        dsq x * Real.exp (-s * sq x) * (sq x * ((3 * sq x + 2) / (sq x + 1) ^ 2)) :=
    integral_congr_ae (.of_forall fun x => by ring)
  rw [e2]
  ring

end Density

/-! ### The value -/

/-- A primitive of `diff`. -/
private noncomputable def diffPrim (x : ℝ) : ℝ :=
  3 * Real.log (1 + x / (x ^ 2 + x + 1)) - 2 * (1 + x)⁻¹ + 1 / 2 * (1 + x)⁻¹ ^ 2 -
    (1 + x) / (x ^ 2 + x + 1)

private theorem hasDerivAt_diffPrim {x : ℝ} (hx : 0 ≤ x) : HasDerivAt diffPrim (diff x) x := by
  have h1 : (1 + x) ≠ 0 := by positivity
  have h2 : x ^ 2 + x + 1 ≠ 0 := by positivity
  have h3 : 1 + x / (x ^ 2 + x + 1) ≠ 0 := by positivity
  have d0 := hasDerivAt_id' x
  have d1 := d0.const_add 1
  have d2 : HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * x + 1) x :=
    (((d0.pow 2).add d0).add_const 1).congr_deriv (by simp)
  have d3 := ((((((d0.div d2 h2).const_add 1).log h3).const_mul 3).sub
    ((d1.inv h1).const_mul 2)).add (((d1.inv h1).pow 2).const_mul (1 / 2))).sub (d1.div d2 h2)
  refine d3.congr_deriv ?_
  have h4 : 1 + x / (x ^ 2 + x + 1) = (1 + x) ^ 2 / (x ^ 2 + x + 1) := by
    field_simp
    ring
  simp only [Pi.div_apply, h4, diff, Pi.inv_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

private theorem tendsto_diffPrim : Tendsto diffPrim atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => (1 + x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h1 : Tendsto (fun x : ℝ => (1 + x) / (x ^ 2 + x + 1)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero (𝕜 := ℝ))
    all_goals filter_upwards [eventually_gt_atTop 0] with x hx
    · positivity
    · rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hx]
      nlinarith
  have h2 : Tendsto (fun x : ℝ => x / (x ^ 2 + x + 1)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h1
    all_goals filter_upwards [eventually_gt_atTop 0] with x hx
    · positivity
    · gcongr
      linarith
  have h3 := (h2.const_add 1).log (by norm_num)
  have h := (((h3.const_mul 3).sub (h0.const_mul 2)).add ((h0.pow 2).const_mul (1 / 2))).sub h1
  norm_num only [Real.log_one] at h
  exact h.congr fun x => by simp only [diffPrim, one_div]

private theorem integral_diff : IntegrableOn diff (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), diff x = 5 / 2 := by
  have hd (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) := hasDerivAt_diffPrim hx
  have hn (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) := (diff_pos hx).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn tendsto_diffPrim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn tendsto_diffPrim]
  norm_num [diffPrim]

/-- **The mass shift that is left** after the renormalization of the inner loop is `5 / 8`. -/
theorem massShift_eq : massShift = 5 / 8 := by
  have e (x : ℝ) (hx : 0 < x) : IntegrableOn (fun s => sq x * diff x * Real.exp (-s * sq x))
      (Ioi 0) ∧ ∫ s in Ioi (0 : ℝ), sq x * diff x * Real.exp (-s * sq x) = diff x := by
    have h0 := sq_pos hx
    have h1 (s : ℝ) : -s * sq x = -sq x * s := by ring
    simp only [h1]
    refine ⟨(integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _, ?_⟩
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  have hm := measurable_sq
  have hm' := measurable_diff
  have hi : Integrable (fun p : ℝ × ℝ => sq p.2 * diff p.2 * Real.exp (-p.1 * sq p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' (by fun_prop : Measurable _).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (e x hx).1
    · refine integral_diff.1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h (s : ℝ) : 0 ≤ sq x * diff x * Real.exp (-s * sq x) :=
        mul_nonneg (mul_pos (sq_pos hx) (diff_pos hx)).le (Real.exp_pos _).le
      simp only [Real.norm_of_nonneg (h _)]
      exact (e x hx).2.symm
  rw [massShift, setIntegral_congr_fun measurableSet_Ioi fun s hs => massRen_eq hs,
    integral_const_mul, integral_integral_swap
      (f := fun s x : ℝ => sq x * diff x * Real.exp (-s * sq x)) hi,
    setIntegral_congr_fun measurableSet_Ioi fun x hx => (e x hx).2, integral_diff.2]
  norm_num

/-! ### The same number from `d` dimensions -/

section Dim

open QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal QED.ThreeLoopE
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.QuenchedLoop.Num (massOneValue massOneValue_eq)

private theorem irr_real {d : ℝ} (hd : Irrational d) : Irr (d : ℂ) := fun q h =>
  hd ⟨q, by exact_mod_cast h.symm⟩

/-- **The value of the unit tadpole** is `Γ(1 - d / 2)`, for all irrational `d > 2`. -/
theorem tadpole_value_irr {d : ℝ} (hd : Irrational d) (h2 : 2 < d) :
    ctTFacet.one d = Real.Gamma (1 - d / 2) := by
  have hi := irr_real hd
  have h := ctTSplit.hasVal_one hi (by linarith) (by
    rw [FacetFamily.Split.s, show ctTFacet.Lp = 2 from rfl]
    simp
    linarith)
  have h' := hasVal_rpow_exp zero_le_one (GaussForm.irr_half hi)
  rw [h.unique (h'.congr fun b hb => ?_), expVal, ite_eq_right one_ne_zero, div_one,
    Real.one_rpow, one_mul]
  · congr 2
    ring
  · have hb := mem_orth.1 hb 0
    have hU : ctTSplit.U.eval b = b 0 := by
      simp [ctTSplit, FacetFamily.Split.ofCheck, ctTU, NPoly.eval, mono]
    have hΦ : ctTSplit.Φ.eval b = b 0 ^ 2 := by
      simp [ctTSplit, FacetFamily.Split.ofCheck, ctTΦ, NPoly.eval, mono]
    rw [FacetFamily.Split.schw, hU, hΦ, show b 0 ^ 2 / b 0 = b 0 by field_simp]
    simp [neg_div]

/-- **The one-loop mass constant** is `Γ(2 - d / 2) (d - 1) / (d - 3)`, for all irrational
`d > 2`. -/
theorem massOneValue_gamma {d : ℝ} (hd : Irrational d) (h2 : 2 < d) :
    massOneValue d = ((Real.Gamma (2 - d / 2) * (d - 1) / (d - 3) : ℝ) : ℂ) := by
  have h3 : d - 3 ≠ 0 := fun h => hd ⟨3, by push_cast; linarith⟩
  have h1 : 1 - d / 2 ≠ 0 := by linarith
  have h4 : d - 2 ≠ 0 := by linarith
  rw [massOneValue_eq (irr_real hd), tadpole_value_irr hd h2,
    show 2 - d / 2 = 1 - d / 2 + 1 by ring, Real.Gamma_add_one h1]
  norm_cast
  field_simp
  ring

/-- The difference of the one-loop mass constant and the tadpole of the subtraction at zero
momentum, in closed form. -/
private theorem dim_closed {d : ℝ} (h2 : 2 < d) (h3 : d - 3 ≠ 0) (h4 : d ≠ 4) :
    Real.Gamma (2 - d / 2) * (d - 1) / (d - 3) / 4 - Real.Gamma (2 - d / 2) / 4 *
        (2 * d / (d - 2) - (4 - d) - (d - 2) ^ 2 / d) =
      Real.Gamma (3 - d / 2) * (1 / (d - 3) - 1 / (d - 2) + 1 / (2 * d)) := by
  have h5 : 2 - d / 2 ≠ 0 := fun h => h4 (by linarith)
  have h6 : d - 2 ≠ 0 := by linarith
  have h7 : d ≠ 0 := by linarith
  rw [show 3 - d / 2 = 2 - d / 2 + 1 by ring, Real.Gamma_add_one h5]
  field_simp
  ring

/-- **The mass shift from `d` dimensions**: a quarter of the one-loop mass constant minus the
tadpole of the subtraction at zero momentum, with traces in the dimension `d`, tends to
`massShift` as `d → 4` through the irrational numbers, from both sides. -/
theorem massShift_dim : Tendsto (fun d : ℝ => massOneValue d / 4 -
    ((Real.Gamma (2 - d / 2) / 4 * (2 * d / (d - 2) - (4 - d) - (d - 2) ^ 2 / d) : ℝ) : ℂ))
      (𝓝[{d | Irrational d}] 4) (𝓝 (massShift : ℂ)) := by
  have hG : ContinuousAt (fun d : ℝ => Real.Gamma (3 - d / 2)) 4 := by
    refine ContinuousAt.comp (g := Real.Gamma)
      (Real.differentiableAt_Gamma fun m => ?_).continuousAt (by fun_prop)
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    norm_num
    linarith
  have hc : ContinuousAt (fun d : ℝ =>
      Real.Gamma (3 - d / 2) * (1 / (d - 3) - 1 / (d - 2) + 1 / (2 * d))) 4 :=
    hG.mul (by fun_prop (disch := norm_num))
  have ht := hc.tendsto
  rw [show Real.Gamma (3 - 4 / 2) * (1 / (4 - 3) - 1 / (4 - 2) + 1 / (2 * 4)) = massShift by
    rw [massShift_eq, show (3 : ℝ) - 4 / 2 = 1 by norm_num, Real.Gamma_one]; norm_num] at ht
  refine ((Complex.continuous_ofReal.tendsto _).comp
    (ht.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds
    (show (3 : ℝ) < 4 by norm_num))] with d hd h3
  have h3 : 3 < d := h3
  rw [Function.comp_apply, massOneValue_gamma hd (by linarith),
    ← dim_closed (by linarith) (by linarith) (hd.ne_nat 4)]
  push_cast
  ring

/-- The limit through the dimensions `4 < d < 5` that group III uses. -/
theorem massShift_toFour : Tendsto (fun d : ℝ => massOneValue d / 4 -
    ((Real.Gamma (2 - d / 2) / 4 * (2 * d / (d - 2) - (4 - d) - (d - 2) ^ 2 / d) : ℝ) : ℂ))
      QED.FourLoop.SetThree.Num.toFour (𝓝 (massShift : ℂ)) :=
  massShift_dim.mono_left (nhdsWithin_mono _ fun _ hd => hd.2.2)

end Dim

end QED.FourLoop.LoopB.Joint

end
