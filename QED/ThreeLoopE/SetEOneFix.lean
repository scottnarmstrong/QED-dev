/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-loop densities at a fixed photon parameter

The photon has the parameter `a > 0`, the electron line `f`; `V = a + f`. The weight is
`oneW d a f = V ^ (-d/2) exp (-f²/V)`.

* `Tame`: continuous functions of `f` that grow slower than every exponential; they are integrable
  against the weight (`Tame.integrableOn`).
* `integral_nNum`: the lifted mass numerator `f N` has the integral `-m1Fix d a`. The difference to
  the density of the self-energy is a total derivative with a boundary term at `f = 0`.
* `integral_sharp`: the integral of an ultraviolet factor, whose exponential does not contain `f`.
-/

public section

open MeasureTheory Set Filter Asymptotics Real

namespace QED.ThreeLoopE.OneFix

/-- The weight of the one-loop electron line. -/
@[expose] noncomputable def oneW (d a f : ℝ) : ℝ :=
  (a + f) ^ (-(d / 2)) * exp (-(f ^ 2 / (a + f)))

/-! ### Convergence -/

/-- Continuous, and smaller than every growing exponential. -/
@[expose] def Tame (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Ici 0) ∧ ∀ ε > 0, g =O[atTop] fun f => exp (ε * f)

theorem Tame.add {g h : ℝ → ℝ} (hg : Tame g) (hh : Tame h) : Tame fun f => g f + h f :=
  ⟨hg.1.add hh.1, fun ε hε => (hg.2 ε hε).add (hh.2 ε hε)⟩

theorem Tame.mul {g h : ℝ → ℝ} (hg : Tame g) (hh : Tame h) : Tame fun f => g f * h f := by
  refine ⟨hg.1.mul hh.1, fun ε hε => ?_⟩
  refine ((hg.2 _ (half_pos hε)).mul (hh.2 _ (half_pos hε))).congr_right fun f => ?_
  rw [← exp_add]; ring_nf

theorem Tame.const (c : ℝ) : Tame fun _ => c := by
  refine ⟨continuousOn_const, fun ε hε => IsBigO.of_bound |c| ?_⟩
  filter_upwards [eventually_ge_atTop 0] with f hf
  rw [norm_eq_abs, norm_of_nonneg (exp_pos _).le]
  exact le_mul_of_one_le_right (abs_nonneg c) (one_le_exp (by positivity))

theorem Tame.id : Tame fun f => f := by
  refine ⟨continuousOn_id, fun ε hε => IsBigO.of_bound ε⁻¹ ?_⟩
  filter_upwards [eventually_ge_atTop 0] with f hf
  rw [norm_of_nonneg hf, norm_of_nonneg (exp_pos _).le, ← div_eq_inv_mul, le_div_iff₀ hε]
  linarith [add_one_le_exp (ε * f), mul_comm ε f]

theorem Tame.pow {g : ℝ → ℝ} (hg : Tame g) : ∀ n : ℕ, Tame fun f => g f ^ n
  | 0 => by simpa using Tame.const 1
  | n + 1 => by simpa only [pow_succ] using (hg.pow n).mul hg

theorem Tame.sub {g h : ℝ → ℝ} (hg : Tame g) (hh : Tame h) : Tame fun f => g f - h f := by
  simpa [sub_eq_add_neg] using hg.add ((Tame.const (-1)).mul hh)

theorem Tame.inv {a : ℝ} (ha : 0 < a) : Tame fun f => (a + f)⁻¹ := by
  have hc : ContinuousOn (fun f : ℝ => (a + f)⁻¹) (Ici 0) :=
    ContinuousOn.inv₀ (by fun_prop) fun f hf => (add_pos_of_pos_of_nonneg ha hf).ne'
  refine ⟨hc, fun ε hε => IsBigO.trans (IsBigO.of_bound a⁻¹ ?_) ((Tame.const 1).2 ε hε)⟩
  filter_upwards [eventually_ge_atTop 0] with f hf
  rw [norm_of_nonneg (by positivity), norm_one, mul_one]
  exact inv_anti₀ ha (by linarith)

theorem Tame.div {a : ℝ} (ha : 0 < a) : Tame fun f => f / (a + f) := by
  simpa only [div_eq_mul_inv] using Tame.id.mul (Tame.inv ha)

theorem continuousOn_oneW (d : ℝ) {a : ℝ} (ha : 0 < a) : ContinuousOn (oneW d a) (Ici 0) := by
  have h (f : ℝ) (hf : f ∈ Ici 0) : a + f ≠ 0 := (add_pos_of_pos_of_nonneg ha hf).ne'
  exact (ContinuousOn.rpow_const (by fun_prop) fun f hf => .inl (h f hf)).mul
    (ContinuousOn.rexp (ContinuousOn.neg (ContinuousOn.div (by fun_prop) (by fun_prop) h)))

theorem isBigO_oneW {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    oneW d a =O[atTop] fun f => exp (-f) := by
  refine IsBigO.of_bound (a ^ (-(d / 2)) * exp a) ?_
  filter_upwards [eventually_ge_atTop 0] with f hf
  have h0 : 0 < a + f := by linarith
  rw [oneW, norm_of_nonneg (by positivity), norm_of_nonneg (exp_pos _).le, mul_assoc, ← exp_add]
  refine mul_le_mul (rpow_le_rpow_of_nonpos ha (by linarith) (by linarith))
    (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)
  rw [neg_le, le_div_iff₀ h0]
  nlinarith [sq_nonneg a]

theorem Tame.isBigO {d a : ℝ} (hd : 0 < d) (ha : 0 < a) {g : ℝ → ℝ} (hg : Tame g) :
    (fun f => g f * oneW d a f) =O[atTop] fun f => exp (-(1 / 2) * f) := by
  refine ((hg.2 (1 / 2) (by norm_num)).mul (isBigO_oneW hd ha)).congr_right fun f => ?_
  rw [← exp_add]; ring_nf

theorem Tame.integrableOn {d a : ℝ} (hd : 0 < d) (ha : 0 < a) {g : ℝ → ℝ} (hg : Tame g) :
    IntegrableOn (fun f => g f * oneW d a f) (Ioi 0) :=
  integrable_of_isBigO_exp_neg (by norm_num) (hg.1.mul (continuousOn_oneW d ha)) (hg.isBigO hd ha)

theorem Tame.tendsto {d a : ℝ} (hd : 0 < d) (ha : 0 < a) {g : ℝ → ℝ} (hg : Tame g) :
    Tendsto (fun f => g f * oneW d a f) atTop (nhds 0) := by
  refine (hg.isBigO hd ha).trans_tendsto (tendsto_exp_atBot.comp ?_)
  exact tendsto_id.const_mul_atTop_of_neg (by norm_num)

/-! ### The mass numerator -/

/-- The numerator of twice the self-energy, in `w = 1/V` and `x = f/V`: the labels of `f1a` lifted to
the powers `(1, 1)`. -/
@[expose] noncomputable def s0Num (d w x : ℝ) : ℝ :=
  (-d ^ 2 * w + 2 * d * w + 2 * d * x ^ 2 - 4 * x ^ 2 + 8) / 2

/-- The numerator of the self-energy with a mass insertion, lifted to the powers `(1, 2)`. -/
@[expose] noncomputable def s1Num (d w x : ℝ) : ℝ := d ^ 2 * w - 2 * d * x ^ 2 + 8 * x - 8

/-- The numerator of the mass factor of the two-loop density. -/
@[expose] noncomputable def nNum (d w x : ℝ) : ℝ :=
  -d ^ 2 * w * x + 2 * d * x ^ 3 - 4 * d * x ^ 2 + 4 * w * x - 4 * w - 4 * x ^ 3 + 12 * x ^ 2 - 8 * x

/-- Twice the one-loop self-energy on the mass shell, at the fixed photon parameter `a`. The second
summand is the label `(1, 0)`, whose sector is scaleless. -/
@[expose] noncomputable def m1Fix (d a : ℝ) : ℝ :=
  (∫ f in Ioi 0, s0Num d (a + f)⁻¹ (f / (a + f)) * oneW d a f) + (d - 2) * a ^ (-(d / 2))

/-- Twice the derivative of the one-loop self-energy in the mass, at the fixed photon parameter. -/
@[expose] noncomputable def s1Fix (d a : ℝ) : ℝ :=
  ∫ f in Ioi 0, f * s1Num d (a + f)⁻¹ (f / (a + f)) * oneW d a f

section

variable {d a : ℝ}

theorem tame_s0Num (d : ℝ) (ha : 0 < a) : Tame fun f => s0Num d (a + f)⁻¹ (f / (a + f)) := by
  have hw := Tame.inv ha
  have hx := Tame.div ha
  have h := ((((Tame.const (-d ^ 2 + 2 * d)).mul hw).add
    ((Tame.const (2 * d - 4)).mul (hx.pow 2))).add (Tame.const 8)).mul (Tame.const (1 / 2))
  convert h using 2 with f
  rw [s0Num]; ring

theorem tame_s1Num (d : ℝ) (ha : 0 < a) : Tame fun f => f * s1Num d (a + f)⁻¹ (f / (a + f)) := by
  have hw := Tame.inv ha
  have hx := Tame.div ha
  exact Tame.id.mul ((((Tame.const (d ^ 2)).mul hw).sub ((Tame.const (2 * d)).mul (hx.pow 2))).add
    ((Tame.const 8).mul hx) |>.sub (Tame.const 8))

theorem tame_nNum (d : ℝ) (ha : 0 < a) : Tame fun f => f * nNum d (a + f)⁻¹ (f / (a + f)) := by
  have hw := Tame.inv ha
  have hx := Tame.div ha
  have h := Tame.id.mul (((((Tame.const (4 - d ^ 2)).mul (hw.mul hx)).add
    ((Tame.const (2 * d - 4)).mul (hx.pow 3))).add ((Tame.const (12 - 4 * d)).mul (hx.pow 2))).sub
      (((Tame.const 4).mul hw).add ((Tame.const 8).mul hx)))
  convert h using 2 with f
  rw [nNum]; ring

theorem hasDerivAt_oneW (d : ℝ) {f : ℝ} (h : 0 < a + f) :
    HasDerivAt (oneW d a) ((-(d / 2) * (a + f)⁻¹ - (2 * (f / (a + f)) - (f / (a + f)) ^ 2)) *
      oneW d a f) f := by
  have h1 : HasDerivAt (fun f => a + f) 1 f := (hasDerivAt_id f).const_add a
  have h2 := (h1.rpow_const (p := -(d / 2)) (.inl h.ne')).mul
    ((((hasDerivAt_id f).pow 2).div h1 h.ne').neg.exp)
  refine h2.congr_deriv ?_
  rw [oneW, rpow_sub_one h.ne']
  simp only [id, Pi.pow_apply, Pi.neg_apply, Pi.div_apply]
  field_simp
  ring

/-- **The mass factor**: up to a total derivative it is the density of the self-energy. -/
theorem integral_nNum (hd : 0 < d) (ha : 0 < a) :
    ∫ f in Ioi 0, f * nNum d (a + f)⁻¹ (f / (a + f)) * oneW d a f = -m1Fix d a := by
  have hF : Tame fun f => d - 2 + 4 * f + 2 * (d - 2) * (f * (f / (a + f))) :=
    ((Tame.const _).add ((Tame.const 4).mul Tame.id)).add
      ((Tame.const _).mul (Tame.id.mul (Tame.div ha)))
  have hN := (tame_nNum d ha).integrableOn hd ha
  have hS := (tame_s0Num d ha).integrableOn hd ha
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun f => (d - 2 + 4 * f + 2 * (d - 2) * (f * (f / (a + f)))) * oneW d a f)
    (f' := fun f => f * nNum d (a + f)⁻¹ (f / (a + f)) * oneW d a f +
      s0Num d (a + f)⁻¹ (f / (a + f)) * oneW d a f)
    ((hF.1.mul (continuousOn_oneW d ha)) 0 self_mem_Ici) (fun f hf => ?_) (hN.add hS)
    (hF.tendsto hd ha)
  · rw [integral_add hN hS] at h
    rw [m1Fix, ← sub_eq_zero, sub_neg_eq_add, ← add_assoc, h, oneW]
    simp
  · have h0 : 0 < a + f := add_pos ha hf
    have h1 : HasDerivAt (fun f => a + f) 1 f := (hasDerivAt_id f).const_add a
    have h2 := (((hasDerivAt_id f).const_mul 4).const_add (d - 2)).add
      (((hasDerivAt_id f).mul ((hasDerivAt_id f).div h1 h0.ne')).const_mul (2 * (d - 2)))
    refine (h2.mul (hasDerivAt_oneW d h0)).congr_deriv ?_
    simp only [id, nNum, s0Num, Pi.add_apply, Pi.mul_apply, Pi.div_apply]
    field_simp
    ring

/-! ### The ultraviolet factors -/

theorem integral_shift {s : ℝ} (hs : 1 < s) (ha : 0 < a) :
    IntegrableOn (fun f => (a + f) ^ (-s)) (Ioi 0) ∧
      ∫ f in Ioi 0, (a + f) ^ (-s) = a ^ (1 - s) / (s - 1) := by
  have h1 : (Ioi 0 : Set ℝ) = (fun f => a + f) ⁻¹' Ioi a := by ext; simp
  have h2 := measurePreserving_add_left volume a
  have h3 := (Homeomorph.addLeft a).measurableEmbedding
  constructor
  · rw [h1]
    exact (h2.integrableOn_comp_preimage h3).2 (integrableOn_Ioi_rpow_of_lt (by linarith) ha)
  · rw [h1, h2.setIntegral_preimage_emb h3 (fun v => v ^ (-s)),
      integral_Ioi_rpow_of_lt (by linarith) ha, ← neg_div_neg_eq, neg_neg]
    congr 1 <;> ring_nf

/-- **An ultraviolet factor**, for `d > 2`. -/
theorem integral_sharp (hd : 2 < d) (ha : 0 < a) (p q : ℝ) :
    IntegrableOn (fun f => f * ((a + f)⁻¹ * (p + q * (f / (a + f)))) * (a + f) ^ (-(d / 2)))
      (Ioi 0) ∧
    ∫ f in Ioi 0, f * ((a + f)⁻¹ * (p + q * (f / (a + f)))) * (a + f) ^ (-(d / 2)) =
      (4 * p / (d * (d - 2)) + 16 * q / ((d + 2) * d * (d - 2))) * a ^ (1 - d / 2) := by
  obtain ⟨i0, e0⟩ := integral_shift (s := d / 2) (by linarith) ha
  obtain ⟨i1, e1⟩ := integral_shift (s := d / 2 + 1) (by linarith) ha
  obtain ⟨i2, e2⟩ := integral_shift (s := d / 2 + 2) (by linarith) ha
  have h : EqOn (fun f => f * ((a + f)⁻¹ * (p + q * (f / (a + f)))) * (a + f) ^ (-(d / 2)))
      (fun f => (p + q) * (a + f) ^ (-(d / 2)) - a * (p + 2 * q) * (a + f) ^ (-(d / 2 + 1)) +
        a ^ 2 * q * (a + f) ^ (-(d / 2 + 2))) (Ioi 0) := fun f hf => by
    have h0 : 0 < a + f := add_pos ha hf
    simp only [neg_add, rpow_add h0, rpow_neg_one, rpow_neg h0.le 2, rpow_two]
    field_simp
    ring
  have j : IntegrableOn (fun f => (p + q) * (a + f) ^ (-(d / 2)) -
      a * (p + 2 * q) * (a + f) ^ (-(d / 2 + 1))) (Ioi 0) := (i0.const_mul _).sub (i1.const_mul _)
  refine ⟨IntegrableOn.congr_fun (Integrable.add j (i2.const_mul (a ^ 2 * q))) h.symm
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_add j (i2.const_mul _),
    integral_sub (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, e0, e1, e2, show 1 - (d / 2 + 1) = 1 - d / 2 + -1 by ring,
    show 1 - (d / 2 + 2) = 1 - d / 2 + -2 by ring, rpow_add ha, rpow_add ha, rpow_neg_one,
    rpow_neg ha.le 2, rpow_two, show d / 2 - 1 = (d - 2) / 2 by ring,
    show d / 2 + 1 - 1 = d / 2 by ring, show d / 2 + 2 - 1 = (d + 2) / 2 by ring]
  have : d - 2 ≠ 0 := by linarith
  have : d + 2 ≠ 0 := by linarith
  have : d ≠ 0 := by linarith
  field_simp
  ring

end

end QED.ThreeLoopE.OneFix
