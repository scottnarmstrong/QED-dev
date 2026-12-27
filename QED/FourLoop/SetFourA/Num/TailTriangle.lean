/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemMain
public import QED.TotalProof.LblGrow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The triangle integral with two long sides and one short side

With `z = 1 - x - y` the three denominators

  `1 + U² (x y + x z) + q² y z`, `1 + U² (x y + y z) + q² x z`, `1 + U² (x z + y z) + q² x y`

have the same integral of the inverse square over the triangle. It is at most
`64 (1 + log⁺ U) / (U² (1 + q²))` for `0 ≤ q ≤ U` (`integral_shortForm_le`), and at most the area.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl (feynTri measurableSet_feynTri setIntegral_feynTri volume_feynTri_lt_top)

namespace QED.FourLoop.SetFourA.Num.Tail

/-- The three denominators; the index is the vertex opposite to the short side. -/
def shortForm (U q : ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![1 + U ^ 2 * (p.1 * p.2 + p.1 * (1 - p.1 - p.2)) + q ^ 2 * (p.2 * (1 - p.1 - p.2)),
    1 + U ^ 2 * (p.1 * p.2 + p.2 * (1 - p.1 - p.2)) + q ^ 2 * (p.1 * (1 - p.1 - p.2)),
    1 + U ^ 2 * (p.1 * (1 - p.1 - p.2) + p.2 * (1 - p.1 - p.2)) + q ^ 2 * (p.1 * p.2)]

theorem one_le_shortForm (U q : ℝ) {p : ℝ × ℝ} (hp : p ∈ feynTri) (k : Fin 3) :
    1 ≤ shortForm U q p k := by
  have h₁ := hp.1.le
  have h₂ := hp.2.1.le
  have h₃ : 0 ≤ 1 - p.1 - p.2 := by linarith [hp.2.2]
  fin_cases k <;> simp only [shortForm, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    nlinarith [mul_nonneg (sq_nonneg U) (mul_nonneg h₁ h₂), mul_nonneg (sq_nonneg U)
      (mul_nonneg h₁ h₃), mul_nonneg (sq_nonneg U) (mul_nonneg h₂ h₃), mul_nonneg (sq_nonneg q)
      (mul_nonneg h₁ h₂), mul_nonneg (sq_nonneg q) (mul_nonneg h₁ h₃), mul_nonneg (sq_nonneg q)
      (mul_nonneg h₂ h₃)]

theorem measurable_shortForm (U q : ℝ) (k : Fin 3) : Measurable fun p => shortForm U q p k := by
  fin_cases k <;> simp only [shortForm, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

theorem integrableOn_shortForm (U q : ℝ) (k : Fin 3) :
    IntegrableOn (fun p => (shortForm U q p k ^ 2)⁻¹) feynTri := by
  refine Measure.integrableOn_of_bounded (M := 1) volume_feynTri_lt_top.ne
    ((measurable_shortForm U q k).pow_const 2).inv.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_feynTri fun p hp => ?_)
  have h := one_le_shortForm U q hp k
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h)

/-! ### The symmetries of the triangle -/

/-- The exchange of the first two coordinates. -/
def flipFirst : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.prodComm

/-- The exchange of the last two coordinates. -/
def flipLast : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.ofInvolutive (fun p => (p.1, 1 - p.1 - p.2))
    (fun p => by ext <;> simp) (by fun_prop)

theorem preserving_flipFirst : MeasurePreserving flipFirst volume volume :=
  Measure.measurePreserving_swap

theorem preserving_flipLast : MeasurePreserving flipLast volume volume := by
  refine MeasurePreserving.skew_product (g := fun x y => 1 - x - y) (MeasurePreserving.id volume)
    (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  exact (Measure.measurePreserving_sub_left volume (1 - x)).map_eq

theorem preimage_flipFirst : flipFirst ⁻¹' feynTri = feynTri := by
  ext p
  change (0 < p.2 ∧ 0 < p.1 ∧ p.2 + p.1 < 1) ↔ (0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1)
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₂, h₁, by linarith⟩

theorem preimage_flipLast : flipLast ⁻¹' feynTri = feynTri := by
  ext p
  change (0 < p.1 ∧ 0 < 1 - p.1 - p.2 ∧ p.1 + (1 - p.1 - p.2) < 1) ↔
    (0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1)
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁, by linarith, by linarith⟩

theorem integral_flipFirst (f : ℝ × ℝ → ℝ) :
    ∫ p in feynTri, f (flipFirst p) = ∫ p in feynTri, f p := by
  have h := preserving_flipFirst.setIntegral_preimage_emb flipFirst.measurableEmbedding f feynTri
  rwa [preimage_flipFirst] at h

theorem integral_flipLast (f : ℝ × ℝ → ℝ) :
    ∫ p in feynTri, f (flipLast p) = ∫ p in feynTri, f p := by
  have h := preserving_flipLast.setIntegral_preimage_emb flipLast.measurableEmbedding f feynTri
  rwa [preimage_flipLast] at h

/-- The three integrals are equal. -/
theorem integral_shortForm_eq (U q : ℝ) (k : Fin 3) :
    ∫ p in feynTri, (shortForm U q p k ^ 2)⁻¹ = ∫ p in feynTri, (shortForm U q p 0 ^ 2)⁻¹ := by
  have one : ∫ p in feynTri, (shortForm U q p 1 ^ 2)⁻¹ =
      ∫ p in feynTri, (shortForm U q p 0 ^ 2)⁻¹ := by
    rw [← integral_flipFirst fun p => (shortForm U q p 0 ^ 2)⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    change ((1 + _ + _) ^ 2)⁻¹ = ((1 + U ^ 2 * (p.2 * p.1 + p.2 * (1 - p.2 - p.1)) +
      q ^ 2 * (p.1 * (1 - p.2 - p.1))) ^ 2)⁻¹
    congr 2; ring
  have two : ∫ p in feynTri, (shortForm U q p 2 ^ 2)⁻¹ =
      ∫ p in feynTri, (shortForm U q p 1 ^ 2)⁻¹ := by
    rw [← integral_flipLast fun p => (shortForm U q p 1 ^ 2)⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    change ((1 + _ + _) ^ 2)⁻¹ = ((1 + U ^ 2 * (p.1 * (1 - p.1 - p.2) +
      (1 - p.1 - p.2) * (1 - p.1 - (1 - p.1 - p.2))) +
        q ^ 2 * (p.1 * (1 - p.1 - (1 - p.1 - p.2)))) ^ 2)⁻¹
    congr 2; ring
  fin_cases k
  · rfl
  · exact one
  · exact two.trans one

/-! ### The estimate -/

theorem integral_inv_sq_linear {b c s : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    IntervalIntegrable (fun y => ((b + c * y) ^ 2)⁻¹) volume 0 s ∧
      ∫ y in (0 : ℝ)..s, ((b + c * y) ^ 2)⁻¹ = s / (b * (b + c * s)) := by
  have pos {y : ℝ} (hy : y ∈ uIcc 0 s) : 0 < b + c * y := by
    rw [uIcc_of_le hs] at hy
    have := mul_nonneg hc hy.1
    linarith
  have cont : ContinuousOn (fun y => ((b + c * y) ^ 2)⁻¹) (uIcc 0 s) :=
    ContinuousOn.inv₀ (by fun_prop) fun y hy => (pow_pos (pos hy) 2).ne'
  refine ⟨cont.intervalIntegrable, ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (f := fun y => y / (b * (b + c * y))) (f' := fun y => ((b + c * y) ^ 2)⁻¹) (fun y hy => by
      have h₀ := (pos hy).ne'
      have h₁ : HasDerivAt (fun y => b * (b + c * y)) (b * (c * 1)) y :=
        (((hasDerivAt_id y).const_mul c).const_add b).const_mul b
      refine ((hasDerivAt_id y).div h₁ (mul_ne_zero hb.ne' h₀)).congr_deriv ?_
      simp only [id]
      field_simp
      ring) cont.intervalIntegrable
  rw [h]; simp

theorem integral_inv_linear {c : ℝ} (hc : 0 < c) :
    IntervalIntegrable (fun x => (1 + c * x)⁻¹) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, (1 + c * x)⁻¹ = Real.log (1 + c) / c := by
  have pos {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) 1) : 0 < 1 + c * x := by
    rw [uIcc_of_le zero_le_one] at hx
    have := mul_nonneg hc.le hx.1
    linarith
  have cont : ContinuousOn (fun x => (1 + c * x)⁻¹) (uIcc (0 : ℝ) 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun x hx => (pos hx).ne'
  refine ⟨cont.intervalIntegrable, ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x => Real.log (1 + c * x) / c) (f' := fun x => (1 + c * x)⁻¹) (fun x hx => by
      have h₁ : HasDerivAt (fun x => 1 + c * x) (c * 1) x :=
        ((hasDerivAt_id x).const_mul c).const_add 1
      convert (h₁.log (pos hx).ne').div_const c using 1
      field_simp) cont.intervalIntegrable
  rw [h]; simp

/-- The integral over the second coordinate. -/
theorem inner_le {U q x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖∫ y in (0 : ℝ)..(1 - x), (shortForm U q (x, y) 0 ^ 2)⁻¹‖ ≤
      2 * (1 - x) / ((1 + U ^ 2 * (x * (1 - x))) *
        (1 + U ^ 2 * (x * (1 - x)) + q ^ 2 * (1 - x) ^ 2 / 2)) := by
  obtain ⟨h₀, h₁⟩ := hx
  have hs : 0 < 1 - x := by linarith
  set s := 1 - x with hs'
  set b := 1 + U ^ 2 * (x * s) with hb'
  have hb : 1 ≤ b := by have : 0 ≤ U ^ 2 * (x * s) := by positivity
                        linarith
  have hb₀ : 0 < b := by linarith
  have hc : 0 ≤ q ^ 2 * s / 2 := by positivity
  obtain ⟨i₁, e₁⟩ := integral_inv_sq_linear hb₀ hc hs.le
  have i₂ := (i₁.comp_sub_left s).symm
  rw [sub_zero, sub_self] at i₂
  have e₂ : ∫ y in (0 : ℝ)..s, ((b + q ^ 2 * s / 2 * (s - y)) ^ 2)⁻¹ =
      ∫ y in (0 : ℝ)..s, ((b + q ^ 2 * s / 2 * y) ^ 2)⁻¹ := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := s)
      (fun y => ((b + q ^ 2 * s / 2 * y) ^ 2)⁻¹) s
    rwa [sub_zero, sub_self] at this
  refine (intervalIntegral.norm_integral_le_of_norm_le hs.le (g := fun y =>
    ((b + q ^ 2 * s / 2 * y) ^ 2)⁻¹ + ((b + q ^ 2 * s / 2 * (s - y)) ^ 2)⁻¹)
      (Filter.Eventually.of_forall fun y hy => ?_) (i₁.add i₂)).trans (le_of_eq ?_)
  · have hy₀ := hy.1.le
    have hy₁ : 0 ≤ s - y := by linarith [hy.2]
    have e : shortForm U q (x, y) 0 = b + q ^ 2 * (y * (s - y)) := by
      change 1 + U ^ 2 * (x * y + x * (1 - x - y)) + q ^ 2 * (y * (1 - x - y)) = _
      rw [hb', hs']; ring
    rw [e, Real.norm_of_nonneg (by positivity)]
    rcases le_total y (s - y) with h | h
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      have : q ^ 2 * s / 2 * y ≤ q ^ 2 * (y * (s - y)) := by
        nlinarith [mul_nonneg (sq_nonneg q) (mul_nonneg hy₀ (sub_nonneg.mpr h))]
      gcongr
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have : q ^ 2 * s / 2 * (s - y) ≤ q ^ 2 * (y * (s - y)) := by
        nlinarith [mul_nonneg (sq_nonneg q) (mul_nonneg hy₁ (sub_nonneg.mpr h))]
      gcongr
  · rw [intervalIntegral.integral_add i₁ i₂, e₂, e₁]
    ring

theorem outer_le {U q x : ℝ} (hU : 0 < U) (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * (1 - x) / ((1 + U ^ 2 * (x * (1 - x))) *
        (1 + U ^ 2 * (x * (1 - x)) + q ^ 2 * (1 - x) ^ 2 / 2)) ≤
      8 / (1 + q ^ 2) * (1 + U ^ 2 / 2 * x)⁻¹ + 4 / U ^ 2 * (1 + U ^ 2 / 2 * (1 - x))⁻¹ := by
  obtain ⟨h₀, h₁⟩ := hx
  have hs : 0 < 1 - x := by linarith
  have hb : 0 ≤ U ^ 2 * (x * (1 - x)) := by positivity
  rcases le_total x (1 / 2) with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have k₁ : 1 + U ^ 2 / 2 * x ≤ 1 + U ^ 2 * (x * (1 - x)) := by
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg U) h₀.le) (sub_nonneg.mpr h)]
    have k₂ : 2 * (1 - x) * (1 + q ^ 2) ≤
        8 * (1 + U ^ 2 * (x * (1 - x)) + q ^ 2 * (1 - x) ^ 2 / 2) := by
      nlinarith [mul_nonneg (sq_nonneg q) (mul_nonneg hs.le (sub_nonneg.mpr h))]
    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = 2 * (1 - x) * (1 + q ^ 2) * (1 + U ^ 2 / 2 * x) := by ring
      _ ≤ 8 * (1 + U ^ 2 * (x * (1 - x)) + q ^ 2 * (1 - x) ^ 2 / 2) *
          (1 + U ^ 2 * (x * (1 - x))) := by gcongr
      _ = _ := by ring
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have k₁ : 1 + U ^ 2 / 2 * (1 - x) ≤ 1 + U ^ 2 * (x * (1 - x)) := by
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg U) hs.le) (sub_nonneg.mpr h)]
    have k₂ : 2 * (1 - x) * U ^ 2 ≤ 4 * (1 + U ^ 2 * (x * (1 - x)) + q ^ 2 * (1 - x) ^ 2 / 2) := by
      have : 0 ≤ q ^ 2 * (1 - x) ^ 2 / 2 := by positivity
      nlinarith
    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = 2 * (1 - x) * U ^ 2 * (1 + U ^ 2 / 2 * (1 - x)) := by ring
      _ ≤ 4 * (1 + U ^ 2 * (x * (1 - x)) + q ^ 2 * (1 - x) ^ 2 / 2) *
          (1 + U ^ 2 * (x * (1 - x))) := by gcongr
      _ = _ := by ring

theorem integral_shortForm_le_log {U q : ℝ} (hU : 0 < U) :
    ∫ p in feynTri, (shortForm U q p 0 ^ 2)⁻¹ ≤
      (8 / (1 + q ^ 2) + 4 / U ^ 2) * (2 * Real.log (1 + U ^ 2 / 2) / U ^ 2) := by
  rw [setIntegral_feynTri (integrableOn_shortForm U q 0)]
  obtain ⟨i₁, e₁⟩ := integral_inv_linear (c := U ^ 2 / 2) (by positivity)
  have i₂ := (i₁.comp_sub_left 1).symm
  rw [sub_zero, sub_self] at i₂
  have e₂ := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun x => (1 + U ^ 2 / 2 * x)⁻¹) 1
  rw [sub_zero, sub_self, e₁] at e₂
  refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (g := fun x => 8 / (1 + q ^ 2) * (1 + U ^ 2 / 2 * x)⁻¹ +
      4 / U ^ 2 * (1 + U ^ 2 / 2 * (1 - x))⁻¹) ?_
        ((i₁.const_mul _).add (i₂.const_mul _))).trans (le_of_eq ?_))
  · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx₁ hx
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx₁⟩
    exact (inner_le hx').trans (outer_le hU hx')
  · rw [intervalIntegral.integral_add (i₁.const_mul _) (i₂.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e₁, e₂]
    field_simp

/-- The area of the triangle is at most `1`, which bounds the integral for every `U`, `q`. -/
theorem integral_shortForm_le_half (U q : ℝ) (k : Fin 3) :
    ∫ p in feynTri, (shortForm U q p k ^ 2)⁻¹ ≤ 1 / 2 := by
  have area : ∫ _p in feynTri, (1 : ℝ) = 1 / 2 := by
    rw [setIntegral_feynTri (integrableOn_const volume_feynTri_lt_top.ne)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    norm_num
  rw [← area]
  refine setIntegral_mono_on (integrableOn_shortForm U q k)
    (integrableOn_const volume_feynTri_lt_top.ne) measurableSet_feynTri fun p hp => ?_
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_shortForm U q hp k))

/-- **The triangle integral with two long sides and one short side.** -/
theorem integral_shortForm_le {U q : ℝ} (hU : 0 < U) (hq : 0 ≤ q) (hqU : q ≤ U) (k : Fin 3) :
    ∫ p in feynTri, (shortForm U q p k ^ 2)⁻¹ ≤
      64 * (1 + max 0 (Real.log U)) / (U ^ 2 * (1 + q ^ 2)) := by
  have hq' : q ^ 2 ≤ U ^ 2 := by gcongr
  rcases le_total U 1 with h | h
  · refine (integral_shortForm_le_half U q k).trans ?_
    have hU' : U ^ 2 ≤ 1 := pow_le_one₀ hU.le h
    rw [div_le_div_iff₀ two_pos (by positivity)]
    have : U ^ 2 * (1 + q ^ 2) ≤ 1 * 2 := by gcongr; linarith
    linarith [le_max_left 0 (Real.log U)]
  · rw [integral_shortForm_eq]
    refine (integral_shortForm_le_log hU).trans ?_
    have hl : 0 ≤ Real.log U := Real.log_nonneg h
    have hU' : 1 ≤ U ^ 2 := one_le_pow₀ h
    rw [max_eq_right hl]
    have k₁ : Real.log (1 + U ^ 2 / 2) ≤ 2 * (1 + Real.log U) := by
      have : 1 + U ^ 2 / 2 ≤ Real.exp 1 * U ^ 2 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
      refine (Real.log_le_log (by positivity) this).trans ?_
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
      push_cast; linarith
    have k₂ : 4 / U ^ 2 ≤ 8 / (1 + q ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have k₃ : 0 ≤ Real.log (1 + U ^ 2 / 2) := Real.log_nonneg (by linarith)
    calc _ ≤ (8 / (1 + q ^ 2) + 8 / (1 + q ^ 2)) * (2 * (2 * (1 + Real.log U)) / U ^ 2) := by
          gcongr
      _ = _ := by field_simp; ring

end QED.FourLoop.SetFourA.Num.Tail

end
