/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrals of rational functions times words over the half-line

A primitive with logarithmic expansions at both ends evaluates an integral over `(0, ∞)` as the
difference of the constant terms. The primitive of `(t + r) ^ (-(k + 1)) * mword w t` is found by
parts and partial fractions; its constant term at infinity is `mwordPole k r w`. Only the
integrability of the whole integrand is needed: single terms may diverge.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Polynomial
open QED.Polylog.HPL QED.ThreeLoopE

namespace QED.Polylog

/-- **Integration by a primitive with logarithmic expansions.** -/
theorem mword_integral_of_primitive {F f : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ t > 0, HasDerivAt F (f t) t) (hf : IntegrableOn f (Ioi 0))
    (h0 : MwordReg (𝓝[>] 0) F a) (h1 : MwordReg atTop F b) : ∫ t in Ioi 0, f t = b - a := by
  have ftc {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : ∫ t in x..y, f t = F y - F x := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hF t ?_) ?_
    · rw [uIcc_of_le hxy] at ht
      exact hx.trans_le ht.1
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
      exact hf.mono_set fun t ht => hx.trans ht.1
  have hf1 : IntegrableOn f (Ioi 1) := hf.mono_set (Ioi_subset_Ioi zero_le_one)
  have e1 : F 1 + ∫ t in Ioi 1, f t = b := by
    refine h1.eq_of_tendsto_atTop (((intervalIntegral_tendsto_integral_Ioi 1 hf1
      tendsto_id).const_add (F 1)).congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [id, ftc one_pos hx]
    ring
  have hf0 : IntegrableOn f (Icc 0 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hf.mono_set fun t ht => ht.1
  have e0 : F 1 - ∫ t in Ioc 0 1, f t = a := by
    refine h0.eq_of_tendsto_zero ?_
    have hc := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (a := 0) (b := 1) (f := f) (by rwa [uIcc_of_le zero_le_one])
    rw [uIcc_of_le zero_le_one] at hc
    have h2 := (hc 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left
      (nhdsWithin_mono 0 (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)))
    rw [nhdsWithin_Ioo_eq_nhdsGT one_pos] at h2
    rw [intervalIntegral.integral_of_le zero_le_one] at h2
    refine (h2.const_sub (F 1)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    rw [ftc hx.1 hx.2.le]
    ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hf.mono_set fun t ht => ht.1) hf1]
  linarith

/-- `f` has a primitive on `(0, ∞)` with regularized values `0` at `0` and `v` at infinity. -/
def MwordPrimitive (f : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ t > 0, HasDerivAt F (f t) t) ∧ MwordReg (𝓝[>] 0) F 0 ∧ MwordReg atTop F v

namespace MwordPrimitive

variable {f g : ℝ → ℝ} {v u : ℝ}

theorem integral (h : MwordPrimitive f v) (hf : IntegrableOn f (Ioi 0)) :
    ∫ t in Ioi 0, f t = v := by
  obtain ⟨F, h1, h2, h3⟩ := h
  rw [mword_integral_of_primitive h1 hf h2 h3, sub_zero]

theorem congr (h : MwordPrimitive f v) (hfg : ∀ t > 0, f t = g t) (hv : v = u) :
    MwordPrimitive g u := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, fun t ht => hfg t ht ▸ h1 t ht, h2, hv ▸ h3⟩

theorem zero : MwordPrimitive (fun _ => 0) 0 :=
  ⟨fun _ => 0, fun t _ => hasDerivAt_const t 0, mwordReg_const _ 0, mwordReg_const _ 0⟩

theorem add (hf : MwordPrimitive f v) (hg : MwordPrimitive g u) :
    MwordPrimitive (fun t => f t + g t) (v + u) := by
  obtain ⟨F, h1, h2, h3⟩ := hf
  obtain ⟨G, h4, h5, h6⟩ := hg
  exact ⟨fun t => F t + G t, fun t ht => (h1 t ht).add (h4 t ht), by simpa using h2.add h5,
    h3.add h6⟩

theorem const_mul (hf : MwordPrimitive f v) (q : ℝ) :
    MwordPrimitive (fun t => q * f t) (q * v) := by
  obtain ⟨F, h1, h2, h3⟩ := hf
  exact ⟨fun t => q * F t, fun t ht => (h1 t ht).const_mul q, by simpa using h2.const_mul q,
    h3.const_mul q⟩

theorem sum {β : Type*} (L : List β) {f : β → ℝ → ℝ} {v : β → ℝ}
    (h : ∀ q ∈ L, MwordPrimitive (f q) (v q)) :
    MwordPrimitive (fun t => (L.map fun q => f q t).sum) (L.map v).sum := by
  induction L with
  | nil => simpa using zero
  | cons q L ih =>
    simpa using (h q List.mem_cons_self).add (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

end MwordPrimitive

/-- A power of a pole at the base point. -/
theorem mwordReg_pole_zero {r : ℝ} (hr : 0 < r) (k : ℕ) :
    MwordReg (𝓝[>] 0) (fun t => ((t + r) ^ k)⁻¹) (r ^ k)⁻¹ := by
  have h1 : DifferentiableAt ℝ (fun t => ((t + r) ^ k)⁻¹) 0 :=
    ((differentiableAt_id.add_const r).pow k).inv (by simpa using (pow_pos hr k).ne')
  obtain ⟨C, hC⟩ := mwordFamily_lead (e := 0) (f := fun t => ((t + r) ^ k)⁻¹) h1.hasDerivAt
    rfl (Eventually.of_forall fun t => by simp)
  refine mwordReg_of_le_zero (A := C) one_pos (hC.mono fun t ht => ?_) (mwordReg_const _ _)
  simpa using ht

/-- A power of a pole at infinity. -/
theorem mwordReg_pole_atTop {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    MwordReg atTop (fun t => ((t + r) ^ (k + 1))⁻¹) 0 := by
  refine ⟨0, coeff_zero 0, fun n => ?_⟩
  simp only [eval_zero, sub_zero]
  refine mword_remainder_atTop (A := 1) one_pos ?_ n
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [one_mul, rpow_neg_one, abs_of_nonneg (by positivity)]
  refine inv_anti₀ (by linarith) ?_
  calc
    t ≤ t + r := by linarith
    _ ≤ (t + r) ^ (k + 1) := le_self_pow₀ (by linarith) (by omega)

theorem mword_pole_hasDerivAt {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (k : ℕ) :
    HasDerivAt (fun t => -((t + r) ^ (k + 1))⁻¹) ((k + 1) * ((t + r) ^ (k + 2))⁻¹) t := by
  have h0 : t + r ≠ 0 := by positivity
  refine ((((hasDerivAt_id' t).add_const r).fun_pow (k + 1)).fun_inv
    (pow_ne_zero _ h0)).fun_neg.congr_deriv ?_
  push_cast
  field_simp
  ring

/-- **Primitives for a pole of any order.** -/
theorem mwordPrimitive_pole {r : ℝ} {w : List ℝ} (hw : ∀ a ∈ w, 0 ≤ a) (k : ℕ)
    (hr : 0 < r ∨ k = 0 ∧ r = 0) :
    MwordPrimitive (fun t => ((t + r) ^ (k + 1))⁻¹ * mword w t) (mwordPole k r w) := by
  have hr0 : 0 ≤ r := hr.elim le_of_lt fun h => h.2.ge
  have base (w : List ℝ) (hw : ∀ a ∈ w, 0 ≤ a) :
      MwordPrimitive (fun t => (t + r)⁻¹ * mword w t) (mwordInf (r :: w)) := by
    have h : ∀ a ∈ r :: w, 0 ≤ a := List.forall_mem_cons.2 ⟨hr0, hw⟩
    exact ⟨mword (r :: w), fun t ht => mword_hasDerivAt h ht, by simpa using mword_reg_zero h,
      mword_reg_atTop h⟩
  induction w generalizing k with
  | nil =>
    cases k with
    | zero => exact (base [] hw).congr (fun t _ => by simp) rfl
    | succ k =>
      have hr := hr.resolve_right (by simp)
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      refine ⟨fun t => (k + 1 : ℝ)⁻¹ * (-((t + r) ^ (k + 1))⁻¹ + (r ^ (k + 1))⁻¹), fun t ht => ?_,
        ?_, ?_⟩
      · refine (((mword_pole_hasDerivAt hr0 ht k).add_const _).const_mul _).congr_deriv ?_
        simp only [show mword [] t = 1 from mwordK_nil _ _ _]
        field_simp
      · have := (((mwordReg_pole_zero hr (k + 1)).const_mul (-1)).add
          (mwordReg_const _ (r ^ (k + 1))⁻¹)).const_mul (k + 1 : ℝ)⁻¹
        simpa using this
      · have := (((mwordReg_pole_atTop hr0 k).const_mul (-1)).add
          (mwordReg_const _ (r ^ (k + 1))⁻¹)).const_mul (k + 1 : ℝ)⁻¹
        rw [mwordPole, mwordPoles, div_eq_inv_mul]
        simpa using this
  | cons c w ih =>
    obtain ⟨hc, hw'⟩ := List.forall_mem_cons.1 hw
    cases k with
    | zero => exact (base (c :: w) hw).congr (fun t _ => by simp) rfl
    | succ k =>
      have hr := hr.resolve_right (by simp)
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have ih (j : ℕ) := ih hw' j (Or.inl hr)
      -- the integral that is left after integration by parts
      have inner : MwordPrimitive (fun t => ((t + r) ^ (k + 1))⁻¹ * ((t + c)⁻¹ * mword w t))
          (if c = r then mwordPoles r w (k + 1) else
            mwordPoleStep (mwordPoles r w) (mwordInf (c :: w)) (r - c) (k + 1)) := by
        by_cases hcr : c = r
        · subst hcr
          rw [ite_eq_left rfl]
          exact (ih (k + 1)).congr (fun t ht => by rw [pow_succ _ (k + 1), mul_inv]; ring) rfl
        · rw [ite_eq_right hcr]
          have hd : r - c ≠ 0 := sub_ne_zero.2 (Ne.symm hcr)
          generalize k + 1 = m
          induction m with
          | zero =>
            exact ⟨mword (c :: w), fun t ht => by simpa using mword_hasDerivAt hw ht,
              by simpa using mword_reg_zero hw, mword_reg_atTop hw⟩
          | succ m ihm =>
            refine ((ihm.add ((ih m).const_mul (-1))).const_mul (r - c)⁻¹).congr
              (fun t ht => ?_) ?_
            · have h1 : t + r ≠ 0 := by positivity
              have h2 : t + c ≠ 0 := by positivity
              field_simp
              ring
            · rw [mwordPoleStep, mwordPole]
              ring
      obtain ⟨G, h1, h2, h3⟩ := inner
      have hne : c :: w ≠ [] := by simp
      have h4 := mword_reg_zero hw
      rw [ite_eq_right hne] at h4
      refine ⟨fun t => (k + 1 : ℝ)⁻¹ * (-((t + r) ^ (k + 1))⁻¹ * mword (c :: w) t + G t),
        fun t ht => ?_, ?_, ?_⟩
      · refine ((((mword_pole_hasDerivAt hr0 ht k).mul (mword_hasDerivAt hw ht)).add
          (h1 t ht)).const_mul _).congr_deriv ?_
        field_simp
        ring
      · have := (((mwordReg_pole_zero hr (k + 1)).const_mul (-1)).mul h4 |>.add h2).const_mul
          (k + 1 : ℝ)⁻¹
        simpa using this
      · have := (((mwordReg_pole_atTop hr0 k).const_mul (-1)).mul (mword_reg_atTop hw) |>.add
          h3).const_mul (k + 1 : ℝ)⁻¹
        rw [mwordPole, mwordPoles, div_eq_inv_mul]
        simpa using this

/-- **Integral of a sum of poles times words.** Only the sum has to be integrable. -/
theorem mword_integral {f : ℝ → ℝ} (L : List (ℝ × ℕ × ℝ × List ℝ))
    (hL : ∀ q ∈ L, (0 < q.2.2.1 ∨ q.2.1 = 0 ∧ q.2.2.1 = 0) ∧ ∀ r ∈ q.2.2.2, 0 ≤ r)
    (hf : IntegrableOn f (Ioi 0))
    (h : ∀ t > 0, f t = (L.map fun q =>
      q.1 * ((t + q.2.2.1) ^ (q.2.1 + 1))⁻¹ * mword q.2.2.2 t).sum) :
    ∫ t in Ioi 0, f t = (L.map fun q => q.1 * mwordPole q.2.1 q.2.2.1 q.2.2.2).sum := by
  refine ((MwordPrimitive.sum L fun q hq =>
    (mwordPrimitive_pole (hL q hq).2 q.2.1 (hL q hq).1).const_mul q.1).congr
      (fun t ht => ?_) rfl).integral hf
  simp only [h t ht, mul_assoc]

/-- **Integral of simple poles times formal sums of words.** -/
theorem MwordSum.integral {f : ℝ → ℝ} {s : ℝ} {Λ R : ℕ → ℝ} (hR : ∀ k, 0 ≤ R k)
    (L : List (ℝ × ℝ × MwordSum)) (hL : ∀ q ∈ L, 0 ≤ q.2.1) (hf : IntegrableOn f (Ioi 0))
    (h : ∀ t > 0, f t = (L.map fun q =>
      q.1 * (t + q.2.1)⁻¹ * q.2.2.value s Λ fun w => mword (w.map R) t).sum) :
    ∫ t in Ioi 0, f t =
      (L.map fun q => q.1 * q.2.2.value s Λ fun w => mwordInf (q.2.1 :: w.map R)).sum := by
  refine ((MwordPrimitive.sum L (f := fun q t => q.1 * ((t + q.2.1)⁻¹ *
    q.2.2.value s Λ fun w => mword (w.map R) t)) fun q hq => ?_).congr
      (fun t ht => ?_) rfl).integral hf
  · refine MwordPrimitive.const_mul ?_ q.1
    refine (MwordPrimitive.sum q.2.2 (v := fun p => poly s p.2 * keyValue Λ
      (fun w => mwordInf (q.2.1 :: w.map R)) p.1) fun p _ => ?_).congr (f := fun t =>
        (q.2.2.map fun p => (poly s p.2 * (p.1.tail.map fun w => mwordInf (w.map Λ)).prod) *
          ((t + q.2.1)⁻¹ * mword ((p.1.headD []).map R) t)).sum) (fun t _ => ?_) rfl
    · have hw : ∀ a ∈ (p.1.headD []).map R, 0 ≤ a := fun a ha => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        exact hR i
      refine ((mwordPrimitive_pole hw 0 ((hL q hq).lt_or_eq.imp_right fun e =>
        ⟨rfl, e.symm⟩)).const_mul (poly s p.2 *
          (p.1.tail.map fun w => mwordInf (w.map Λ)).prod)).congr
            (fun t _ => by rw [zero_add, pow_one]) ?_
      rw [keyValue, mwordPole]
      cases (p.1.headD []).map R <;> rw [mwordPoles] <;> ring
    · rw [value, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      rw [keyValue]
      ring
  · simp only [h t ht, mul_assoc]

end QED.Polylog

end
