/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Majorant
public import QED.ThreeLoopE.SetEF3cDomInt
public import QED.ThreeLoopE.SetEF3cDomMaj
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrals over the lines of f3c with small powers of the photon parameters

The photon parameters of f3c are `α₀, α₁, α₂`. The densities that bound f3c contain the parameters
`(α₀, α₃)` and `(α₂, α₇)` with nonnegative shifts, which depend on the other parameters. The weight
`cLam t = t ^ (1 / 1000) + t ^ (-1 / 1000)` of a photon parameter is not shifted.

* `cLam_shift`: for a function `G` that changes by at most a constant factor between `x` and `4 x`,
  the integral of `cLam a * G (a + τ)` is at most a constant times that of `cLam a * G a`,
  uniformly in `τ ≥ 0`.
* `cLam_shift_two`: the same for a pair of lines, with shifts of both parameters.
* `cLam_shifted`: the integral over the four pairs of lines, with the outer two shifted.
* `cLam_volume`, `cLam_direct`: the form in which the pair `(α₂, α₇)` is not shifted and its sum is
  bounded by a function of the core and by the sum of the last pair.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace QED.FourLoop.SetThree

open QED.ThreeLoopE.SetESep QED.ThreeLoopE.SetEOv

/-! ### The weight of one photon parameter -/

/-- Small powers of one photon parameter. -/
@[expose] noncomputable def cLam (t : ℝ) : ℝ := t ^ (1 / 1000 : ℝ) + t ^ (-(1 / 1000) : ℝ)

theorem cLam_pos {t : ℝ} (ht : 0 < t) : 0 < cLam t := by unfold cLam; positivity

theorem cLam_nonneg (t : ℝ) : 0 ≤ cLam t := by
  rcases le_or_gt 0 t with h | h
  · unfold cLam; positivity
  · have c : 0 ≤ Real.cos (1 / 1000 * Real.pi) := Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [cLam, Real.rpow_def_of_neg h, Real.rpow_def_of_neg h, neg_mul, Real.cos_neg]
    positivity

theorem measurable_cLam : Measurable cLam := by unfold cLam; fun_prop

/-- A power changes by a bounded factor when the argument does. -/
theorem rpow_le_four {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ 4 * y) (h' : y ≤ 4 * x) (s : ℝ) :
    x ^ s ≤ (4 : ℝ) ^ |s| * y ^ s := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, ← Real.mul_rpow (by norm_num) hy.le]
    exact Real.rpow_le_rpow hx.le h hs
  · rw [abs_of_nonpos hs, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
      ← Real.mul_rpow (by norm_num) hy.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hs

theorem cLam_le_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ 4 * y) (h' : y ≤ 4 * x) :
    cLam x ≤ 2 * cLam y := by
  have e : (4 : ℝ) ^ (1 / 1000 : ℝ) ≤ 2 := by
    calc (4 : ℝ) ^ (1 / 1000 : ℝ) ≤ 4 ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h1 := rpow_le_four hx hy h h' (1 / 1000)
  have h2 := rpow_le_four hx hy h h' (-(1 / 1000))
  rw [abs_neg] at h2
  rw [abs_of_pos (by norm_num)] at h1 h2
  have p1 := Real.rpow_nonneg hy.le (1 / 1000)
  have p2 := Real.rpow_nonneg hy.le (-(1 / 1000))
  unfold cLam
  nlinarith [mul_le_mul_of_nonneg_right e p1, mul_le_mul_of_nonneg_right e p2]

/-- The integral of the weight near zero. -/
theorem cLam_lintegral_Ioc {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ a in Ioc 0 τ, ENNReal.ofReal (cLam a) ≤ ENNReal.ofReal (2 * τ * cLam τ) := by
  have i1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := τ)
    (show (-1 : ℝ) < 1 / 1000 by norm_num)
  have i2 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := τ)
    (show (-1 : ℝ) < -(1 / 1000) by norm_num)
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).1 (i1.add i2)
  have n : ∀ᵐ a ∂volume.restrict (Ioc 0 τ), 0 ≤ cLam a :=
    (ae_restrict_mem measurableSet_Ioc).mono fun a ha => (cLam_pos ha.1).le
  have i' : Integrable cLam (volume.restrict (Ioc 0 τ)) := i
  rw [← ofReal_integral_eq_lintegral_ofReal i' n]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∫ a in Ioc 0 τ, cLam a = ∫ a in (0 : ℝ)..τ, (a ^ (1 / 1000 : ℝ) +
      a ^ (-(1 / 1000) : ℝ)) := (intervalIntegral.integral_of_le hτ.le).symm
  rw [e, intervalIntegral.integral_add i1 i2, integral_rpow (Or.inl (by norm_num)),
    integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num),
    Real.zero_rpow (by norm_num), Real.rpow_add_one hτ.ne', Real.rpow_add_one hτ.ne']
  have p1 := Real.rpow_nonneg hτ.le (1 / 1000)
  have p2 := Real.rpow_nonneg hτ.le (-(1 / 1000))
  have q1 := mul_nonneg hτ.le p1; have q2 := mul_nonneg hτ.le p2
  unfold cLam
  rw [sub_zero, sub_zero, div_add_div _ _ (by norm_num) (by norm_num), div_le_iff₀ (by norm_num)]
  nlinarith

/-! ### Shifts -/

/-- **A shift of the argument but not of the weight.** -/
theorem cLam_shift {G : ℝ → ℝ≥0∞} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hG : ∀ x y, 0 < x → x ≤ y → y ≤ 4 * x → G x ≤ K * G y) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cLam a) * G (a + τ) ≤
      (2 + 2 * K) * ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cLam a) * G a := by
  set I := ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cLam a) * G a with hI
  rcases hτ.eq_or_lt with rfl | hτ
  · simp only [add_zero]
    rw [← hI]
    exact le_mul_of_one_le_left zero_le (one_le_two.trans le_self_add)
  have two : ENNReal.ofReal 2 = 2 := by simp
  have far : ∫⁻ a in Ioi τ, ENNReal.ofReal (cLam a) * G (a + τ) ≤ 2 * I := by
    calc _ ≤ ∫⁻ a in Ioi τ, 2 * (ENNReal.ofReal (cLam (a + τ)) * G (a + τ)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
          have ha : τ < a := ha
          rw [← mul_assoc, ← two, ← ENNReal.ofReal_mul (by norm_num)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (cLam_le_two (by linarith)
            (by linarith) (by linarith) (by linarith))) _
      _ = 2 * ∫⁻ a in Ioi τ, ENNReal.ofReal (cLam (a + τ)) * G (a + τ) :=
          lintegral_const_mul' _ _ (by simp)
      _ ≤ 2 * ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (cLam (a + τ)) * G (a + τ) :=
          mul_le_mul_right (lintegral_mono_set (Ioi_subset_Ioi hτ.le)) _
      _ ≤ _ := mul_le_mul_right (sep_lintegral_shift hτ.le
          fun a => ENNReal.ofReal (cLam a) * G a) _
  have near : ∫⁻ a in Ioc 0 τ, ENNReal.ofReal (cLam a) * G (a + τ) ≤ 2 * K * I := by
    set J := ∫⁻ y in Ioc (2 * τ) (4 * τ), G y with hJ
    have pt : ∀ a ∈ Ioc 0 τ, G (a + τ) ≤ ENNReal.ofReal (2 * τ)⁻¹ * (K * J) := fun a ha => by
      have h1 : ENNReal.ofReal (2 * τ) * G (a + τ) ≤ K * J := by
        have e : ∫⁻ _ in Ioc (2 * τ) (4 * τ), G (a + τ) = ENNReal.ofReal (2 * τ) * G (a + τ) := by
          rw [setLIntegral_const, Real.volume_Ioc, mul_comm]; congr 2; ring
        rw [← e, hJ, ← lintegral_const_mul' _ _ hK]
        exact setLIntegral_mono' measurableSet_Ioc fun y hy => hG _ _ (by linarith [ha.1])
          (by linarith [ha.2, hy.1]) (by linarith [ha.1, hy.2])
      calc G (a + τ) = ENNReal.ofReal (2 * τ)⁻¹ * (ENNReal.ofReal (2 * τ) * G (a + τ)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
              ENNReal.ofReal_one, one_mul]
        _ ≤ _ := mul_le_mul_right h1 _
    have jI : ENNReal.ofReal (cLam τ) * J ≤ 2 * I := by
      rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc _ ≤ ∫⁻ y in Ioc (2 * τ) (4 * τ), 2 * (ENNReal.ofReal (cLam y) * G y) := by
            refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
            have h1 := hy.1; have h2 := hy.2
            rw [← mul_assoc, ← two, ← ENNReal.ofReal_mul (by norm_num)]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (cLam_le_two hτ
              (by linarith) (by linarith) (by linarith))) _
        _ = 2 * ∫⁻ y in Ioc (2 * τ) (4 * τ), ENNReal.ofReal (cLam y) * G y :=
            lintegral_const_mul' _ _ (by simp)
        _ ≤ _ := mul_le_mul_right (lintegral_mono_set fun y hy =>
            (mul_pos two_pos hτ).trans hy.1) _
    calc _ ≤ ∫⁻ a in Ioc 0 τ, ENNReal.ofReal (cLam a) * (ENNReal.ofReal (2 * τ)⁻¹ * (K * J)) :=
          setLIntegral_mono' measurableSet_Ioc fun a ha => mul_le_mul_right (pt a ha) _
      _ = (∫⁻ a in Ioc 0 τ, ENNReal.ofReal (cLam a)) * (ENNReal.ofReal (2 * τ)⁻¹ * (K * J)) :=
          lintegral_mul_const _ measurable_cLam.ennreal_ofReal
      _ ≤ ENNReal.ofReal (2 * τ * cLam τ) * (ENNReal.ofReal (2 * τ)⁻¹ * (K * J)) :=
          mul_le_mul_left (cLam_lintegral_Ioc hτ) _
      _ = K * (ENNReal.ofReal (cLam τ) * J) := by
          have e : ENNReal.ofReal (2 * τ * cLam τ) * ENNReal.ofReal (2 * τ)⁻¹ =
              ENNReal.ofReal (cLam τ) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (cLam_pos hτ).le)]
            congr 1; field_simp
          rw [← mul_assoc, e]; ring
      _ ≤ K * (2 * I) := mul_le_mul_right jI _
      _ = _ := by ring
  have e : Ioi (0 : ℝ) = Ioc 0 τ ∪ Ioi τ := (Ioc_union_Ioi_eq_Ioi hτ.le).symm
  rw [e]
  refine (lintegral_union_le _ _ _).trans ((add_le_add near far).trans (le_of_eq ?_))
  ring

/-- A function of a pair which changes by at most the factor `K` when the first entry is
multiplied by a number between one and four. -/
@[expose] def CReg (K : ℝ≥0∞) (g : ℝ × ℝ → ℝ≥0∞) : Prop :=
  ∀ x y b, 0 < x → x ≤ y → y ≤ 4 * x → 0 < b → g (x, b) ≤ K * g (y, b)

/-- **Shifts of both parameters of a pair, with the weight of the unshifted first one.** -/
theorem cLam_shift_two {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (r : CReg K g) {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) :
    ∫⁻ p, ENNReal.ofReal (cLam p.1) * g (p.1 + τ, p.2 + σ) ∂ovQ ≤
      (2 + 2 * K) * ∫⁻ p, ENNReal.ofReal (cLam p.1) * g p ∂ovQ := by
  have ml := measurable_cLam
  rw [ovQ_lintegral (f := fun p => ENNReal.ofReal (cLam p.1) * g (p.1 + τ, p.2 + σ))
    (by fun_prop), ovQ_lintegral (f := fun p => ENNReal.ofReal (cLam p.1) * g p) (by fun_prop)]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (lintegral_mono fun a => mul_le_mul_right (sep_lintegral_shift hσ
    fun b => g (a + τ, b)) _) ?_
  refine cLam_shift (G := fun x => ∫⁻ b in Ioi (0 : ℝ), g (x, b)) hK (fun x y h0 h1 h2 => ?_) hτ
  rw [← lintegral_const_mul' _ _ hK]
  exact setLIntegral_mono' measurableSet_Ioi fun b hb => r x y b h0 h1 h2 hb

/-! ### The four pairs of lines -/

/-- **Shifted form.** Both outer pairs are shifted by nonnegative functions of the inner ones; the
weights of the photon parameters are not shifted. -/
theorem cLam_shifted {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {g h : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F)
    (hg : Measurable g) (hh : Measurable h) {K : ℝ≥0∞} (hK : K ≠ ∞) (rg : CReg K g)
    (rh : CReg K h) {τ₂ τ₇ : ℝ × ℝ → ℝ × ℝ → ℝ} {τ₀ τ₃ : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ}
    (p₂ : ∀ p q, 0 ≤ τ₂ p q) (p₇ : ∀ p q, 0 ≤ τ₇ p q)
    (p₀ : ∀ p q r, 0 ≤ τ₀ p q r) (p₃ : ∀ p q r, 0 ≤ τ₃ p q r) :
    ∫⁻ p, ∫⁻ q, ∫⁻ r, ∫⁻ t, F (p, q) *
          (ENNReal.ofReal (cLam r.1) * g (r.1 + τ₂ p q, r.2 + τ₇ p q)) *
        (ENNReal.ofReal (cLam t.1) * h (t.1 + τ₀ p q r, t.2 + τ₃ p q r)) ∂ovQ ∂ovQ ∂ovQ ∂ovQ ≤
      (∫⁻ p, ∫⁻ q, F (p, q) ∂ovQ ∂ovQ) *
        (((2 + 2 * K) * ∫⁻ r, ENNReal.ofReal (cLam r.1) * g r ∂ovQ) *
          ((2 + 2 * K) * ∫⁻ t, ENNReal.ofReal (cLam t.1) * h t ∂ovQ)) := by
  have ml := measurable_cLam
  have mF : Measurable fun p => ∫⁻ q, F (p, q) ∂ovQ := hF.lintegral_prod_right'
  rw [← lintegral_mul_const _ mF]
  refine lintegral_mono fun p => ?_
  have mF' : Measurable fun q => F (p, q) := hF.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_mul_const _ mF']
  refine lintegral_mono fun q => ?_
  have mg : Measurable fun r : ℝ × ℝ =>
      ENNReal.ofReal (cLam r.1) * g (r.1 + τ₂ p q, r.2 + τ₇ p q) := by fun_prop
  calc _ ≤ ∫⁻ r, F (p, q) * ((ENNReal.ofReal (cLam r.1) * g (r.1 + τ₂ p q, r.2 + τ₇ p q)) *
          ((2 + 2 * K) * ∫⁻ t, ENNReal.ofReal (cLam t.1) * h t ∂ovQ)) ∂ovQ := by
        refine lintegral_mono fun r => ?_
        have mh : Measurable fun t : ℝ × ℝ =>
            ENNReal.ofReal (cLam t.1) * h (t.1 + τ₀ p q r, t.2 + τ₃ p q r) := by fun_prop
        rw [lintegral_const_mul _ mh, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right
          (cLam_shift_two hh hK rh (p₀ p q r) (p₃ p q r)) _) _
    _ ≤ _ := by
        rw [lintegral_const_mul _ (mg.mul_const _), lintegral_mul_const _ mg]
        exact mul_le_mul_right (mul_le_mul_left (cLam_shift_two hg hK rg (p₂ p q) (p₇ p q)) _) _

/-! ### The pair without shift -/

/-- The volume of a pair whose sum is at most `m`, with the weights of its lines and a power of the
sum. -/
theorem cLam_volume {κ : ℝ} (hκ : κ < 3 - 1 / 1000) : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ m : ℝ, 0 < m →
    ∫⁻ r, {r : ℝ × ℝ | r.1 + r.2 ≤ m}.indicator (fun r => ENNReal.ofReal (cLam r.1) *
        (ENNReal.ofReal r.2 * ENNReal.ofReal ((r.1 + r.2) ^ (-κ)))) r ∂ovQ ≤
      C * ENNReal.ofReal (m ^ (3 - κ + 1 / 1000) + m ^ (3 - κ + -(1 / 1000))) := by
  -- one power
  have key : ∀ e : ℝ, |e| ≤ 1 / 1000 → ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ m : ℝ, 0 < m →
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), (Iic m).indicator
        (fun l => ENNReal.ofReal (l ^ (1 - κ))) (a + b) * ENNReal.ofReal (a ^ e * b ^ (0 : ℝ)) ≤
          C * ENNReal.ofReal (m ^ (3 - κ + e)) := by
    intro e he
    have he := abs_le.1 he
    obtain ⟨C, hC, b⟩ := ov_dirichlet (e := e) (f := 0) (by linarith) (by norm_num)
    refine ⟨C * ENNReal.ofReal (3 - κ + e)⁻¹, ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top,
      fun m hm => (b _ ((by fun_prop : Measurable fun l : ℝ =>
        ENNReal.ofReal (l ^ (1 - κ))).indicator measurableSet_Iic)).trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    have q : (-1 : ℝ) < 2 - κ + e := by linarith
    have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le).1
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m) q)
    calc _ ≤ ∫⁻ l in Ioi (0 : ℝ), (Ioc 0 m).indicator
            (fun l => ENNReal.ofReal (l ^ (2 - κ + e))) l := by
          refine setLIntegral_mono' measurableSet_Ioi fun l hl => ?_
          have hl : 0 < l := hl
          by_cases h : l ≤ m
          · rw [indicator_of_mem (show l ∈ Iic m from h),
              indicator_of_mem (show l ∈ Ioc 0 m from ⟨hl, h⟩),
              ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hl]
            refine le_of_eq ?_
            congr 2; ring
          · rw [indicator_of_notMem (show l ∉ Iic m from h), zero_mul]; exact zero_le
      _ ≤ ∫⁻ l in Ioc 0 m, ENNReal.ofReal (l ^ (2 - κ + e)) := by
          rw [← lintegral_indicator measurableSet_Ioc]
          exact lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (∫ l in Ioc 0 m, l ^ (2 - κ + e)) :=
          (ofReal_integral_eq_lintegral_ofReal i ((ae_restrict_mem measurableSet_Ioc).mono
            fun l hl => Real.rpow_nonneg hl.1.le _)).symm
      _ ≤ _ := by
          have h0 : (0 : ℝ) < 3 - κ + e := by linarith
          rw [← intervalIntegral.integral_of_le hm.le, integral_rpow (Or.inl q),
            ← ENNReal.ofReal_mul (inv_nonneg.2 h0.le)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [show 2 - κ + e + 1 = 3 - κ + e by ring, Real.zero_rpow h0.ne', sub_zero,
            div_eq_inv_mul]
  obtain ⟨C, hC, b⟩ := key (1 / 1000) (by rw [abs_of_pos (by norm_num)])
  obtain ⟨D, hD, b'⟩ := key (-(1 / 1000)) (by rw [abs_neg, abs_of_pos (by norm_num)])
  refine ⟨C + D, ENNReal.add_lt_top.2 ⟨hC, hD⟩, fun m hm => ?_⟩
  have ml := measurable_cLam
  have ms : MeasurableSet {r : ℝ × ℝ | r.1 + r.2 ≤ m} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have mi : Measurable ((Iic m).indicator fun l => ENNReal.ofReal (l ^ (1 - κ))) :=
    (by fun_prop : Measurable fun l : ℝ => ENNReal.ofReal (l ^ (1 - κ))).indicator measurableSet_Iic
  let f (e a b : ℝ) : ℝ≥0∞ := (Iic m).indicator (fun l => ENNReal.ofReal (l ^ (1 - κ))) (a + b) *
    ENNReal.ofReal (a ^ e * b ^ (0 : ℝ))
  have mf (e : ℝ) : Measurable (Function.uncurry (f e)) :=
    (mi.comp (measurable_fst.add measurable_snd)).mul (by fun_prop)
  rw [ovQ_lintegral (Measurable.indicator (by fun_prop) ms)]
  calc _ ≤ ∫⁻ a in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), (f (1 / 1000) a c + f (-(1 / 1000)) a c) := by
        refine setLIntegral_mono' measurableSet_Ioi fun a ha => setLIntegral_mono'
          measurableSet_Ioi fun c hc => ?_
        have ha : 0 < a := ha
        have hc : 0 < c := hc
        have hs := add_pos ha hc
        by_cases h : a + c ≤ m
        · simp only [f]
          rw [indicator_of_mem (show (a, c) ∈ {r : ℝ × ℝ | r.1 + r.2 ≤ m} from h),
            indicator_of_mem (show a + c ∈ Iic m from h), ← mul_add, Real.rpow_zero, mul_one,
            mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity), mul_comm]
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_mul hc.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_one]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (Real.rpow_nonneg hs.le _)
        · rw [indicator_of_notMem (show (a, c) ∉ {r : ℝ × ℝ | r.1 + r.2 ≤ m} from h)]
          exact zero_le
    _ = (∫⁻ a in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), f (1 / 1000) a c) +
          ∫⁻ a in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), f (-(1 / 1000)) a c := by
        have mi1 : Measurable fun a => ∫⁻ c in Ioi (0 : ℝ), f (1 / 1000) a c :=
          (mf (1 / 1000)).lintegral_prod_right'
        rw [← lintegral_add_left mi1]
        exact lintegral_congr fun a =>
          lintegral_add_left ((mf (1 / 1000)).comp (measurable_const.prodMk measurable_id)) _
    _ ≤ C * ENNReal.ofReal (m ^ (3 - κ + 1 / 1000)) +
          D * ENNReal.ofReal (m ^ (3 - κ + -(1 / 1000))) := add_le_add (b m hm) (b' m hm)
    _ ≤ _ := by
        rw [add_mul]
        exact add_le_add
          (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))) _)
          (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))) _)

/-- **Core-dominated form.** The pair `r` is not shifted; its sum is at most the sum of the shifted
pair `t` and at most `M p q`. The weights of the photon parameters are not shifted. -/
theorem cLam_direct {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {h : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F)
    (hh : Measurable h) {M : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hM : Measurable M)
    (M0 : ∀ p q : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 → 0 < q.1 ∧ 0 < q.2 → 0 < M (p, q))
    {τ₀ τ₃ : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ} (p₀ : ∀ p q r, 0 ≤ τ₀ p q r) (p₃ : ∀ p q r, 0 ≤ τ₃ p q r)
    {κ : ℝ} (h₀ : 0 ≤ κ) (h₁ : κ < 3 - 1 / 1000) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (rh : CReg K fun t => h t * ENNReal.ofReal ((t.1 + t.2) ^ κ)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∫⁻ p, ∫⁻ q, ∫⁻ r, ∫⁻ t, F (p, q) *
        (ENNReal.ofReal (cLam r.1) * (ENNReal.ofReal (cLam t.1) *
        ({x : (ℝ × ℝ) × (ℝ × ℝ) | x.1.1 + x.1.2 ≤ M (p, q) ∧
            x.1.1 + x.1.2 ≤ x.2.1 + x.2.2}.indicator (fun x => ENNReal.ofReal x.1.2 * h x.2)
          (r, (t.1 + τ₀ p q r, t.2 + τ₃ p q r))))) ∂ovQ ∂ovQ ∂ovQ ∂ovQ ≤
      C * ((∫⁻ p, ∫⁻ q, F (p, q) * ENNReal.ofReal (M (p, q) ^ (3 - κ + 1 / 1000) +
        M (p, q) ^ (3 - κ + -(1 / 1000))) ∂ovQ ∂ovQ) *
        ∫⁻ t, ENNReal.ofReal (cLam t.1) * (h t * ENNReal.ofReal ((t.1 + t.2) ^ κ)) ∂ovQ) := by
  have ml := measurable_cLam
  obtain ⟨C, hC, vol⟩ := cLam_volume h₁
  set H := ∫⁻ t, ENNReal.ofReal (cLam t.1) * (h t * ENNReal.ofReal ((t.1 + t.2) ^ κ)) ∂ovQ with hH
  refine ⟨C * (2 + 2 * K), ENNReal.mul_lt_top hC (ENNReal.add_lt_top.2 ⟨by simp,
    ENNReal.mul_lt_top (by simp) hK.lt_top⟩), ?_⟩
  have mF : Measurable fun x => F x * ENNReal.ofReal (M x ^ (3 - κ + 1 / 1000) +
    M x ^ (3 - κ + -(1 / 1000))) := by fun_prop
  rw [← lintegral_mul_const _ mF.lintegral_prod_right',
    ← lintegral_const_mul _ (mF.lintegral_prod_right'.mul_const _)]
  refine lintegral_mono_ae (ovQ_ae.mono fun p hp => ?_)
  have mF' : Measurable fun q => F (p, q) * ENNReal.ofReal (M (p, q) ^ (3 - κ + 1 / 1000) +
      M (p, q) ^ (3 - κ + -(1 / 1000))) := mF.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_mul_const _ mF', ← lintegral_const_mul _ (mF'.mul_const _)]
  refine lintegral_mono_ae (ovQ_ae.mono fun q hq => ?_)
  have m0 := M0 p q hp hq
  set m := M (p, q) with hm
  let v (r : ℝ × ℝ) : ℝ≥0∞ := {r : ℝ × ℝ | r.1 + r.2 ≤ m}.indicator (fun r =>
    ENNReal.ofReal (cLam r.1) * (ENNReal.ofReal r.2 * ENNReal.ofReal ((r.1 + r.2) ^ (-κ)))) r
  have mv : Measurable v := Measurable.indicator (by fun_prop)
    (measurableSet_le (by fun_prop) (by fun_prop))
  calc _ ≤ ∫⁻ r, F (p, q) * (v r * ((2 + 2 * K) * H)) ∂ovQ := by
        refine lintegral_mono_ae (ovQ_ae.mono fun r hr => ?_)
        have hR := add_pos hr.1 hr.2
        have mt : Measurable fun t : ℝ × ℝ => ENNReal.ofReal (cLam t.1) *
            (h (t.1 + τ₀ p q r, t.2 + τ₃ p q r) *
              ENNReal.ofReal ((t.1 + τ₀ p q r + (t.2 + τ₃ p q r)) ^ κ)) := by fun_prop
        refine le_trans (lintegral_mono_ae (ovQ_ae.mono fun t ht => ?_)) (le_trans (le_of_eq
          (lintegral_const_mul (F (p, q) * v r) mt)) ?_)
        · rw [mul_assoc (F (p, q))]
          refine mul_le_mul_right ?_ _
          have hT : 0 < t.1 + τ₀ p q r + (t.2 + τ₃ p q r) := by
            linarith [ht.1, ht.2, p₀ p q r, p₃ p q r]
          by_cases hx : r.1 + r.2 ≤ m ∧ r.1 + r.2 ≤ t.1 + τ₀ p q r + (t.2 + τ₃ p q r)
          · rw [indicator_of_mem (by exact hx)]
            simp only [v]
            rw [indicator_of_mem (show r ∈ {r : ℝ × ℝ | r.1 + r.2 ≤ m} from hx.1)]
            have one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((r.1 + r.2) ^ (-κ)) *
                ENNReal.ofReal ((t.1 + τ₀ p q r + (t.2 + τ₃ p q r)) ^ κ) := by
              rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, Real.rpow_neg hR.le,
                inv_mul_eq_div, one_le_div (by positivity)]
              exact Real.rpow_le_rpow hR.le hx.2 h₀
            calc _ ≤ ENNReal.ofReal (cLam r.1) * (ENNReal.ofReal (cLam t.1) *
                  (ENNReal.ofReal r.2 * h (t.1 + τ₀ p q r, t.2 + τ₃ p q r))) *
                    (ENNReal.ofReal ((r.1 + r.2) ^ (-κ)) *
                      ENNReal.ofReal ((t.1 + τ₀ p q r + (t.2 + τ₃ p q r)) ^ κ)) :=
                  le_mul_of_one_le_right zero_le one
              _ = _ := by ring
          · rw [indicator_of_notMem (by exact hx), mul_zero, mul_zero]; exact zero_le
        · rw [mul_assoc (F (p, q))]
          exact mul_le_mul_right (mul_le_mul_right (cLam_shift_two
            (g := fun t => h t * ENNReal.ofReal ((t.1 + t.2) ^ κ)) (by fun_prop) hK rh
              (p₀ p q r) (p₃ p q r)) _) _
    _ ≤ _ := by
        rw [lintegral_const_mul _ (mv.mul_const _), lintegral_mul_const _ mv]
        refine (mul_le_mul_right (mul_le_mul_left (vol m m0) _) _).trans (le_of_eq ?_)
        ring

end QED.FourLoop.SetThree
