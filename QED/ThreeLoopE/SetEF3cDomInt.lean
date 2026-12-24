/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESep
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import QED.ThreeLoopD.SetDMastersI3FValCoV
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrals for a two-loop vertex block with a four-line core

Family-independent estimates for the majorants of families whose core loop has four lines.

* `ovQ` is the quadrant measure; `ov_lintegral_eight` writes an integral over the orthant of
  `Fin 8 → ℝ` as an iterated integral over four pairs of lines.
* `ov_shift_two`: nonnegative shifts of both parameters of a pair do not increase the integral.
* `ovCore P Q e₁ e₄ e₅ e₆` is the core density: powers of the four parameters, of
  `S = a₄ + a₅ + a₆` and of `V = a₁ + S`, times `exp (-S² / V)`. `ovCore_lintegral_lt_top` gives
  its integrability.
* `ov_volume`: the volume of the pair of outer lines in the case where the core dominates.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace QED.ThreeLoopE.SetEOv

open SetESep

/-- Lebesgue measure on the open quadrant. -/
@[expose] noncomputable def ovQ : Measure (ℝ × ℝ) := volume.restrict (Ioi 0 ×ˢ Ioi 0)

/-- Lebesgue measure on the open half line. -/
@[expose] noncomputable def ovH : Measure ℝ := volume.restrict (Ioi 0)

instance : SFinite ovQ := by unfold ovQ; infer_instance
instance : SigmaFinite ovH := by unfold ovH; infer_instance

theorem ovQ_eq : ovQ = ovH.prod ovH := by
  rw [ovQ, ovH, Measure.volume_eq_prod, Measure.prod_restrict]

/-- The positive orthant of the eight parameters. -/
@[expose] def ovOrth : Set (Fin 8 → ℝ) := {α | ∀ i, 0 < α i}

theorem measurableSet_ovOrth : MeasurableSet ovOrth := by
  have : ovOrth = univ.pi fun _ : Fin 8 => Ioi (0 : ℝ) := by ext; simp [ovOrth]
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi

/-- The four pairs of lines: `(1, 4)`, `(5, 6)`, `(2, 7)`, `(0, 3)`. -/
@[expose] def ovMk (p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : Fin 8 → ℝ :=
  ![p.2.2.2.1, p.1.1, p.2.2.1.1, p.2.2.2.2, p.1.2, p.2.1.1, p.2.1.2, p.2.2.1.2]

theorem measurable_ovMk : Measurable ovMk := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i <;> simp only [ovMk] <;> fun_prop

theorem ovMk_preserving :
    MeasurePreserving ovMk (ovQ.prod (ovQ.prod (ovQ.prod ovQ))) (volume.restrict ovOrth) := by
  refine ⟨measurable_ovMk, ?_⟩
  have e : ovOrth = univ.pi fun _ : Fin 8 => Ioi (0 : ℝ) := by ext; simp [ovOrth]
  rw [e, volume_pi, Measure.restrict_pi_pi]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_ovMk (MeasurableSet.univ_pi hs)]
  have : ovMk ⁻¹' univ.pi s =
      (s 1 ×ˢ s 4) ×ˢ (s 5 ×ˢ s 6) ×ˢ (s 2 ×ˢ s 7) ×ˢ (s 0 ×ˢ s 3) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, ovMk, mem_prod, Fin.forall_fin_succ]
    simp
    tauto
  rw [this, ovQ_eq]
  simp only [Measure.prod_prod, Fin.prod_univ_eight, ovH]
  ring

/-- **The integral over the orthant as an iterated integral over the four pairs.** -/
theorem ov_lintegral_eight {f : (Fin 8 → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ α in ovOrth, f α = ∫⁻ p, ∫⁻ q, ∫⁻ r, ∫⁻ t, f (ovMk (p, q, r, t)) ∂ovQ ∂ovQ ∂ovQ ∂ovQ := by
  have h : Measurable fun x => f (ovMk x) := hf.comp measurable_ovMk
  rw [← ovMk_preserving.lintegral_comp hf, lintegral_prod _ h.aemeasurable]
  refine lintegral_congr fun p => ?_
  have h1 : Measurable fun x => f (ovMk (p, x)) := h.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr fun q => ?_
  have h2 : Measurable fun x => f (ovMk (p, q, x)) :=
    h1.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ h2.aemeasurable]

theorem ovQ_lintegral {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂ovQ = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), f (a, b) := by
  rw [ovQ_eq, lintegral_prod _ hf.aemeasurable]; rfl

theorem ovQ_ae : ∀ᵐ p ∂ovQ, 0 < p.1 ∧ 0 < p.2 :=
  (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun _ h => ⟨h.1, h.2⟩

theorem ovQ_mono {f g : ℝ × ℝ → ℝ≥0∞} (h : ∀ a b, 0 < a → 0 < b → f (a, b) ≤ g (a, b)) :
    ∫⁻ p, f p ∂ovQ ≤ ∫⁻ p, g p ∂ovQ :=
  lintegral_mono_ae (ovQ_ae.mono fun p hp => h p.1 p.2 hp.1 hp.2)

/-- **Nonnegative shifts of both parameters of a pair.** -/
theorem ov_shift_two {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f (p.1 + τ, p.2 + σ) ∂ovQ ≤ ∫⁻ p, f p ∂ovQ := by
  rw [ovQ_lintegral hf, ovQ_lintegral (f := fun p => f (p.1 + τ, p.2 + σ)) (by fun_prop)]
  calc _ ≤ ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), f (a + τ, b) :=
        lintegral_mono fun a => sep_lintegral_shift hσ fun b => f (a + τ, b)
    _ ≤ _ := sep_lintegral_shift hτ fun a => ∫⁻ b in Ioi (0 : ℝ), f (a, b)

/-! ### The core -/

/-- The density of a function of the sum with powers of the two terms. -/
theorem ov_dirichlet {e f : ℝ} (he : -1 < e) (hf : -1 < f) : ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), g (a + b) * ENNReal.ofReal (a ^ e * b ^ f) ≤
        C * ∫⁻ l in Ioi (0 : ℝ), g l * ENNReal.ofReal (l ^ (e + f + 1)) := by
  refine ⟨∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ e * (1 - s) ^ f), ?_, fun g hg => ?_⟩
  · have hc := Complex.betaIntegral_convergent (u := ((e + 1 : ℝ) : ℂ)) (v := ((f + 1 : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; linarith) (by rw [Complex.ofReal_re]; linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hc
    refine (IntegrableOn.congr_fun hc.norm (fun s hs => ?_) measurableSet_Ioo).setLIntegral_lt_top
    have h1 : 0 < 1 - s := sub_pos.2 hs.2
    have e1 : (s : ℂ) ^ (((e + 1 : ℝ) : ℂ) - 1) = ((s ^ e : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hs.1.le]; congr 1; push_cast; ring
    have e2 : (1 - (s : ℂ)) ^ (((f + 1 : ℝ) : ℂ) - 1) = (((1 - s) ^ f : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow h1.le]; congr 1 <;> push_cast <;> ring
    change ‖(s : ℂ) ^ (((e + 1 : ℝ) : ℂ) - 1) * (1 - (s : ℂ)) ^ (((f + 1 : ℝ) : ℂ) - 1)‖ = _
    rw [e1, e2, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg h1.le _)
  · have hm : Measurable fun x : ℝ × ℝ => g (x.1 + x.2) * ENNReal.ofReal (x.1 ^ e * x.2 ^ f) := by
      fun_prop
    rw [QED.ThreeLoopD.i3V_lintegral_polar hm, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioi fun l hl => ?_
    have hl0 : (0 : ℝ) < l := hl
    rw [← lintegral_mul_const _ (by fun_prop)]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_).le
    have h1 : 0 < 1 - s := sub_pos.2 hs.2
    have h0 := hs.1
    have e1 : l * s + l * (1 - s) = l := by ring
    have e2 : l * ((l * s) ^ e * (l * (1 - s)) ^ f) = s ^ e * (1 - s) ^ f * l ^ (e + f + 1) := by
      rw [Real.mul_rpow hl0.le h0.le, Real.mul_rpow hl0.le h1.le, Real.rpow_add_one hl0.ne',
        Real.rpow_add hl0]
      ring
    change ENNReal.ofReal l * (g (l * s + l * (1 - s)) *
      ENNReal.ofReal ((l * s) ^ e * (l * (1 - s)) ^ f)) = _
    rw [e1, mul_left_comm, ← ENNReal.ofReal_mul hl0.le, e2, ENNReal.ofReal_mul (by positivity)]
    ring

/-- The core density in the four core parameters; `a₁` is the photon. -/
@[expose] noncomputable def ovCore (P Q e₁ e₄ e₅ e₆ : ℝ) (p q : ℝ × ℝ) : ℝ :=
  (p.1 + (p.2 + (q.1 + q.2))) ^ P * (p.2 + (q.1 + q.2)) ^ Q *
    Real.exp (-((p.2 + (q.1 + q.2)) ^ 2 / (p.1 + (p.2 + (q.1 + q.2))))) * p.1 ^ e₁ * p.2 ^ e₄ *
    (q.1 ^ e₅ * q.2 ^ e₆)

theorem measurable_ovCore (P Q e₁ e₄ e₅ e₆ : ℝ) :
    Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => ovCore P Q e₁ e₄ e₅ e₆ x.1 x.2 := by
  unfold ovCore; fun_prop

/-- **The core integral is finite.** -/
theorem ovCore_lintegral_lt_top {P Q e₁ e₄ e₅ e₆ : ℝ} (h₁ : -1 < e₁) (h₄ : -1 < e₄) (h₅ : -1 < e₅)
    (h₆ : -1 < e₆) (hV : 0 < P + Q + e₁ + e₄ + e₅ + e₆ + 4)
    (hX : 0 < -(2 * P + Q + 2 * e₁ + e₄ + e₅ + e₆ + 5)) :
    ∫⁻ p, ∫⁻ q, ENNReal.ofReal (ovCore P Q e₁ e₄ e₅ e₆ p q) ∂ovQ ∂ovQ < ∞ := by
  obtain ⟨C, hC, bC⟩ := ov_dirichlet h₅ h₆
  obtain ⟨D, hD, bD⟩ := ov_dirichlet h₄ (show -1 < e₅ + e₆ + 1 by linarith)
  -- the density of the photon and the sum of the three electron parameters
  let k (a l : ℝ) : ℝ := (a + l) ^ P * l ^ Q * Real.exp (-(l ^ 2 / (a + l))) * a ^ e₁
  have mk : Measurable fun x : ℝ × ℝ => k x.1 x.2 := by simp only [k]; fun_prop
  set f₂ : ℝ := e₄ + (e₅ + e₆ + 1) + 1 with hf₂
  have key : ∫⁻ p, ∫⁻ q, ENNReal.ofReal (ovCore P Q e₁ e₄ e₅ e₆ p q) ∂ovQ ∂ovQ ≤
      ∫⁻ a in Ioi (0 : ℝ), C * (D * ∫⁻ l in Ioi (0 : ℝ),
        ENNReal.ofReal (k a l) * ENNReal.ofReal (l ^ f₂)) := by
    have m0 : Measurable fun p : ℝ × ℝ =>
        ∫⁻ q, ENNReal.ofReal (ovCore P Q e₁ e₄ e₅ e₆ p q) ∂ovQ :=
      (measurable_ovCore P Q e₁ e₄ e₅ e₆).ennreal_ofReal.lintegral_prod_right'
    rw [ovQ_lintegral m0]
    refine setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
    have ha0 : (0 : ℝ) < a := ha
    have ka : Measurable fun l => ENNReal.ofReal (k a l) :=
      (mk.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    refine le_trans ?_ (mul_le_mul_right (bD _ ka) C)
    have m1 : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (k a (x.1 + x.2)) *
        ENNReal.ofReal (x.1 ^ e₄ * x.2 ^ (e₅ + e₆ + 1)) := by fun_prop
    rw [← lintegral_const_mul _ m1.lintegral_prod_right']
    refine setLIntegral_mono' measurableSet_Ioi fun b hb => ?_
    have hb0 : (0 : ℝ) < b := hb
    have m2 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (ovCore P Q e₁ e₄ e₅ e₆ (a, b) q) :=
      ((measurable_ovCore P Q e₁ e₄ e₅ e₆).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [ovQ_lintegral m2]
    have kb : Measurable fun l => ENNReal.ofReal (k a (b + l)) * ENNReal.ofReal (b ^ e₄) := by
      fun_prop
    refine le_trans (le_of_eq ?_) ((bC _ kb).trans (le_of_eq ?_))
    · refine setLIntegral_congr_fun measurableSet_Ioi fun c hc =>
        setLIntegral_congr_fun measurableSet_Ioi fun d hd => ?_
      have hc0 : (0 : ℝ) < c := hc
      have hd0 : (0 : ℝ) < d := hd
      have p1 : 0 ≤ k a (b + (c + d)) := by simp only [k]; positivity
      change ENNReal.ofReal (ovCore P Q e₁ e₄ e₅ e₆ (a, b) (c, d)) = _
      rw [← ENNReal.ofReal_mul p1, ← ENNReal.ofReal_mul (by positivity)]
      rfl
    · congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
      have hl0 : (0 : ℝ) < l := hl
      change _ * _ * _ = _ * _
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ b ^ e₄), mul_assoc]
  have hB := sepBlock_lintegral_lt_top (p := P + e₁ + (Q + f₂)) (q := Q + f₂) (r := e₁)
    (by linarith) h₁ (by linarith)
  refine lt_of_le_of_lt key ?_
  have m3 : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (k x.1 x.2) * ENNReal.ofReal (x.2 ^ f₂) := by
    fun_prop
  rw [lintegral_const_mul _ (m3.lintegral_prod_right'.const_mul D),
    lintegral_const_mul _ m3.lintegral_prod_right']
  refine ENNReal.mul_lt_top hC (ENNReal.mul_lt_top hD (lt_of_le_of_lt (le_of_eq ?_) hB))
  refine setLIntegral_congr_fun measurableSet_Ioi fun a ha =>
    setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  have ha0 : (0 : ℝ) < a := ha
  have hl0 : (0 : ℝ) < l := hl
  have hs : 0 < a + l := add_pos ha0 hl0
  have p1 : 0 ≤ k a l := by simp only [k]; positivity
  change ENNReal.ofReal (k a l) * ENNReal.ofReal (l ^ f₂) = _
  rw [← ENNReal.ofReal_mul p1]
  congr 1
  have e3 : (a + l) * (l / (a + l)) ^ 2 = l ^ 2 / (a + l) := by field_simp
  simp only [k, sepBlock]
  rw [e3, Real.div_rpow hl0.le hs.le, Real.div_rpow ha0.le hs.le, Real.rpow_add hs (P + e₁),
    Real.rpow_add hs P, Real.rpow_add hl0 Q]
  have := Real.rpow_pos_of_pos hs e₁
  have := Real.rpow_pos_of_pos hs (Q + f₂)
  field_simp

/-! ### The two forms of the majorant -/

/-- **Shifted form.** Both outer pairs are shifted by nonnegative functions of the inner ones. -/
theorem ov_shifted {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {g h : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F)
    (hg : Measurable g) (hh : Measurable h) {τ₂ τ₇ : ℝ × ℝ → ℝ × ℝ → ℝ}
    {τ₀ τ₃ : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ} (p₂ : ∀ p q, 0 ≤ τ₂ p q) (p₇ : ∀ p q, 0 ≤ τ₇ p q)
    (p₀ : ∀ p q r, 0 ≤ τ₀ p q r) (p₃ : ∀ p q r, 0 ≤ τ₃ p q r) :
    ∫⁻ p, ∫⁻ q, ∫⁻ r, ∫⁻ t, F (p, q) * g (r.1 + τ₂ p q, r.2 + τ₇ p q) *
        h (t.1 + τ₀ p q r, t.2 + τ₃ p q r) ∂ovQ ∂ovQ ∂ovQ ∂ovQ ≤
      (∫⁻ p, ∫⁻ q, F (p, q) ∂ovQ ∂ovQ) * ((∫⁻ r, g r ∂ovQ) * ∫⁻ t, h t ∂ovQ) := by
  have mF : Measurable fun p => ∫⁻ q, F (p, q) ∂ovQ := hF.lintegral_prod_right'
  rw [← lintegral_mul_const _ mF]
  refine lintegral_mono fun p => ?_
  have mF' : Measurable fun q => F (p, q) := hF.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_mul_const _ mF']
  refine lintegral_mono fun q => ?_
  have mg : Measurable fun r : ℝ × ℝ => g (r.1 + τ₂ p q, r.2 + τ₇ p q) := by fun_prop
  calc _ ≤ ∫⁻ r, F (p, q) * (g (r.1 + τ₂ p q, r.2 + τ₇ p q) * ∫⁻ t, h t ∂ovQ) ∂ovQ := by
        refine lintegral_mono fun r => ?_
        have mh : Measurable fun t : ℝ × ℝ => h (t.1 + τ₀ p q r, t.2 + τ₃ p q r) := by fun_prop
        rw [lintegral_const_mul _ mh, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (ov_shift_two (p₀ p q r) (p₃ p q r) hh) _) _
    _ ≤ _ := by
        rw [lintegral_const_mul _ (mg.mul_const _), lintegral_mul_const _ mg]
        exact mul_le_mul_right (mul_le_mul_left (ov_shift_two (p₂ p q) (p₇ p q) hg) _) _

/-- The volume of a pair whose sum is at most `m`, with the weight of its electron line. -/
theorem ov_volume {m : ℝ} (hm : 0 ≤ m) :
    ∫⁻ r, {r : ℝ × ℝ | r.1 + r.2 ≤ m}.indicator (fun r => ENNReal.ofReal r.2) r ∂ovQ ≤
      ENNReal.ofReal (m ^ 3) := by
  calc _ ≤ ∫⁻ r, (Icc 0 m ×ˢ Icc 0 m).indicator (fun _ => ENNReal.ofReal m) r ∂ovQ := by
        refine ovQ_mono fun a b ha hb => ?_
        by_cases h : a + b ≤ m
        · rw [indicator_of_mem (show (a, b) ∈ {r : ℝ × ℝ | r.1 + r.2 ≤ m} from h),
            indicator_of_mem (show (a, b) ∈ Icc 0 m ×ˢ Icc 0 m from
              ⟨⟨ha.le, by simp only; linarith⟩, ⟨hb.le, by simp only; linarith⟩⟩)]
          exact ENNReal.ofReal_le_ofReal (by simp only; linarith)
        · rw [indicator_of_notMem (show (a, b) ∉ {r : ℝ × ℝ | r.1 + r.2 ≤ m} from h)]
          exact zero_le
    _ ≤ ∫⁻ r, (Icc 0 m ×ˢ Icc 0 m).indicator (fun _ => ENNReal.ofReal m) r ∂volume :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
        rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc), setLIntegral_const,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
          ← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_mul hm]
        congr 1; ring

/-- **Core-dominated form.** The pair `r` is not shifted; its sum is at most the sum of the shifted
pair `t` and at most `M p q`. -/
theorem ov_direct {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {h : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F)
    (hh : Measurable h) {M : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hM : Measurable M)
    {τ₀ τ₃ : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ} (p₀ : ∀ p q r, 0 ≤ τ₀ p q r) (p₃ : ∀ p q r, 0 ≤ τ₃ p q r)
    {κ : ℝ} (h₀ : 0 ≤ κ) (h₁ : κ ≤ 3) :
    ∫⁻ p, ∫⁻ q, ∫⁻ r, ∫⁻ t, F (p, q) *
        ({x : (ℝ × ℝ) × (ℝ × ℝ) | x.1.1 + x.1.2 ≤ max (M (p, q)) 0 ∧ x.1.1 + x.1.2 ≤ x.2.1 + x.2.2 ∧
            0 < x.2.1 ∧ 0 < x.2.2}.indicator (fun x => ENNReal.ofReal x.1.2 * h x.2)
          (r, (t.1 + τ₀ p q r, t.2 + τ₃ p q r))) ∂ovQ ∂ovQ ∂ovQ ∂ovQ ≤
      (∫⁻ p, ∫⁻ q, F (p, q) * ENNReal.ofReal (max (M (p, q)) 0 ^ (3 - κ)) ∂ovQ ∂ovQ) *
        ∫⁻ t, h t * ENNReal.ofReal ((t.1 + t.2) ^ κ) ∂ovQ := by
  have mF : Measurable fun x => F x * ENNReal.ofReal (max (M x) 0 ^ (3 - κ)) := by fun_prop
  rw [← lintegral_mul_const _ mF.lintegral_prod_right']
  refine lintegral_mono fun p => ?_
  have mF' : Measurable fun q => F (p, q) * ENNReal.ofReal (max (M (p, q)) 0 ^ (3 - κ)) :=
    mF.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_mul_const _ mF']
  refine lintegral_mono fun q => ?_
  set m := max (M (p, q)) 0 with hm
  have m0 : 0 ≤ m := le_max_right _ _
  set A : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | x.1.1 + x.1.2 ≤ m ∧ x.1.1 + x.1.2 ≤ x.2.1 + x.2.2 ∧
    0 < x.2.1 ∧ 0 < x.2.2} with hA
  have mA : MeasurableSet A := by
    have m1 : Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.1 + x.1.2 := by fun_prop
    have m2 : Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.1 + x.2.2 := by fun_prop
    have m3 : Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.1 := by fun_prop
    have m4 : Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.2 := by fun_prop
    exact (measurableSet_le m1 measurable_const).inter ((measurableSet_le m1 m2).inter
      ((measurableSet_lt measurable_const m3).inter (measurableSet_lt measurable_const m4)))
  have mφ : Measurable (A.indicator fun x => ENNReal.ofReal x.1.2 * h x.2) :=
    Measurable.indicator (by fun_prop) mA
  have mφr (r : ℝ × ℝ) : Measurable fun t =>
      A.indicator (fun x => ENNReal.ofReal x.1.2 * h x.2) (r, t) :=
    mφ.comp (measurable_const.prodMk measurable_id)
  calc _ ≤ ∫⁻ r, F (p, q) * ∫⁻ t, A.indicator (fun x => ENNReal.ofReal x.1.2 * h x.2) (r, t) ∂ovQ
          ∂ovQ := by
        refine lintegral_mono fun r => ?_
        have : Measurable fun t : ℝ × ℝ => A.indicator (fun x => ENNReal.ofReal x.1.2 * h x.2)
            (r, (t.1 + τ₀ p q r, t.2 + τ₃ p q r)) := (mφr r).comp (by fun_prop)
        rw [lintegral_const_mul _ this]
        exact mul_le_mul_right (ov_shift_two (p₀ p q r) (p₃ p q r) (mφr r)) _
    _ = F (p, q) * ∫⁻ t, ∫⁻ r, A.indicator (fun x => ENNReal.ofReal x.1.2 * h x.2) (r, t) ∂ovQ
          ∂ovQ := by
        rw [lintegral_const_mul _ mφ.lintegral_prod_right',
          lintegral_lintegral_swap (f := fun r t =>
            A.indicator (fun x => ENNReal.ofReal x.1.2 * h x.2) (r, t)) mφ.aemeasurable]
    _ ≤ F (p, q) * ∫⁻ t, ENNReal.ofReal (m ^ (3 - κ)) * (h t * ENNReal.ofReal ((t.1 + t.2) ^ κ))
          ∂ovQ := by
        refine mul_le_mul_right (ovQ_mono fun a b ha hb => ?_) _
        have hT : 0 < a + b := add_pos ha hb
        calc _ ≤ ∫⁻ r, {r : ℝ × ℝ | r.1 + r.2 ≤ min m (a + b)}.indicator
                (fun r => ENNReal.ofReal r.2) r * h (a, b) ∂ovQ := by
              refine lintegral_mono fun r => ?_
              by_cases hr : (r, (a, b)) ∈ A
              · rw [indicator_of_mem hr, indicator_of_mem
                  (show r ∈ {r : ℝ × ℝ | r.1 + r.2 ≤ min m (a + b)} from le_min hr.1 hr.2.1)]
              · rw [indicator_of_notMem hr]; exact zero_le
          _ ≤ ENNReal.ofReal (min m (a + b) ^ 3) * h (a, b) := by
              have ms : MeasurableSet {r : ℝ × ℝ | r.1 + r.2 ≤ min m (a + b)} :=
                measurableSet_le (by fun_prop) (by fun_prop)
              rw [lintegral_mul_const _ (Measurable.indicator (by fun_prop) ms)]
              exact mul_le_mul_left (ov_volume (le_min m0 hT.le)) _
          _ ≤ ENNReal.ofReal (m ^ (3 - κ) * (a + b) ^ κ) * h (a, b) := by
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              have hn : 0 ≤ min m (a + b) := le_min m0 hT.le
              have e : min m (a + b) ^ 3 = min m (a + b) ^ (3 - κ) * min m (a + b) ^ κ := by
                rw [← Real.rpow_add_of_nonneg hn (by linarith) h₀, sub_add_cancel]
                exact (Real.rpow_natCast _ 3).symm
              rw [e]
              exact mul_le_mul (Real.rpow_le_rpow hn (min_le_left _ _) (by linarith))
                (Real.rpow_le_rpow hn (min_le_right _ _) h₀) (Real.rpow_nonneg hn _)
                (Real.rpow_nonneg m0 _)
          _ = _ := by rw [ENNReal.ofReal_mul (Real.rpow_nonneg m0 _)]; ring
    _ = _ := by rw [lintegral_const_mul _ (by fun_prop), mul_assoc]

end QED.ThreeLoopE.SetEOv
