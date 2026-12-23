/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7D1Fubini
import QED.ThreeLoopD.SetDMastersI3FValCoV

/-!
# A logarithmic chart for the derivative of the dotted I7

At fixed `b` the bubble variable `w` is replaced by the ratio `a = b (w + u) / (b + s - w)`, and
then `u = (b + s) V` and `s = 1 / σ`. The density has the rational factor `1 / (a (1 + V))`, its
arguments are linear in `σ`, and the scale can be integrated first.
-/

public section

open MeasureTheory Set Real QED.Polylog
open scoped ENNReal

namespace QED.ThreeLoopE

/-- The density of the fiber at `b` in the coordinates `a`, `V`, `σ`. -/
@[expose] noncomputable def i7d1LinDensity (b a V σ : ℝ) : ℝ :=
  let P₁ := 1 + b * σ
  let P₂ := 1 + V + (1 - b) * (1 + b * V) * σ
  let P₃ := 1 + b * (1 - b) * σ
  let P₄ := V + (1 + b * V) * σ
  let q := 1 / (P₁ * P₂)
  let L := log (P₁ * P₂ / (P₃ * P₄))
  let H := 3 * log P₁ - log σ - 4 * log P₄ - log V + 4 * log (1 + V) - 2 * log b +
    2 * log (a * b / (a + b) ^ 2)
  (H * L + Li₂ q - log q * L - 2 * L ^ 2) / (a * (1 + V))

/-- The Jacobian of the chart. -/
private noncomputable def i7d1Jac (b a V σ : ℝ) : ℝ :=
  (σ ^ 2)⁻¹ * ((b + σ⁻¹) * (b * ((b + σ⁻¹) * (1 + V)) / (a + b) ^ 2))

private noncomputable def i7d1W (b s u a : ℝ) : ℝ := (a * (b + s) - b * u) / (a + b)

private theorem i7d1_lin_density_eq {b a V σ : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (ha : 0 < a)
    (hV : 0 < V) (hσ : 0 < σ) :
    i7d1Jac b a V σ *
        i7FirstFiber b σ⁻¹ ((b + σ⁻¹) * V) (i7d1W b σ⁻¹ ((b + σ⁻¹) * V) a) =
      i7d1LinDensity b a V σ := by
  obtain ⟨hb0, hb1⟩ := hb
  have hc : 0 < 1 - b := sub_pos.mpr hb1
  have h1 : 0 < 1 + b * σ := by positivity
  have h2 : 0 < 1 + V + (1 - b) * (1 + b * V) * σ := by positivity
  have h3 : 0 < 1 + b * (1 - b) * σ := by positivity
  have h4 : 0 < V + (1 + b * V) * σ := by positivity
  have hu : (b + σ⁻¹) * V = (1 + b * σ) * V / σ := by field_simp; ring
  have hu1 : 1 + (1 + b * σ) * V / σ = (V + (1 + b * V) * σ) / σ := by field_simp; ring
  have hx : b + σ⁻¹ - i7d1W b σ⁻¹ ((1 + b * σ) * V / σ) a =
      b * ((1 + b * σ) * (1 + V) / σ) / (a + b) := by
    unfold i7d1W
    field_simp
    ring
  have hy : i7d1W b σ⁻¹ ((1 + b * σ) * V / σ) a + (1 + b * σ) * V / σ =
      a * ((1 + b * σ) * (1 + V) / σ) / (a + b) := by
    unfold i7d1W
    field_simp
    ring
  have hq : σ⁻¹ ^ 2 / ((σ⁻¹ + b * (1 - b)) * ((V + (1 + b * V) * σ) / σ) + σ⁻¹ ^ 2) =
      1 / ((1 + b * σ) * (1 + V + (1 - b) * (1 + b * V) * σ)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring
  have hq1 : 1 - 1 / ((1 + b * σ) * (1 + V + (1 - b) * (1 + b * V) * σ)) =
      ((1 + b * σ) * (1 + V + (1 - b) * (1 + b * V) * σ) /
        ((1 + b * (1 - b) * σ) * (V + (1 + b * V) * σ)))⁻¹ := by
    rw [inv_div]
    field_simp
    ring
  have hlu : log ((1 + b * σ) * V / σ) = log (1 + b * σ) + log V - log σ := by
    rw [log_div (by positivity) hσ.ne', log_mul h1.ne' hV.ne']
  have hl4 : log ((V + (1 + b * V) * σ) / σ) = log (V + (1 + b * V) * σ) - log σ :=
    log_div h4.ne' hσ.ne'
  have hlp : log (b * ((1 + b * σ) * (1 + V) / σ) / (a + b) *
      (a * ((1 + b * σ) * (1 + V) / σ) / (a + b))) =
      log (a * b / (a + b) ^ 2) + 2 * (log (1 + b * σ) + log (1 + V) - log σ) := by
    rw [show b * ((1 + b * σ) * (1 + V) / σ) / (a + b) *
        (a * ((1 + b * σ) * (1 + V) / σ) / (a + b)) =
        a * b / (a + b) ^ 2 * ((1 + b * σ) * (1 + V) / σ) ^ 2 by field_simp,
      log_mul (by positivity) (by positivity), log_pow, log_div (by positivity) hσ.ne',
      log_mul h1.ne' (by positivity)]
    push_cast
    ring
  unfold i7FirstFiber i7BubbleNumerator i7BubbleH i7d1LinDensity i7d1Jac
  dsimp only
  rw [hu, hx, hy, hu1, hq, hlu, hl4, hlp, hq1, log_inv, log_inv]
  generalize log ((1 + b * σ) * (1 + V + (1 - b) * (1 + b * V) * σ) /
        ((1 + b * (1 - b) * σ) * (V + (1 + b * V) * σ))) = L
  generalize Li₂ (1 / ((1 + b * σ) * (1 + V + (1 - b) * (1 + b * V) * σ))) = K
  generalize log (1 / ((1 + b * σ) * (1 + V + (1 - b) * (1 + b * V) * σ))) = Q
  generalize log (a * b / (a + b) ^ 2) = A
  field_simp
  ring

/-! ### Transport of nonnegative densities -/

private theorem i7d1_lintegral_w {b s u : ℝ} (hb : 0 < b) (hs : 0 < s) (hu : 0 < u)
    (g : ℝ → ℝ≥0∞) :
    (∫⁻ w in Ioo 0 s, g w) = ∫⁻ a in Ioo (b * u / (b + s)) (s + u),
      ENNReal.ofReal (b * (b + s + u) / (a + b) ^ 2) * g (i7d1W b s u a) := by
  have hbs : 0 < b + s := by positivity
  have hpos (a : ℝ) (ha : a ∈ Ioo (b * u / (b + s)) (s + u)) : 0 < a + b :=
    add_pos ((by positivity : 0 < b * u / (b + s)).trans ha.1) hb
  have hi : i7d1W b s u '' Ioo (b * u / (b + s)) (s + u) = Ioo 0 s := by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hp := hpos a ha
      have h1 := (div_lt_iff₀ hbs).1 ha.1
      exact ⟨div_pos (by linarith) hp, (div_lt_iff₀ hp).2 (by nlinarith [ha.2])⟩
    · intro hw
      have hd : 0 < b + s - w := by linarith [hw.2]
      refine ⟨b * (w + u) / (b + s - w), ⟨?_, ?_⟩, ?_⟩
      · rw [div_lt_div_iff₀ hbs hd]
        nlinarith [mul_pos hb (mul_pos hw.1 (by positivity : 0 < b + s + u))]
      · rw [div_lt_iff₀ hd]
        nlinarith [mul_pos (sub_pos.2 hw.2) (by positivity : 0 < b + s + u)]
      · have h2 : b * (w + u) / (b + s - w) + b = b * (b + s + u) / (b + s - w) := by
          field_simp
          ring
        unfold i7d1W
        rw [h2]
        field_simp
        ring
  have hd (a : ℝ) (ha : a ∈ Ioo (b * u / (b + s)) (s + u)) :
      HasDerivWithinAt (i7d1W b s u) (b * (b + s + u) / (a + b) ^ 2)
        (Ioo (b * u / (b + s)) (s + u)) a := by
    have hp := hpos a ha
    refine ((((hasDerivAt_id' a).mul_const (b + s)).sub_const (b * u)).div
      ((hasDerivAt_id' a).add_const b) hp.ne').hasDerivWithinAt.congr_deriv ?_
    congr 1
    ring
  have hinj : InjOn (i7d1W b s u) (Ioo (b * u / (b + s)) (s + u)) := by
    intro x hx y hy h
    have h1 := (div_eq_div_iff (hpos x hx).ne' (hpos y hy).ne').1 h
    have h2 : b * (b + s + u) * (x - y) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (by positivity)
    · linarith
  rw [← hi, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
  have hp := hpos a ha
  rw [abs_of_pos (by positivity)]

private theorem i7d1_lintegral_inv (g : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioi (0 : ℝ), g s) =
      ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (σ ^ 2)⁻¹ * g σ⁻¹ := by
  have hi : (fun σ : ℝ => σ⁻¹) '' Ioi 0 = Ioi 0 := by
    ext s
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact inv_pos.2 hx, fun hs => ⟨s⁻¹, inv_pos.2 hs, inv_inv s⟩⟩
  have hd (σ : ℝ) (hσ : σ ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun σ : ℝ => σ⁻¹) (-(σ ^ 2)⁻¹) (Ioi 0) σ :=
    (hasDerivAt_inv (ne_of_gt hσ)).hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd
    (fun _ _ _ _ h => inv_injective h) g
  rw [hi] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
  rw [abs_neg, abs_of_nonneg (by positivity)]

/-- The region of the chart at fixed `b`, in the order `a`, `V`, `σ`. -/
private def i7d1Region (b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | b * x.2.1 < x.1 ∧ x.2.2 * (x.1 - b * x.2.1) < 1 + x.2.1}

private theorem i7d1_region_measurable (b : ℝ) : MeasurableSet (i7d1Region b) :=
  (measurableSet_lt (f := fun x : ℝ × ℝ × ℝ => b * x.2.1) (g := fun x => x.1)
    (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (f := fun x : ℝ × ℝ × ℝ => x.2.2 * (x.1 - b * x.2.1))
      (g := fun x => 1 + x.2.1) (by fun_prop) (by fun_prop))

private noncomputable def i7d1Pull (b : ℝ) (g : ℝ × ℝ × ℝ → ℝ≥0∞) (x : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  (i7d1Region b).indicator (fun x => ENNReal.ofReal (i7d1Jac b x.1 x.2.1 x.2.2) *
    g (x.2.2⁻¹, (b + x.2.2⁻¹) * x.2.1, i7d1W b x.2.2⁻¹ ((b + x.2.2⁻¹) * x.2.1) x.1)) x

private theorem i7d1_measurable_pull (b : ℝ) {g : ℝ × ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (i7d1Pull b g) := by
  refine Measurable.indicator ?_ (i7d1_region_measurable b)
  unfold i7d1Jac i7d1W
  exact (by fun_prop : Measurable _).mul (hg.comp (by fun_prop))

private theorem i7d1_pull_a {b V σ : ℝ} (hb : 0 < b) (hV : 0 < V) (hσ : 0 < σ)
    (g : ℝ × ℝ × ℝ → ℝ≥0∞) :
    ENNReal.ofReal (σ ^ 2)⁻¹ * (ENNReal.ofReal (b + σ⁻¹) *
        ∫⁻ w in Ioo 0 σ⁻¹, g (σ⁻¹, (b + σ⁻¹) * V, w)) =
      ∫⁻ a in Ioi (0 : ℝ), i7d1Pull b g (a, V, σ) := by
  have hs : 0 < σ⁻¹ := inv_pos.2 hσ
  have hk : 0 < b + σ⁻¹ := by positivity
  have he : Ioi (0 : ℝ) ∩ {a | (a, V, σ) ∈ i7d1Region b} =
      Ioo (b * ((b + σ⁻¹) * V) / (b + σ⁻¹)) (σ⁻¹ + (b + σ⁻¹) * V) := by
    have h1 : b * ((b + σ⁻¹) * V) / (b + σ⁻¹) = b * V := by field_simp
    have h2 : σ⁻¹ + (b + σ⁻¹) * V = (1 + V) / σ + b * V := by field_simp; ring
    rw [h1, h2]
    ext a
    simp only [i7d1Region, mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨-, h3, h4⟩
      refine ⟨h3, ?_⟩
      have := (lt_div_iff₀ hσ).2 (by linarith : (a - b * V) * σ < 1 + V)
      linarith
    · rintro ⟨h3, h4⟩
      have := (lt_div_iff₀ hσ).1 (by linarith : a - b * V < (1 + V) / σ)
      exact ⟨(by positivity : 0 < b * V).trans h3, h3, by linarith⟩
  have hm : MeasurableSet {a | (a, V, σ) ∈ i7d1Region b} :=
    (i7d1_region_measurable b).preimage (by fun_prop : Measurable fun a : ℝ => (a, V, σ))
  rw [i7d1_lintegral_w hb hs (mul_pos hk hV), ← he,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change _ = ∫⁻ a in Ioi (0 : ℝ), {a | (a, V, σ) ∈ i7d1Region b}.indicator
    (fun a => ENNReal.ofReal (i7d1Jac b a V σ) *
      g (σ⁻¹, (b + σ⁻¹) * V, i7d1W b σ⁻¹ ((b + σ⁻¹) * V) a)) a
  rw [setLIntegral_indicator hm, inter_comm]
  refine setLIntegral_congr_fun (hm.inter measurableSet_Ioi) fun a _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold i7d1Jac
  ring

private theorem i7d1_lintegral_chart {b : ℝ} (hb : 0 < b) {g : ℝ × ℝ × ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ∫⁻ w in Ioo 0 s, g (s, u, w)) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ V in Ioi (0 : ℝ), ∫⁻ σ in Ioi (0 : ℝ),
        i7d1Pull b g (a, V, σ) := by
  have hp := i7d1_measurable_pull b hg
  have m1 : Measurable (Function.uncurry fun σ V => ∫⁻ a in Ioi (0 : ℝ),
      i7d1Pull b g (a, V, σ)) :=
    (hp.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
      (p.2, p.1.2, p.1.1))).lintegral_prod_right'
  have m2 : Measurable (Function.uncurry fun V a => ∫⁻ σ in Ioi (0 : ℝ),
      i7d1Pull b g (a, V, σ)) :=
    (hp.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
      (p.1.2, p.1.1, p.2))).lintegral_prod_right'
  calc
    _ = ∫⁻ σ in Ioi (0 : ℝ), ∫⁻ V in Ioi (0 : ℝ), ∫⁻ a in Ioi (0 : ℝ),
        i7d1Pull b g (a, V, σ) := by
      rw [i7d1_lintegral_inv]
      refine setLIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
      have hσ0 : 0 < σ := hσ
      rw [i7_lintegral_scale_Ioi (by positivity : 0 < b + σ⁻¹),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioi fun V hV => i7d1_pull_a hb hV hσ0 g
    _ = ∫⁻ V in Ioi (0 : ℝ), ∫⁻ σ in Ioi (0 : ℝ), ∫⁻ a in Ioi (0 : ℝ),
        i7d1Pull b g (a, V, σ) := lintegral_lintegral_swap m1.aemeasurable
    _ = ∫⁻ V in Ioi (0 : ℝ), ∫⁻ a in Ioi (0 : ℝ), ∫⁻ σ in Ioi (0 : ℝ),
        i7d1Pull b g (a, V, σ) := by
      refine lintegral_congr fun V => ?_
      exact lintegral_lintegral_swap (hp.comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
        (p.2, V, p.1))).aemeasurable
    _ = _ := lintegral_lintegral_swap m2.aemeasurable

/-! ### Signed densities -/

private theorem i7d1_signed {μ₁ μ₂ μ₃ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite μ₃]
    {F : ℝ × ℝ × ℝ → ℝ} (hF : Measurable F)
    (hp : (∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (1 * F (x, y, z)) ∂μ₃ ∂μ₂ ∂μ₁) ≠ ∞)
    (hn : (∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (-1 * F (x, y, z)) ∂μ₃ ∂μ₂ ∂μ₁) ≠ ∞) :
    (∫ x, ∫ y, ∫ z, F (x, y, z) ∂μ₃ ∂μ₂ ∂μ₁) =
      (∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (1 * F (x, y, z)) ∂μ₃ ∂μ₂ ∂μ₁).toReal -
        (∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (-1 * F (x, y, z)) ∂μ₃ ∂μ₂ ∂μ₁).toReal := by
  have hl (c : ℝ) : (∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (c * F (x, y, z)) ∂μ₃ ∂μ₂ ∂μ₁) =
      ∫⁻ p, ENNReal.ofReal (c * F p) ∂(μ₁.prod (μ₂.prod μ₃)) := by
    have hm : Measurable fun p => ENNReal.ofReal (c * F p) := by fun_prop
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun x => ?_
    exact (lintegral_prod (fun q : ℝ × ℝ => ENNReal.ofReal (c * F (x, q)))
      (hm.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (x, q))).aemeasurable).symm
  rw [hl] at hp hn ⊢
  rw [hl]
  have hi : Integrable F (μ₁.prod (μ₂.prod μ₃)) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    refine (lintegral_mono (g := fun p => ENNReal.ofReal (1 * F p) + ENNReal.ofReal (-1 * F p))
      fun p => ?_).trans_lt ?_
    · dsimp only
      rw [Real.enorm_eq_ofReal_abs, one_mul, neg_one_mul]
      rcases le_total 0 (F p) with h | h
      · rw [abs_of_nonneg h]
        exact le_self_add
      · rw [abs_of_nonpos h]
        exact le_add_self
    · rw [lintegral_add_left (by fun_prop)]
      exact ENNReal.add_lt_top.2 ⟨hp.lt_top, hn.lt_top⟩
  simp only [one_mul, neg_one_mul]
  rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae] with x hx
  exact (integral_prod _ hx).symm

/-- **The logarithmic chart.** At almost every `b` the fiber is an iterated integral whose
density has arguments linear in the innermost variable. -/
theorem i7d1_fiber_eq_linear : ∀ᵐ b ∂volume.restrict (Ioo (0 : ℝ) 1),
    i7d1FiberIntegral b = ∫ a in Ioi (0 : ℝ), ∫ V in Ioo 0 (a / b),
      ∫ σ in Ioo 0 ((1 + V) / (a - b * V)), i7d1LinDensity b a V σ := by
  filter_upwards [i7d1_fiber_finite 1, i7d1_fiber_finite (-1),
    ae_restrict_mem measurableSet_Ioo] with b h1 h2 hb
  have hb0 := hb.1
  let F (x : ℝ × ℝ × ℝ) : ℝ := {x : ℝ × ℝ × ℝ | 0 < x.2.2 ∧ x.2.2 < x.1}.indicator
    (fun x => i7FirstFiber b x.1 x.2.1 x.2.2) x
  let G (x : ℝ × ℝ × ℝ) : ℝ := (i7d1Region b).indicator (fun x =>
    i7d1Jac b x.1 x.2.1 x.2.2 * i7FirstFiber b x.2.2⁻¹ ((b + x.2.2⁻¹) * x.2.1)
      (i7d1W b x.2.2⁻¹ ((b + x.2.2⁻¹) * x.2.1) x.1)) x
  have hf : Measurable fun x : ℝ × ℝ × ℝ => i7FirstFiber b x.1 x.2.1 x.2.2 :=
    i7d1_measurable_fiber measurable_const (by fun_prop) (by fun_prop) (by fun_prop)
  have hF : Measurable F := hf.indicator
    ((measurableSet_lt (f := fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) (g := fun x => x.2.2)
      (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (f := fun x : ℝ × ℝ × ℝ => x.2.2) (g := fun x => x.1)
        (by fun_prop) (by fun_prop)))
  have hG : Measurable G := by
    refine Measurable.indicator ?_ (i7d1_region_measurable b)
    unfold i7d1Jac i7d1W
    exact (by fun_prop : Measurable _).mul (i7d1_measurable_fiber (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop))
  have eF (c : ℝ) : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ∫⁻ w,
      ENNReal.ofReal (c * F (s, u, w))) = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ∫⁻ w in Ioo 0 s, ENNReal.ofReal (c * i7FirstFiber b s u w) := by
    refine lintegral_congr fun s => lintegral_congr fun u => ?_
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ Ioo 0 s
    · rw [indicator_of_mem hw]
      simp only [F]
      rw [indicator_of_mem (show (s, u, w) ∈ {x : ℝ × ℝ × ℝ | 0 < x.2.2 ∧ x.2.2 < x.1} from hw)]
    · rw [indicator_of_notMem hw]
      simp only [F]
      rw [indicator_of_notMem
        (show (s, u, w) ∉ {x : ℝ × ℝ × ℝ | 0 < x.2.2 ∧ x.2.2 < x.1} from hw)]
      simp
  have eG (c : ℝ) : (∫⁻ a in Ioi (0 : ℝ), ∫⁻ V in Ioi (0 : ℝ), ∫⁻ σ in Ioi (0 : ℝ),
      ENNReal.ofReal (c * G (a, V, σ))) = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
        ∫⁻ w in Ioo 0 s, ENNReal.ofReal (c * i7FirstFiber b s u w) := by
    rw [i7d1_lintegral_chart hb0 (g := fun x => ENNReal.ofReal
      (c * i7FirstFiber b x.1 x.2.1 x.2.2)) (by fun_prop)]
    refine lintegral_congr fun a => ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun V hV => ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
    have hV0 : 0 < V := hV
    have hσ0 : 0 < σ := hσ
    dsimp only [G, i7d1Pull]
    by_cases hx : (a, V, σ) ∈ i7d1Region b
    · rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_mul (by
        unfold i7d1Jac; positivity)]
      congr 1
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      simp
  have sF := i7d1_signed (μ₁ := volume.restrict (Ioi 0)) (μ₂ := volume.restrict (Ioi 0))
    (μ₃ := volume) hF (by rwa [eF]) (by rwa [eF])
  have sG := i7d1_signed (μ₁ := volume.restrict (Ioi 0)) (μ₂ := volume.restrict (Ioi 0))
    (μ₃ := volume.restrict (Ioi 0)) hG (by rwa [eG]) (by rwa [eG])
  rw [eF, eF] at sF
  rw [eG, eG, ← sF] at sG
  have lF : (∫ s in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), ∫ w, F (s, u, w)) =
      i7d1FiberIntegral b := by
    unfold i7d1FiberIntegral
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [← (integral_i7BubbleFirstMoment hb0 hs hu).2, ← integral_indicator measurableSet_Ioo]
    rfl
  rw [← lF, ← sG]
  refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  have ha0 : 0 < a := ha
  have hV : Ioi (0 : ℝ) ∩ Iio (a / b) = Ioo 0 (a / b) := rfl
  rw [← hV, ← setIntegral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioi fun V hV => ?_
  have hV0 : 0 < V := hV
  by_cases h : V < a / b
  · have hd : 0 < a - b * V := by linarith [(lt_div_iff₀ hb0).1 h]
    rw [indicator_of_mem (show V ∈ Iio (a / b) from h),
      show Ioo 0 ((1 + V) / (a - b * V)) = Ioi (0 : ℝ) ∩ Iio ((1 + V) / (a - b * V)) from rfl,
      ← setIntegral_indicator measurableSet_Iio]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
    dsimp only [G]
    by_cases hx : σ < (1 + V) / (a - b * V)
    · rw [indicator_of_mem (show σ ∈ Iio _ from hx), indicator_of_mem
        (show (a, V, σ) ∈ i7d1Region b from ⟨by linarith, (lt_div_iff₀ hd).1 hx⟩)]
      exact i7d1_lin_density_eq hb ha0 hV0 hσ
    · rw [indicator_of_notMem (show σ ∉ Iio _ from hx), indicator_of_notMem
        (show (a, V, σ) ∉ i7d1Region b from fun hh => hx ((lt_div_iff₀ hd).2 hh.2))]
  · rw [indicator_of_notMem (show V ∉ Iio (a / b) from h)]
    refine (setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_).trans (integral_zero _ _)
    exact indicator_of_notMem
      (fun hh : (a, V, σ) ∈ i7d1Region b => h ((lt_div_iff₀ hb0).2 (by linarith [hh.1]))) _

end QED.ThreeLoopE
