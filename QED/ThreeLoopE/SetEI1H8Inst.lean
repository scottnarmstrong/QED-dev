/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.ThreeLoopE.SetEI1H8Second
public import QED.ThreeLoopE.SetEI1Final
public import QED.ThreeLoopE.SetEI1TabWB2
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The piece `I1H8` from identities between words

`i1H8_of`: the principal value over `u` of `i1TabWB1` is `i1TabWB2` for almost every `(p, q)`,
if for almost every `(s, g)`

* the five combinations of words at the second roots vanish (`H8.SecondGt`, `H8.SecondLt`);
* the values of the `u` step are the tables `i1WB2Gt`, `i1WB2Lt` (`H8.ValueGt`, `H8.ValueLt`).

These four statements are hypotheses here. The charts `(s, g) ↦ (p, q)` are differentiable, so that
they map null sets to null sets (`H8.ae_image`).
-/

@[expose] public section

open MeasureTheory Set Filter Real Topology QED.Polylog

namespace QED.ThreeLoopE

namespace H8

/-! ### The hypotheses -/

/-- The value of the `u` step in the chart `gt`, without the factor `p * q`. -/
noncomputable def valGt (s g : ℝ) : ℝ := ((rowsGt s g).map fun ρ =>
  ρ.1 * h8TabV (i1BZGt s g) (i1BUGt s g) (i1BSGt g) i1BGGt ρ.2.1 ρ.2.2.1 ρ.2.2.2 s g).sum

/-- The value of the `u` step in the chart `lt`, without the factor `p * q`. -/
noncomputable def valLt (s g : ℝ) : ℝ := ((rowsLt s g).map fun ρ =>
  ρ.1 * h8TabV (i1BZLt s g) (i1BULt s g) (i1BSLt g) i1BGLt ρ.2.1 ρ.2.2.1 ρ.2.2.2 s g).sum

/-- The two identities at the second root, chart `gt`. -/
def SecondGt : Prop := ∀ᵐ x ∂i1fDlog2,
  h8SecGt x.1 x.2 4 [] i1BGt13 = 0 ∧ h8SecGt x.1 x.2 4 [] i1BGt14 = 0

/-- The three identities at the second roots, chart `lt`. -/
def SecondLt : Prop := ∀ᵐ x ∂i1fDlog2,
  h8SecLt x.1 x.2 5 [-i1BULt x.1 x.2 8] i1BLt13 = 0 ∧
  h8SecLt x.1 x.2 9 [-i1BULt x.1 x.2 8, -i1BULt x.1 x.2 2, -i1BULt x.1 x.2 11] i1BLt18 = 0 ∧
  h8SecLt x.1 x.2 9 [-i1BULt x.1 x.2 8, -i1BULt x.1 x.2 2, -i1BULt x.1 x.2 11] i1BLt19 = 0

/-- The value in the chart `gt` is the table `i1WB2Gt`. -/
def ValueGt : Prop := ∀ᵐ x ∂i1fDlog2, valGt x.1 x.2 = i1WB2Gt x.1 x.2

/-- The value in the chart `lt` is the table `i1WB2Lt`. -/
def ValueLt : Prop := ∀ᵐ x ∂i1fDlog2, valLt x.1 x.2 = i1WB2Lt x.1 x.2

/-! ### Null sets -/

theorem dlog_ac : dlogMeasure ≪ (volume : Measure ℝ) :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

theorem ac_dlog : (volume : Measure ℝ).restrict (Ioi 0) ≪ dlogMeasure := by
  refine withDensity_absolutelyContinuous' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa using hx

/-- A differentiable map of the quadrant sends null sets to null sets. -/
theorem ae_image {P : ℝ × ℝ → Prop} (h : ∀ᵐ x ∂i1fDlog2, P x) {Ψ : ℝ × ℝ → ℝ × ℝ}
    (hΨ : DifferentiableOn ℝ Ψ (Ioi 0 ×ˢ Ioi 0)) :
    ∀ᵐ x ∂i1fDlog2, ∀ y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), Ψ y = x → P y := by
  have h1 : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0), P x := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (ac_dlog.prod ac_dlog).ae_le h
  rw [ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)] at h1
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h2 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (μ := (volume : Measure (ℝ × ℝ))) (s := {y | ¬(y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) → P y)})
    (hΨ.mono fun y hy => (Classical.not_imp.1 hy).1) (ae_iff.1 h1)
  have h3 : i1fDlog2 ≪ (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact dlog_ac.prod dlog_ac
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h3 h2)] with x hx y hy e
  by_contra hP
  exact hx ⟨y, fun h => hP (h hy), e⟩

theorem ae_pos_ne : ∀ᵐ x ∂i1fDlog2, 0 < x.1 ∧ 0 < x.2 ∧ x.1 ≠ x.2 := by
  have h1 : ∀ᵐ x ∂i1fDlog2, 0 < x.1 := Measure.quasiMeasurePreserving_fst.ae ae_dlog_pos
  have h2 : ∀ᵐ x ∂i1fDlog2, 0 < x.2 := Measure.quasiMeasurePreserving_snd.ae ae_dlog_pos
  have h3 : ∀ᵐ x ∂i1fDlog2, x.1 ≠ x.2 := by
    rw [ae_iff, Measure.measure_prod_null (by
      simpa using measurableSet_eq_fun measurable_fst measurable_snd)]
    refine .of_forall fun a => dlog_ac ?_
    have e : Prod.mk a ⁻¹' {x : ℝ × ℝ | ¬x.1 ≠ x.2} = {a} := by
      ext b; simp [eq_comm]
    rw [e]; exact Real.volume_singleton
  filter_upwards [h1, h2, h3] with x a b c using ⟨a, b, c⟩

/-! ### The charts -/

/-- `(p, q)` in the chart `gt`. -/
noncomputable def chartGt (y : ℝ × ℝ) : ℝ × ℝ :=
  ((1 + y.2) ^ 2 * (1 + y.1) / y.2 ^ 2 - 1, y.1)

/-- `(p, q)` in the chart `lt`. -/
noncomputable def chartLt (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2 ^ 2 * y.1 / (1 + y.2) ^ 2, (1 + y.2) ^ 2 / y.2 ^ 2 - 1 + y.1)

theorem chartGt_diff : DifferentiableOn ℝ chartGt (Ioi 0 ×ˢ Ioi 0) := by
  intro y hy
  have : y.2 ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hy.2)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold chartGt
  fun_prop (disch := assumption)

theorem chartLt_diff : DifferentiableOn ℝ chartLt (Ioi 0 ×ˢ Ioi 0) := by
  intro y hy
  have h2 : 0 < y.2 := hy.2
  have h1 : y.2 ^ 2 ≠ 0 := by positivity
  have h3 : (1 + y.2) ^ 2 ≠ 0 := by positivity
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold chartLt
  fun_prop (disch := assumption)

/-- The parameter `g` of a ratio `r > 1`. -/
theorem exists_par {r : ℝ} (hr : 1 < r) : ∃ g > 0, (1 + g) ^ 2 / g ^ 2 = r := by
  have h : 1 < √r := by rw [lt_sqrt zero_le_one]; simpa using hr
  have h0 : 0 < √r - 1 := by linarith
  refine ⟨(√r - 1)⁻¹, by positivity, ?_⟩
  have e : 1 + (√r - 1)⁻¹ = √r * (√r - 1)⁻¹ := by field_simp; ring
  rw [e, mul_pow, sq_sqrt (by linarith), mul_div_assoc, div_self (by positivity), mul_one]

theorem chartGt_surj {p q : ℝ} (hq : 0 < q) (h : q < p) :
    ∃ y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), chartGt y = (p, q) := by
  obtain ⟨g, hg, e⟩ := exists_par (r := (1 + p) / (1 + q))
    (by rw [one_lt_div (by linarith)]; linarith)
  refine ⟨(q, g), ⟨hq, hg⟩, Prod.ext ?_ rfl⟩
  have : 1 + q ≠ 0 := by positivity
  simp only [chartGt]
  rw [mul_div_right_comm, e]
  field_simp
  ring

theorem chartLt_surj {p q : ℝ} (hp : 0 < p) (h : p < q) :
    ∃ y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), chartLt y = (p, q) := by
  obtain ⟨g, hg, e⟩ := exists_par (r := (1 + q) / (1 + p))
    (by rw [one_lt_div (by linarith)]; linarith)
  have hq := hp.trans h
  have hr : 0 < (1 + q) / (1 + p) := by positivity
  refine ⟨(p * ((1 + q) / (1 + p)), g), ⟨mul_pos hp hr, hg⟩, Prod.ext ?_ ?_⟩
  · simp only [chartLt]
    rw [← e]
    field_simp
  · simp only [chartLt]
    rw [e]
    field_simp
    ring

/-! ### The principal value in the charts -/

theorem pv_gt {s g : ℝ} (hs : 0 < s) (hg : 0 < g) (h13 : h8SecGt s g 4 [] i1BGt13 = 0)
    (h14 : h8SecGt s g 4 [] i1BGt14 = 0) (hv : valGt s g = i1WB2Gt s g) :
    HasPVFP (fun u => i1TabWB1 (chartGt (s, g)).1 (chartGt (s, g)).2 u)
      ((chartGt (s, g)).1 / (chartGt (s, g)).2)
      (i1TabWB2 (chartGt (s, g)).1 (chartGt (s, g)).2) := by
  simp only [chartGt]
  set p := (1 + g) ^ 2 * (1 + s) / g ^ 2 - 1 with hp
  have h : s < p := by
    rw [hp, lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hg hs]
  have e : (1 + p) / (1 + s) = (1 + g) ^ 2 / g ^ 2 := by rw [hp]; field_simp; ring
  have ea : -i1BUGt s g 5 = p / s := by
    simp only [i1BUGt, neg_neg, hp]
    field_simp
    ring
  have H := (h8_i1BGt_of hs hg h13 h14).const_mul (p * s)
  rw [ea, show ((rowsGt s g).map _).sum = i1WB2Gt s g from hv, ← i1TabWB2_gt hs hg, ← hp] at H
  convert H using 2 with u
  rw [i1TabWB1, ite_eq_left h, e, i1WB2Par_eq hg]
  ring

theorem pv_lt {s g : ℝ} (hs : 0 < s) (hg : 0 < g)
    (h13 : h8SecLt s g 5 [-i1BULt s g 8] i1BLt13 = 0)
    (h18 : h8SecLt s g 9 [-i1BULt s g 8, -i1BULt s g 2, -i1BULt s g 11] i1BLt18 = 0)
    (h19 : h8SecLt s g 9 [-i1BULt s g 8, -i1BULt s g 2, -i1BULt s g 11] i1BLt19 = 0)
    (hv : valLt s g = i1WB2Lt s g) :
    HasPVFP (fun u => i1TabWB1 (chartLt (s, g)).1 (chartLt (s, g)).2 u)
      ((chartLt (s, g)).1 / (chartLt (s, g)).2)
      (i1TabWB2 (chartLt (s, g)).1 (chartLt (s, g)).2) := by
  simp only [chartLt]
  set p := g ^ 2 * s / (1 + g) ^ 2 with hp
  set q := (1 + g) ^ 2 / g ^ 2 - 1 + s with hq
  have h1 : p < s := by
    rw [hp, div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hg hs]
  have h2 : 1 < (1 + g) ^ 2 / g ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have h : ¬q < p := not_lt.2 (by rw [hq]; linarith)
  have e : (1 + q) / (1 + p) = (1 + g) ^ 2 / g ^ 2 := by rw [hp, hq]; field_simp; ring
  have es : p * ((1 + g) ^ 2 / g ^ 2) = s := by rw [hp]; field_simp
  have hq0 : 0 < q := by rw [hq]; linarith
  have eq' : q = (s * g ^ 2 + 2 * g + 1) / g ^ 2 := by rw [hq]; field_simp; ring
  have ea : -i1BULt s g 8 = p / q := by
    rw [eq', hp]
    simp only [i1BULt, neg_neg]
    field_simp
    ring
  have H := (h8_i1BLt_of hs hg h13 h18 h19).const_mul (p * q)
  rw [ea, show ((rowsLt s g).map _).sum = i1WB2Lt s g from hv, ← i1TabWB2_lt hs hg, ← hp,
    ← hq] at H
  convert H using 2 with u
  rw [i1TabWB1, ite_eq_right h, e, i1WB2Par_eq hg, es]
  ring

end H8

/-- **The piece `I1H8`, conditionally on identities between words**: the principal value over `u`
of the table `i1TabWB1` at `u = p / q` is the table `i1TabWB2`, for almost every `(p, q)`. -/
theorem i1H8_of (h1 : H8.SecondGt) (h2 : H8.SecondLt) (h3 : H8.ValueGt) (h4 : H8.ValueLt) :
    I1H8 i1TabWB1 i1TabWB2 := by
  filter_upwards [H8.ae_pos_ne, H8.ae_image (h1.and h3) H8.chartGt_diff,
    H8.ae_image (h2.and h4) H8.chartLt_diff] with x hx hg hl
  obtain ⟨hp, hq, hne⟩ := hx
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨y, hy, e⟩ := H8.chartLt_surj hp h
    obtain ⟨⟨a, b, c⟩, d⟩ := hl y hy e
    have H := H8.pv_lt hy.1 hy.2 a b c d
    rwa [e] at H
  · obtain ⟨y, hy, e⟩ := H8.chartGt_surj hq h
    obtain ⟨⟨a, b⟩, d⟩ := hg y hy e
    have H := H8.pv_gt hy.1 hy.2 a b d
    rwa [e] at H

end QED.ThreeLoopE

end
