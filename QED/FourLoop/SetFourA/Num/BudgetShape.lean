/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BudgetRule
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The error of the rule in the shapes at one scale

* `Covers p l`: the intervals of the list `l` are `[5⁻ᵖ⁻¹, 5⁻ᵖ]`, `[5⁻ᵖ⁻², 5⁻ᵖ⁻¹]`, ... and at last
  `[0, 5⁻ᵠ]` with `5 · 5⁻ᵠ ≤ 4 M`; all orders are positive.
* `angularSum_error`: the error in the angular variable at one ratio.
* `shapeSum_error`: the error at one scale, `shapeError`.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop.SetFourA.Num.Budget

variable {c : BoundData} {R : RuleFamily} {δ x r : ℝ}

/-! ### Integrability of the slices -/

/-- The bound of the integrand at a fixed scale. -/
theorem weighted_le (h : RealBound c) (hc : 0 ≤ c.realConst) (hr : r ∈ Ioo (0 : ℝ) 1) {w : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) 1) : ‖weighted x r w‖ ≤ c.realConst * logGrowth x ^ 2 * 1 := by
  refine (h x r w hr hw).trans ?_
  have : 1 / (1 + r ^ 2 * Real.exp (2 * x)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  gcongr
  exact (min_le_right _ _).trans this

theorem integrableOn_weighted (h : RealBound c) (hc : 0 ≤ c.realConst) (m : WeightedMeasurable)
    (hr : r ∈ Ioo (0 : ℝ) 1) : IntegrableOn (fun w => weighted x r w) (Ioo 0 1) :=
  Measure.integrableOn_of_bounded (M := c.realConst * logGrowth x ^ 2 * 1) (by simp)
    (m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hw => weighted_le h hc hr hw)

theorem integrableOn_ratioIntegral (h : RealBound c) (hc : 0 ≤ c.realConst)
    (m : WeightedMeasurable) (x : ℝ) : IntegrableOn (ratioIntegral x) (Ioo 0 1) := by
  have int : IntegrableOn (fun p : ℝ × ℝ => weighted x p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) :=
    Measure.integrableOn_of_bounded (M := c.realConst * logGrowth x ^ 2 * 1)
      (by rw [Measure.volume_eq_prod, Measure.prod_prod]; simp)
      (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        fun _ hp => weighted_le h hc hp.1 hp.2)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at int
  exact int.integral_prod_left

/-! ### The angular variable -/

/-- The intervals of the list cover `[0, 5⁻ᵖ]`. -/
def Covers (x : ℝ) : ℕ → List (Panel × ℕ) → Prop
  | _, [] => False
  | p, (.last q, n) :: l => q = p ∧ 0 < n ∧ l = [] ∧ 5 * (1 / 5 : ℝ) ^ p ≤ 4 * Real.exp x
  | p, (.step q, n) :: l => q = p ∧ 0 < n ∧ Covers x (p + 1) l
  | _, (.full, _) :: _ => False

/-- The lists of intervals which are allowed at the scale `x`. -/
def Allowed (x : ℝ) (l : List (Panel × ℕ)) : Prop :=
  Covers x 0 l ∨ ∃ n, 0 < n ∧ 4 ≤ Real.exp x ∧ l = [(.full, n)]

/-- The error on one interval, per unit of the bound at `t = 1`. -/
noncomputable def panelError (c : BoundData) (δ : ℝ) : Panel × ℕ → ℝ
  | (.full, n) => ruleFactor c.fullEllipse (2 * n) δ
  | (.step p, n) => 4 / 5 * ((1 / 5) ^ p) ^ 3 * ruleFactor c.panelEllipse n δ
  | (.last p, n) => ((1 / 5) ^ p) ^ 3 * ruleFactor c.panelEllipse n δ

/-- The error on all intervals, per unit of the bound at `t = 1`. -/
noncomputable def panelsError (c : BoundData) (δ : ℝ) (l : List (Panel × ℕ)) : ℝ :=
  (l.map (panelError c δ)).sum

/-- The orders which the panels use. -/
def panelOrder (p : Panel × ℕ) : ℕ := if p.1 = .full then 2 * p.2 else p.2

theorem edgeMajorant_eq (c : BoundData) (x r t : ℝ) :
    edgeMajorant c x r t = edgeMajorant c x r 1 * t ^ 2 := by
  rw [edgeMajorant, edgeMajorant]; ring

theorem edgeMajorant_nonneg (hc : 0 ≤ c.edgeConst) (x r t : ℝ) : 0 ≤ edgeMajorant c x r t := by
  have : 0 < Real.exp x := Real.exp_pos x
  rw [edgeMajorant]; positivity

theorem covers_error (h : EdgeBound c) (hc : 0 ≤ c.edgeConst) (hρ : 1 < c.panelEllipse)
    (hr : r ∈ Ioo (0 : ℝ) 1) (int : IntegrableOn (edge x r) (Ioo 0 1)) :
    ∀ (l : List (Panel × ℕ)) (p : ℕ), Covers x p l →
      (∀ q ∈ l, IsRule (panelOrder q) (R.node (panelOrder q)) (R.weight (panelOrder q)) δ) →
      |(l.map fun q => panelSum R q.2 x r q.1).sum - ∫ y in Ioo 0 ((1 / 5 : ℝ) ^ p), edge x r y| ≤
        edgeMajorant c x r 1 * panelsError c δ l
  | [], _, hl, _ => hl.elim
  | (.full, _) :: _, _, hl, _ => hl.elim
  | (.last q, n) :: l, p, hl, rules => by
    obtain ⟨rfl, hn, rfl, hM⟩ := hl
    have t₀ : 0 < (1 / 5 : ℝ) ^ q := by positivity
    have t₁ : (1 / 5 : ℝ) ^ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have k := apply_error (n := n) (rules _ List.mem_cons_self) hn t₀ hρ
      (edgeMajorant_nonneg hc x r _) (((h x r hr).2 _ t₀ t₁).2 hM)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, panelsError,
      panelError]
    refine k.trans (le_of_eq ?_)
    rw [edgeMajorant_eq]; ring
  | (.step q, n) :: l, p, hl, rules => by
    obtain ⟨rfl, hn, hl⟩ := hl
    have t₀ : 0 < (1 / 5 : ℝ) ^ q := by positivity
    have t₁ : (1 / 5 : ℝ) ^ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have s : (1 / 5 : ℝ) ^ (q + 1) = (1 / 5) ^ q / 5 := by rw [pow_succ]; ring
    have lt : (1 / 5 : ℝ) ^ (q + 1) < (1 / 5) ^ q := by rw [s]; linarith
    have s₀ : 0 < (1 / 5 : ℝ) ^ (q + 1) := by positivity
    have cont := ((h x r hr).2 _ t₀ t₁).1
    rw [← s] at cont
    have k := apply_error (n := n) (rules _ List.mem_cons_self) hn lt hρ
      (edgeMajorant_nonneg hc x r _) cont
    have rest := covers_error h hc hρ hr int l (q + 1) hl fun p hp =>
      rules p (List.mem_cons_of_mem _ hp)
    have split : ∫ y in Ioo 0 ((1 / 5 : ℝ) ^ q), edge x r y =
        (∫ y in Ioo ((1 / 5 : ℝ) ^ (q + 1)) ((1 / 5) ^ q), edge x r y) +
          ∫ y in Ioo 0 ((1 / 5 : ℝ) ^ (q + 1)), edge x r y := by
      have i₁ : IntervalIntegrable (edge x r) volume 0 ((1 / 5 : ℝ) ^ (q + 1)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le s₀.le).mpr
          (int.mono_set (Ioo_subset_Ioo_right (lt.le.trans t₁)))
      have i₂ : IntervalIntegrable (edge x r) volume ((1 / 5 : ℝ) ^ (q + 1)) ((1 / 5) ^ q) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le lt.le).mpr
          (int.mono_set (Ioo_subset_Ioo s₀.le t₁))
      have := intervalIntegral.integral_add_adjacent_intervals i₁ i₂
      rw [intervalIntegral.integral_of_le s₀.le, intervalIntegral.integral_of_le lt.le,
        intervalIntegral.integral_of_le t₀.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at this
      linarith
    rw [split]
    simp only [List.map_cons, List.sum_cons, panelsError, panelError, add_sub_add_comm]
    refine (abs_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add (k.trans (le_of_eq ?_)) rest
    rw [edgeMajorant_eq, s]; ring

/-- **The error in the angular variable.** -/
theorem angularSum_error (h : EdgeBound c) (hc : 0 ≤ c.edgeConst) (hρ : 1 < c.panelEllipse)
    (hρ' : 1 < c.fullEllipse) (hr : r ∈ Ioo (0 : ℝ) 1)
    (int : IntegrableOn (fun w => weighted x r w) (Ioo 0 1)) {s : ShapeRule}
    (hs : Allowed x s.panels) (rules : ∀ n ∈ s.orders, IsRule n (R.node n) (R.weight n) δ) :
    |angularSum R s x r - ratioIntegral x r| ≤
      edgeMajorant c x r 1 * panelsError c δ s.panels := by
  have int' := integrableOn_edge int
  have rules' : ∀ q ∈ s.panels,
      IsRule (panelOrder q) (R.node (panelOrder q)) (R.weight (panelOrder q)) δ := fun q hq =>
    rules _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq)))
  rw [integral_edge_eq, angularSum]
  rcases hs with hs | ⟨n, hn, hM, e⟩
  · have k := covers_error h hc hρ hr int' s.panels 0 hs rules'
    rwa [pow_zero] at k
  · rw [e] at rules' ⊢
    have k := apply_error (rules' _ List.mem_cons_self) (by simpa [panelOrder] using hn)
      (by norm_num : (-1 : ℝ) < 1) hρ' (edgeMajorant_nonneg hc x r 1) ((h x r hr).1 hM)
    have even : ∫ y in Ioo (-1 : ℝ) 1, edge x r |y| = 2 * ∫ y in Ioo (0 : ℝ) 1, edge x r y := by
      have k := integral_comp_abs (f := (Ioo (0 : ℝ) 1).indicator (edge x r))
      have sub : Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := by
        ext y; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; tauto
      rw [setIntegral_indicator measurableSet_Ioo, sub] at k
      rw [← k, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [indicator, mem_Ioo, abs_pos, abs_lt]
      by_cases h₀ : y = 0
      · subst h₀; simp [edge]
      · simp [h₀]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, panelsError,
      panelError, panelSum]
    rw [even] at k
    have o : panelOrder (Panel.full, n) = 2 * n := by simp [panelOrder]
    rw [o] at k
    rw [show R.apply (2 * n) (-1) 1 (fun y => edge x r |y|) / 2 - ∫ y in Ioo (0 : ℝ) 1, edge x r y =
      (R.apply (2 * n) (-1) 1 (fun y => edge x r |y|) - 2 * ∫ y in Ioo (0 : ℝ) 1, edge x r y) / 2 by
      ring, abs_div, abs_two, div_le_iff₀ two_pos]
    exact k.trans (le_of_eq (by ring))

/-! ### One scale -/

/-- The conditions on the rule at the scale `x`. -/
structure ShapeAllowed (x : ℝ) (s : ShapeRule) : Prop where
  /-- The order near `r = 0` is positive. -/
  core : 0 < s.core
  /-- The first interval of `r` ends before `1 / M`. -/
  cut : x ≤ s.cut
  /-- The logarithmic part is absent, or it is long enough. -/
  long : s.cut = 0 ∨ 0 ≤ x ∧ 6 ≤ s.cut ∧ 0 < s.long
  /-- The intervals of the angular variable. -/
  panels : Allowed x s.panels

/-- The parameter of the ellipse in `-log r`. -/
noncomputable def longEllipse (c : BoundData) (B : ℝ) : ℝ :=
  Real.exp (Real.arsinh (2 * c.longWidth / B))

/-- The error at one scale. -/
noncomputable def shapeError (c : BoundData) (δ x : ℝ) (s : ShapeRule) : ℝ :=
  Real.exp (-s.cut) * (c.coreConst * logGrowth x ^ 2 * ruleFactor c.coreEllipse s.core δ) +
    s.cut * (c.longConst * logGrowth x ^ 2 * Real.exp (-x) *
      ruleFactor (longEllipse c s.cut) s.long δ) +
    (1 + δ / 2) * (Real.exp (-s.cut) + s.cut * (Real.exp (-x) / 2)) *
      (c.edgeConst * logGrowth x ^ 2 * min 1 (Real.exp x) ^ 4 * panelsError c δ s.panels)

/-- The signs and sizes of the constants. -/
structure Proper (c : BoundData) : Prop where
  real : 0 ≤ c.realConst
  core : 0 ≤ c.coreConst
  long : 0 ≤ c.longConst
  edge : 0 ≤ c.edgeConst
  width : 0 < c.longWidth
  coreEllipse : 1 < c.coreEllipse
  fullEllipse : 1 < c.fullEllipse
  panelEllipse : 1 < c.panelEllipse

theorem panelsError_nonneg (hc : Proper c) (hδ : 0 ≤ δ) (l : List (Panel × ℕ)) :
    0 ≤ panelsError c δ l := by
  refine List.sum_nonneg fun e he => ?_
  obtain ⟨⟨p, n⟩, -, rfl⟩ := List.mem_map.mp he
  have h₁ := ruleFactor_nonneg hc.panelEllipse hδ n
  have h₂ := ruleFactor_nonneg hc.fullEllipse hδ (2 * n)
  cases p <;> simp only [panelError] <;> positivity

/-- **The error of the rule in the shapes at one scale.** -/
theorem shapeSum_error (b : AnalyticBounds c) (hc : Proper c) (m : WeightedMeasurable)
    {s : ShapeRule} (hs : ShapeAllowed x s)
    (rules : ∀ n ∈ s.orders, IsRule n (R.node n) (R.weight n) δ) :
    |shapeSum R s x - scaleIntegral x| ≤ shapeError c δ x s := by
  have core := rules s.core List.mem_cons_self
  have hδ := isRule_defect_nonneg core hs.core
  set a := Real.exp (-(s.cut : ℝ)) with ha
  have a₀ : 0 < a := Real.exp_pos _
  have a₁ : a ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  have aM : a * Real.exp x ≤ 1 := by
    rw [ha, ← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith [hs.cut])
  have M₀ := Real.exp_pos x
  have H₀ : 0 ≤ logGrowth x := by rw [logGrowth]; positivity
  have int := integrableOn_ratioIntegral b.real hc.real m x
  set E := c.edgeConst * logGrowth x ^ 2 * min 1 (Real.exp x) ^ 4 * panelsError c δ s.panels
    with hE
  have P₀ := panelsError_nonneg hc hδ s.panels
  have E₀ : 0 ≤ E := by have := hc.edge; positivity
  have ang {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : |angularSum R s x r - ratioIntegral x r| ≤
      1 / (1 + r ^ 2 * Real.exp (2 * x)) * E := by
    refine (angularSum_error b.edge hc.edge hc.panelEllipse hc.fullEllipse hr
      (integrableOn_weighted b.real hc.real m hr) hs.panels rules).trans (le_of_eq ?_)
    rw [edgeMajorant, hE]; ring
  -- the part near zero
  have k₁ := apply_error core hs.core a₀ hc.coreEllipse (mul_nonneg hc.core (sq_nonneg _))
    (b.core x a a₀ a₁ aM)
  have k₂ := apply_near core hs.core a₀ (f' := angularSum R s x) (f := ratioIntegral x) E₀
    fun r hr => (ang ⟨hr.1, hr.2.trans_le a₁⟩).trans (mul_le_of_le_one_left E₀ (by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_right (by positivity)))
  rw [sub_zero] at k₁ k₂
  have near : |R.apply s.core 0 a (angularSum R s x) - ∫ r in Ioo 0 a, ratioIntegral x r| ≤
      a * (c.coreConst * logGrowth x ^ 2 * ruleFactor c.coreEllipse s.core δ) +
        a * (1 + δ / 2) * E := by
    have := abs_sub_le (R.apply s.core 0 a (angularSum R s x))
      (R.apply s.core 0 a (ratioIntegral x)) (∫ r in Ioo 0 a, ratioIntegral x r)
    linarith
  rcases hs.long with h₀ | ⟨hx, h₆, hn⟩
  · have a_eq : a = 1 := by rw [ha, h₀]; simp
    have zero : R.apply s.long 0 s.cut
        (fun u => Real.exp (-u) * angularSum R s x (Real.exp (-u))) = 0 := by
      rw [RuleFamily.apply, h₀]; simp
    rw [a_eq] at near
    rw [shapeSum, zero, add_zero, shapeError, ← ha, a_eq, scaleIntegral, h₀]
    refine near.trans (le_of_eq ?_)
    push_cast; ring
  · have B₀ : (0 : ℝ) < s.cut := by positivity
    have long := rules s.long (List.mem_cons_of_mem _ List.mem_cons_self)
    have ρ : 1 < longEllipse c s.cut := by
      rw [longEllipse, Real.one_lt_exp_iff, Real.arsinh_pos_iff]
      have := hc.width
      positivity
    have l₁ := apply_error long hn B₀ ρ
      (mul_nonneg (mul_nonneg hc.long (sq_nonneg _)) (Real.exp_pos _).le)
      (b.long x s.cut hx (by exact_mod_cast h₆))
    have l₂ := apply_near long hn B₀
      (f' := fun u => Real.exp (-u) * angularSum R s x (Real.exp (-u)))
      (f := fun u => Real.exp (-u) * ratioIntegral x (Real.exp (-u)))
      (e := Real.exp (-x) / 2 * E) (by positivity) fun u hu => by
        have r₀ := Real.exp_pos (-u)
        have r₁ : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hu.1])
        rw [← mul_sub, abs_mul, abs_of_pos r₀]
        refine (mul_le_mul_of_nonneg_left (ang ⟨r₀, r₁⟩) r₀.le).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ E₀
        rw [mul_one_div, div_le_iff₀ (by positivity), Real.exp_neg x,
          show 2 * x = x + x by ring, Real.exp_add]
        generalize Real.exp (-u) = r at *
        have e : (Real.exp x)⁻¹ / 2 * (1 + r ^ 2 * (Real.exp x * Real.exp x)) - r =
            (Real.exp x)⁻¹ / 2 * (1 - r * Real.exp x) ^ 2 := by field_simp; ring
        have : 0 ≤ (Real.exp x)⁻¹ / 2 * (1 - r * Real.exp x) ^ 2 := by positivity
        linarith
    rw [sub_zero, ← integral_ratio_eq, ← ha] at l₁
    rw [sub_zero] at l₂
    have split : scaleIntegral x = (∫ r in Ioo 0 a, ratioIntegral x r) +
        ∫ r in Ioo a 1, ratioIntegral x r := by
      have i₁ : IntervalIntegrable (ratioIntegral x) volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le a₀.le).mpr
          (int.mono_set (Ioo_subset_Ioo_right a₁))
      have i₂ : IntervalIntegrable (ratioIntegral x) volume a 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le a₁).mpr
          (int.mono_set (Ioo_subset_Ioo_left a₀.le))
      have := intervalIntegral.integral_add_adjacent_intervals i₁ i₂
      rw [intervalIntegral.integral_of_le a₀.le, intervalIntegral.integral_of_le a₁,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at this
      rw [scaleIntegral, this]
    have far := abs_sub_le
      (R.apply s.long 0 s.cut fun u => Real.exp (-u) * angularSum R s x (Real.exp (-u)))
      (R.apply s.long 0 s.cut fun u => Real.exp (-u) * ratioIntegral x (Real.exp (-u)))
      (∫ r in Ioo a 1, ratioIntegral x r)
    rw [shapeSum, split, shapeError, ← ha, ← hE, add_sub_add_comm]
    refine (abs_add_le _ _).trans ?_
    linarith

end QED.FourLoop.SetFourA.Num.Budget

end
