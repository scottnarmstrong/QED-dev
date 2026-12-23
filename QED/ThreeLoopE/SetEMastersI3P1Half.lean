/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3P1Push
public import QED.ThreeLoopD.SetDMastersI3FAnalytic

/-!
# Lower integrals over the parameter domain of the dotted I₃ integral

The reflection `(s, u, v) ↦ (1 - s, v, u)` folds the domain onto `v < u`. With `v = u w` the
factorizing change of variables (`QED.ThreeLoopE.i3p1_lintegral_push`) then applies to every
symmetric function that depends on `(s, w, t)` through the two invariants.
-/

public section

open Real Set MeasureTheory QED.ThreeLoopD
open scoped ENNReal

namespace QED.ThreeLoopE

/-- A symmetric function on the unit square integrates to twice its integral over `v < u`. -/
private theorem lintegral_square {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h)
    (hs : ∀ u v, h (v, u) = h (u, v)) :
    ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) 1, h (u, v) =
      2 * ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal u * h (u, u * w) := by
  have hlow : ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo 0 u, h (u, v) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal u * h (u, u * w) :=
    setLIntegral_congr_fun measurableSet_Ioo fun u hu =>
      i3V_lintegral_scale hu.1 fun v => h (u, v)
  have hup : ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo u 1, h (u, v) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo 0 u, h (u, v) := by
    rw [i3p1_swap (D := fun v => Ioo 0 v) hh measurableSet_Ioo measurableSet_Ioo
      (by measurability) (fun u v => by
        simp only [mem_Ioo]
        constructor
        · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨a.trans c, d⟩, a, c⟩
        · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨c, d.trans b⟩, d, b⟩)]
    simp only [hs]
  have hsplit : ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) 1, h (u, v) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ((∫⁻ v in Ioo 0 u, h (u, v)) + ∫⁻ v in Ioo u 1, h (u, v)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    simp only
    rw [← lintegral_union measurableSet_Ioo (by
      rw [disjoint_left]; intro v h1 h2; exact lt_asymm h1.2 h2.1)]
    refine setLIntegral_congr ?_
    have : Ioo (0 : ℝ) 1 =ᵐ[volume] (Ioo 0 1 \ {u} : Set ℝ) :=
      (diff_null_ae_eq_self (by simp)).symm
    refine this.trans (Filter.EventuallyEq.of_eq ?_)
    ext v
    simp only [mem_diff, mem_Ioo, mem_singleton_iff, mem_union]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      rcases lt_or_gt_of_ne c with h | h
      · exact Or.inl ⟨a, h⟩
      · exact Or.inr ⟨h, b⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨⟨a, b.trans hu.2⟩, b.ne⟩
      · exact ⟨⟨hu.1.trans a, b⟩, a.ne'⟩
  have hm : Measurable fun u => ∫⁻ v in Ioo 0 u, h (u, v) := by
    have hT : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := by measurability
    have := (hh.indicator hT).lintegral_prod_right' (ν := volume)
    refine this.congr_fun ?_ |> fun h => h
    funext u
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl
  rw [hsplit, lintegral_add_left hm, hup, hlow, two_mul]

/-- Reflection of a lower integral over the unit interval. -/
private theorem lintegral_reflect (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo (0 : ℝ) 1, g (1 - s) = ∫⁻ s in Ioo (0 : ℝ) 1, g s := by
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => 1 - s) (-1) (Ioo 0 1) s :=
    fun s _ => ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd
    (fun a _ b _ h => by simpa using h) g
  have him : (fun s : ℝ => 1 - s) '' Ioo 0 1 = Ioo 0 1 := by simp
  rw [him] at h
  rw [h]
  simp

/-- Folding and scaling of the parameter domain. -/
theorem i3p1_lintegral_fold {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f)
    (hs : ∀ x s u v t, f (x, 1 - s, v, u, t) = f (x, s, u, v, t)) :
    ∫⁻ z in i3FDom, f z = 2 * ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1,
      ∫⁻ w in Ioo (0 : ℝ) 1, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo (0 : ℝ) 1,
        ENNReal.ofReal u * f (x, s, u, u * w, t) := by
  have hflat : ∫⁻ z in i3FDom, f z = ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1,
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ t in Ioi (0 : ℝ), f (x, s, u, v, t) := by
    unfold i3FDom
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hf.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun s => ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun u => ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ (by fun_prop)]
  rw [hflat, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun x => ?_
  set h : ℝ × ℝ → ℝ≥0∞ := fun p => ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo (0 : ℝ) 1,
    f (x, s, p.1, p.2, t) with hh
  have h1 : Measurable fun q : (ℝ × ℝ) × ℝ => ∫⁻ s in Ioo (0 : ℝ) 1,
      f (x, s, q.1.1, q.1.2, q.2) :=
    i3V_meas_lint (f := fun q : ((ℝ × ℝ) × ℝ) × ℝ => f (x, q.2, q.1.1.1, q.1.1.2, q.1.2))
      (by fun_prop)
  have hm : Measurable h := i3V_meas_lint h1
  have hsym : ∀ u v, h (v, u) = h (u, v) := fun u v => by
    refine lintegral_congr fun t => ?_
    simp only
    rw [← lintegral_reflect]
    simp only [hs]
  have hre : ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) 1,
      ∫⁻ t in Ioi (0 : ℝ), f (x, s, u, v, t) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) 1, h (u, v) := by
    rw [i3V_swap (f := fun p : ℝ × ℝ => ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ t in Ioi (0 : ℝ),
      f (x, p.1, p.2, v, t))]
    · refine lintegral_congr fun u => ?_
      rw [i3V_swap (f := fun p : ℝ × ℝ => ∫⁻ t in Ioi (0 : ℝ), f (x, p.1, u, p.2, t))
        (i3V_meas_lint (f := fun q : (ℝ × ℝ) × ℝ => f (x, q.1.1, u, q.1.2, q.2)) (by fun_prop))]
      refine lintegral_congr fun v => ?_
      exact i3V_swap (f := fun p : ℝ × ℝ => f (x, p.1, u, v, p.2)) (by fun_prop)
    · refine i3V_meas_lint (f := fun q : (ℝ × ℝ) × ℝ => ∫⁻ t in Ioi (0 : ℝ),
        f (x, q.1.1, q.1.2, q.2, t)) ?_
      exact i3V_meas_lint (f := fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        f (x, q.1.1.1, q.1.1.2, q.1.2, q.2)) (by fun_prop)
  rw [hre, lintegral_square hm hsym]
  congr 1
  refine lintegral_congr fun u => lintegral_congr fun w => ?_
  simp only [hh]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Factorization of the denominator on the half domain. -/
theorem i3p1_poly_eq {x s u w t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    i3FPoly x s u (u * w) t =
      s * (1 - s) * t * (1 + t) * (1 + x * (1 - x) * (u ^ 2 * i3p1Qs s w t)) := by
  have h0 := hs.1
  have h1 : 0 < 1 - s := sub_pos.2 hs.2
  unfold i3FPoly i3p1Qs
  field_simp
  ring

/-- The change of variables for functions of the bubble parameters and the two invariants. -/
theorem i3p1_lintegral_dom {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f)
    (hs : ∀ x s u v t, f (x, 1 - s, v, u, t) = f (x, s, u, v, t))
    {K : ℝ → ℝ → ℝ × ℝ → ℝ≥0∞} (hK : ∀ x u, Measurable (K x u))
    (hfK : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioi (0 : ℝ),
      ∀ s ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal u * f (x, s, u, u * w, t) =
        ENNReal.ofReal (i3p1D s t) * K x u (i3p1Qs s w t, i3p1Us s t)) :
    ∫⁻ z in i3FDom, f z = 2 * ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1,
      ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - z ^ 2) / z ^ 2) *
        ∫⁻ a in Ioo 0 ((1 - z) / z), ENNReal.ofReal (i3p1W (i3p1Q z) a) *
          ∫⁻ r in Ioo (0 : ℝ) 1, K x u (i3p1Q z, i3p1V (i3p1Q z) a r) := by
  rw [i3p1_lintegral_fold hf hs]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  simp only
  rw [← i3p1_lintegral_push (hK x u)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  exact setLIntegral_congr_fun measurableSet_Ioo fun s hs => hfK x hx u hu w hw t ht s hs

end QED.ThreeLoopE
