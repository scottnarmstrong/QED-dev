/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeClasses
public import QED.FourLoop.SetOneC.BridgeTriangle
public import QED.FourLoop.SetOneC.UnitBound

/-!
# The two-loop density as an integral over the squared Euclidean photon momentum

`loopDensity s L` is the density in the squared photon momentum `L` of the two classes of the
two-loop polarization at the squared external momentum `s`, an integral of elementary functions
over the weights of the electron lines. `massDensity L` is the one of the on-shell mass
counterterm. The main result is

`unitDensity s u = ∫ (loopDensity s L - loopDensity 0 L - massDensity L * ksDm s / 2) / (L + u)²`

over `L > 0` (`unitDensity_stieltjes`).
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS
open QED.Integration.Feynman (simplexSet simplexPoint isCompact_simplexSet
  measurableSet_simplexSet)
open QED.Integration.ChengWu (openSimplex)

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-! ### Measurability -/

theorem measurable_root {P : Type*} [MeasurableSpace P] {N G Y L : P → ℝ} (hN : Measurable N)
    (hG : Measurable G) (hY : Measurable Y) (hL : Measurable L) :
    Measurable fun p => root (N p) (G p) (Y p) (L p) := by
  unfold root gap
  fun_prop

theorem measurable_gap {P : Type*} [MeasurableSpace P] {N G Y L : P → ℝ} (hN : Measurable N)
    (hG : Measurable G) (hY : Measurable Y) (hL : Measurable L) :
    Measurable fun p => gap (N p) (G p) (Y p) (L p) := by
  unfold gap
  fun_prop

/-- The density in `L` of the self-energy class at fixed weights. -/
def densA (s L : ℝ) (p : ℝ × ℝ) : ℝ := poleA s p L + primA p (rootA s p L)

/-- The density in `L` of the vertex class at fixed weights. -/
def densB (s L : ℝ) (z : Weights) : ℝ := poleB s z L + primB z (rootB s z L)

theorem measurable_densA (s : ℝ) : Measurable fun z : ℝ × (ℝ × ℝ) => densA s z.1 z.2 := by
  have h1 : Measurable fun z : ℝ × (ℝ × ℝ) => rootA s z.2 z.1 := by
    unfold rootA coefN
    exact measurable_root (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h2 : Measurable fun z : ℝ × (ℝ × ℝ) => gapA s z.2 z.1 := by
    unfold gapA coefN
    exact measurable_gap (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  unfold densA poleA numerA primA
  fun_prop

theorem measurable_densB (s : ℝ) : Measurable fun z : ℝ × Weights => densB s z.1 z.2 := by
  have h0 : Measurable dB := by unfold dB; fun_prop
  have h0' : Measurable crossB := by unfold crossB; fun_prop
  have h1 : Measurable fun z : ℝ × Weights => rootB s z.2 z.1 := by
    unfold rootB coefN
    exact measurable_root (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h2 : Measurable fun z : ℝ × Weights => gapB s z.2 z.1 := by
    unfold gapB coefN
    exact measurable_gap (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  unfold densB poleB numerB primB
  fun_prop

theorem measurable_classA (s u : ℝ) :
    Measurable fun z : ℝ × (ℝ × ℝ) => classA s u z.2 z.1 := by
  simp only [classA, ksDGA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  fun_prop

theorem measurable_classB (s u : ℝ) : Measurable fun z : ℝ × Weights => classB s u z.2 z.1 := by
  simp only [classB, ksDGB, ksDDB, ksNEB, ksNeB, ksNh00, ksNh01, ksNh11, ksNSigB0, ksNSigB1,
    ksUPtB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  fun_prop

/-! ### The measures -/

theorem measurableSet_domB : MeasurableSet domB := measurableSet_Ioo.prod measurableSet_tri

theorem domB_eq : (volume.restrict domB : Measure Weights) =
    (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict ksUTri) := by
  rw [Measure.prod_restrict]
  rfl

theorem integrable_weightA (C : ℝ) :
    Integrable (fun p : ℝ × ℝ => 2 * C / √(p.1 * (1 - p.1))) (volume.restrict ksUTri) := by
  have hm : Measurable fun a : ℝ => |2 * C| * ends a := by unfold ends; fun_prop
  refine integrableOn_tri (w := fun a => |2 * C| * ends a)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_ (fun p hp => ?_) hm
  · refine (integrableOn_ends.const_mul |2 * C|).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    have h : 0 ≤ |2 * C| * ends a := mul_nonneg (abs_nonneg _) (by unfold ends; positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h, abs_of_nonneg (by linarith [ha.2])]
    exact mul_le_of_le_one_left h (by linarith [ha.1])
  · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ends, div_eq_mul_inv]

theorem integrable_weightB (C : ℝ) :
    Integrable (fun z : Weights => 2 * (C / (1 - z.2.1)) / √(z.2.1 * (1 - z.2.1)))
      (volume.restrict domB) := by
  have hm : Measurable fun a : ℝ => |2 * C| / (1 - a) * ends a := by unfold ends; fun_prop
  have h : IntegrableOn (fun p : ℝ × ℝ => 2 * (C / (1 - p.1)) / √(p.1 * (1 - p.1))) ksUTri := by
    refine integrableOn_tri (w := fun a => |2 * C| / (1 - a) * ends a)
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_ (fun p hp => ?_) hm
    · refine IntegrableOn.congr_fun (f := fun a => |2 * C| * ends a)
        (integrableOn_ends.const_mul |2 * C|) (fun a ha => ?_) measurableSet_Ioo
      have h1 : 1 - a ≠ 0 := by linarith [ha.2]
      simp only
      field_simp
    · obtain ⟨h1, h2, h3⟩ := hp
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ends, div_eq_mul_inv, ← mul_div_assoc,
        abs_div, abs_of_pos (by linarith : 0 < 1 - p.1)]
  rw [domB_eq]
  exact h.integrable.comp_snd _

/-! ### The classes -/

section Class

variable {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u)
include hs hu

/-- The self-energy class: integrability in all variables, and the exchange. -/
theorem exchangeA :
    Integrable (fun z : ℝ × (ℝ × ℝ) => classA s u z.2 z.1)
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict ksUTri)) ∧
    Integrable (fun z : ℝ × (ℝ × ℝ) => densA s z.1 z.2 / (z.1 + u) ^ 2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict ksUTri)) ∧
    ∫ z : ℝ × (ℝ × ℝ), classA s u z.2 z.1 ∂((volume.restrict (Ioo 0 1)).prod
        (volume.restrict ksUTri)) =
      ∫ L in Ioi (0 : ℝ), (∫ p in ksUTri, densA s L p) / (L + u) ^ 2 :=
  exchange (a := fun p : ℝ × ℝ => p.1) (N := fun p => coefN p.2 s)
    (Y := fun p => s * (p.1 * p.2) ^ 2) (k := fun p => poleA s p) (f := slopeA) (V := primA)
    (C := fun _ => 16 * (7 + s)) (g := fun p => classA s u p) hu
    ((ae_restrict_mem measurableSet_tri).mono fun _ hp => nodeA hs hu hp)
    (integrable_weightA _) (measurable_classA s u).aestronglyMeasurable
    (measurable_densA s).aestronglyMeasurable

/-- The vertex class: integrability in all variables, and the exchange. -/
theorem exchangeB :
    Integrable (fun z : ℝ × Weights => classB s u z.2 z.1)
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict domB)) ∧
    Integrable (fun z : ℝ × Weights => densB s z.1 z.2 / (z.1 + u) ^ 2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict domB)) ∧
    ∫ z : ℝ × Weights, classB s u z.2 z.1 ∂((volume.restrict (Ioo 0 1)).prod
        (volume.restrict domB)) =
      ∫ L in Ioi (0 : ℝ), (∫ z in domB, densB s L z) / (L + u) ^ 2 :=
  exchange (a := fun z : Weights => z.2.1) (N := fun z => coefN (dB z) s)
    (Y := fun z => s * crossB z ^ 2) (k := fun z => poleB s z)
    (f := fun z y => z.2.1 * slopeB z.2.1 (dB z) (crossB z * y) y) (V := primB)
    (C := fun z => 80 / (1 - z.2.1)) (g := fun z => classB s u z) hu
    ((ae_restrict_mem measurableSet_domB).mono fun _ hz => nodeB hs hu hz)
    (integrable_weightB _) (measurable_classB s u).aestronglyMeasurable
    (measurable_densB s).aestronglyMeasurable

omit hs hu in
theorem gaugeA {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x⁻¹ * ∫ y in simplexSet 2, ksDGA 1 u x s (simplexPoint y) = ∫ p in ksUTri, classA s u p x := by
  rw [gauge_integral hx homogeneous_ksDGA, ← integral_const_mul]
  rfl

theorem unitNestA_stieltjes : unitNestA s u =
    (∫ L in Ioi (0 : ℝ), (∫ p in ksUTri, densA s L p) / (L + u) ^ 2) -
      ∫ L in Ioi (0 : ℝ), (∫ p in ksUTri, densA 0 L p) / (L + u) ^ 2 := by
  obtain ⟨i1, -, e1⟩ := exchangeA hs hu
  obtain ⟨i0, -, e0⟩ := exchangeA le_rfl hu
  rw [← e1, ← e0, integral_prod _ i1, integral_prod _ i0,
    ← integral_sub i1.integral_prod_left i0.integral_prod_left, unitNestA]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h1 : -(4 * (1 : ℝ) ^ 2) < s := by linarith
  have h0 : -(4 * (1 : ℝ) ^ 2) < 0 := by norm_num
  simp only
  rw [integral_sub (ksD_integrableOn_ksDGA one_pos h1 hx hu)
    (ksD_integrableOn_ksDGA one_pos h0 hx hu), mul_sub, gaugeA hx, gaugeA hx]

theorem unitNestB_stieltjes : unitNestB s u =
    (∫ L in Ioi (0 : ℝ), (∫ z in domB, densB s L z) / (L + u) ^ 2) -
      ∫ L in Ioi (0 : ℝ), (∫ z in domB, densB 0 L z) / (L + u) ^ 2 := by
  have h1 : -(4 * (1 : ℝ) ^ 2) < s := by linarith
  have h0 : -(4 * (1 : ℝ) ^ 2) < 0 := by norm_num
  have e : unitNestB s u = ∫ q in simplexSet 2, (fun x : Fin 3 → ℝ => (1 - x 2)⁻¹ *
      ((∫ y in simplexSet 2, ksDGB 1 u x s (simplexPoint y)) -
        ∫ y in simplexSet 2, ksDGB 1 u x 0 (simplexPoint y))) (simplexPoint q) := by
    refine setIntegral_congr_ae (measurableSet_simplexSet 2) ?_
    have h := QED.Integration.ChengWu.simplexSet_ae_eq_openSimplex (⟨0, two_pos⟩ : Fin 2)
    filter_upwards [h.mem_iff] with q hq hqs
    have hq' : q ∈ openSimplex 2 := hq.mp hqs
    have a1 := ksD_ksDGB_aux one_pos h1 hq' hu
    have a0 := ksD_ksDGB_aux one_pos h0 hq' hu
    rw [integral_sub (a1.1.integrableOn_compact (isCompact_simplexSet 2))
      (a0.1.integrableOn_compact (isCompact_simplexSet 2))]
  -- the order of the three integrals
  have assoc : ∀ {t : ℝ}, 0 ≤ t →
      Integrable (fun q : (ℝ × ℝ) => ∫ p in ksUTri, classB t u (q.2, p) q.1)
        (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) ∧
      ∫ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, (∫ p in ksUTri, classB t u (q.2, p) q.1) =
        ∫ L in Ioi (0 : ℝ), (∫ z in domB, densB t L z) / (L + u) ^ 2 := by
    intro t ht
    obtain ⟨i, -, e⟩ := exchangeB ht hu
    rw [domB_eq] at i e
    have mp := (measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict ksUTri))
    have i' := (mp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).2 i
    have e' := mp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding
      (fun z : ℝ × Weights => classB t u z.2 z.1)
    have em : (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) : Measure (ℝ × ℝ)) =
        (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
      rw [Measure.prod_restrict]
      rfl
    rw [em]
    refine ⟨i'.integral_prod_left, ?_⟩
    rw [domB_eq, ← e, ← e']
    exact (integral_prod _ i').symm
  obtain ⟨i1, e1⟩ := assoc hs
  obtain ⟨i0, e0⟩ := assoc le_rfl
  rw [e]
  refine (ksU_integral_simplex_eq (fun x : Fin 3 → ℝ => (1 - x 2)⁻¹ *
    ((∫ y in simplexSet 2, ksDGB 1 u x s (simplexPoint y)) -
        ∫ y in simplexSet 2, ksDGB 1 u x 0 (simplexPoint y)))).trans ?_
  rw [← e1, ← e0, ← integral_sub i1 i0]
  refine setIntegral_congr_fun ksU_measurableSet_square fun p hp => ?_
  rw [ksU_ksUPtB_two, ← mul_assoc, mul_inv_cancel₀ hp.1.1.ne', one_mul,
    gauge_integral hp.1 (homogeneous_ksDGB hs _), gauge_integral hp.1 (homogeneous_ksDGB le_rfl _)]
  rfl

end Class

/-! ### The mass counterterm -/

theorem integral_inv_sq {c u : ℝ} (h : 0 < c + u) :
    IntegrableOn (fun L : ℝ => ((L + u) ^ 2)⁻¹) (Ioi c) ∧
      ∫ L in Ioi c, ((L + u) ^ 2)⁻¹ = (c + u)⁻¹ := by
  have pos : ∀ L ∈ Ici c, 0 < L + u := fun L hL => by
    have : c ≤ L := hL
    linarith
  have d : ∀ L ∈ Ici c, HasDerivAt (fun L : ℝ => -(L + u)⁻¹) (((L + u) ^ 2)⁻¹) L := fun L hL => by
    have h1 : HasDerivAt (fun L : ℝ => L + u) 1 L := (hasDerivAt_id L).add_const u
    refine (h1.fun_inv (pos L hL).ne').fun_neg.congr_deriv ?_
    rw [neg_div, neg_neg, one_div]
  have t : Filter.Tendsto (fun L : ℝ => -(L + u)⁻¹) Filter.atTop (nhds 0) := by
    simpa using (Filter.tendsto_atTop_add_const_right Filter.atTop u
      Filter.tendsto_id).inv_tendsto_atTop.neg
  have i := integrableOn_Ioi_deriv_of_nonneg' d (fun L _ => by positivity) t
  refine ⟨i, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' d i t]
  ring

/-- The positive root of `x² = L (1 - x)`. -/
def massRoot (L : ℝ) : ℝ := 2 * L / (L + √(L ^ 2 + 4 * L))

/-- The density in the squared photon momentum of the on-shell mass counterterm. -/
def massDensity (L : ℝ) : ℝ := massRoot L + massRoot L ^ 2 / 2

theorem massRoot_eq {L : ℝ} (hL : 0 < L) : massRoot L ^ 2 = L * (1 - massRoot L) := by
  have h1 := Real.sq_sqrt (show 0 ≤ L ^ 2 + 4 * L by positivity)
  have h2 := Real.sqrt_nonneg (L ^ 2 + 4 * L)
  unfold massRoot
  generalize √(L ^ 2 + 4 * L) = g at h1 h2 ⊢
  have h3 : L + g ≠ 0 := by positivity
  field_simp
  linear_combination -h1

theorem massRoot_mem {L : ℝ} (hL : 0 < L) : massRoot L ∈ Ioo (0 : ℝ) 1 := by
  have h1 := massRoot_eq hL
  have h2 : 0 < massRoot L := by unfold massRoot; positivity
  refine ⟨h2, ?_⟩
  by_contra h
  nlinarith [mul_nonneg hL.le (sub_nonneg.2 (not_lt.1 h))]

theorem lt_massRoot_iff {x L : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hL : 0 < L) :
    x ^ 2 / (1 - x) < L ↔ x < massRoot L := by
  have h1 := massRoot_eq hL
  obtain ⟨h2, h3⟩ := massRoot_mem hL
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  rw [div_lt_iff₀ hx1]
  have e : x ^ 2 - L * (1 - x) = (x - massRoot L) * (x + massRoot L + L) := by
    linear_combination h1
  have h4 : 0 < x + massRoot L + L := by linarith [hx.1]
  constructor
  · intro h
    by_contra h'
    have := mul_nonneg (sub_nonneg.2 (not_lt.1 h')) h4.le
    linarith
  · intro h
    have := mul_neg_of_neg_of_pos (sub_neg.2 h) h4
    linarith

theorem massDensity_nonneg {L : ℝ} (hL : 0 < L) : 0 ≤ massDensity L := by
  have := (massRoot_mem hL).1
  unfold massDensity
  positivity

/-- **The mass counterterm as an integral over the squared photon momentum.** -/
theorem massShare_stieltjes {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun L => massDensity L / (L + u) ^ 2) (Ioi 0) ∧
      massShare u = ∫ L in Ioi (0 : ℝ), massDensity L / (L + u) ^ 2 := by
  set S : Set (ℝ × ℝ) := {z | z.1 ^ 2 / (1 - z.1) < z.2} with hS
  have mS : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  set G : ℝ × ℝ → ℝ := S.indicator fun z => (1 + z.1) * ((z.2 + u) ^ 2)⁻¹ with hG
  have mG : Measurable G := Measurable.indicator (by fun_prop) mS
  -- the slices at fixed `x`
  have sl : ∀ x ∈ Ioo (0 : ℝ) 1, (fun L => G (x, L)) =
      (Ioi (x ^ 2 / (1 - x))).indicator fun L => (1 + x) * ((L + u) ^ 2)⁻¹ := fun x _ => by
    funext L
    rfl
  have c0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ x ^ 2 / (1 - x) := fun x hx =>
    div_nonneg (sq_nonneg _) (by linarith [hx.2])
  have val : ∀ x ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun L => G (x, L)) (Ioi 0) ∧
      ∫ L in Ioi (0 : ℝ), G (x, L) = (1 - x ^ 2) / (x ^ 2 + (1 - x) * u) := fun x hx => by
    have h0 := c0 x hx
    have h1 : 0 < x ^ 2 / (1 - x) + u := by linarith
    obtain ⟨i, e⟩ := integral_inv_sq h1
    have hsub : Ioi (x ^ 2 / (1 - x)) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi h0
    rw [sl x hx]
    refine ⟨((integrable_indicator_iff measurableSet_Ioi).2 (i.const_mul (1 + x))).integrableOn, ?_⟩
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right hsub,
      integral_const_mul, e]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2]
    have h3 : x ^ 2 + (1 - x) * u ≠ 0 := by
      have := mul_pos (show 0 < 1 - x by linarith [hx.2]) hu
      positivity
    have h4 : x ^ 2 / (1 - x) + u = (x ^ 2 + (1 - x) * u) / (1 - x) := by field_simp
    rw [h4, inv_div]
    ring
  have nn : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ L, 0 ≤ G (x, L) := fun x hx L => by
    have : 0 ≤ 1 + x := by linarith [hx.1]
    rw [hG, indicator_apply]
    split_ifs
    · positivity
    · exact le_rfl
  have cont : ContinuousOn (fun x : ℝ => (1 - x ^ 2) / (x ^ 2 + (1 - x) * u)) (Icc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have h1 := mul_nonneg (sub_nonneg.2 hx.2) hu.le
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst h
      simpa using hu.ne'
    · positivity
  have iG : Integrable G ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff mG.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (val x hx).1
    · refine IntegrableOn.congr_fun ((cont.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self) (fun x hx => ?_) measurableSet_Ioo
      simp only [Real.norm_eq_abs, abs_of_nonneg (nn x hx _)]
      exact (val x hx).2.symm
  -- the slices at fixed `L`
  have sl' : ∀ L ∈ Ioi (0 : ℝ), ∫ x in Ioo (0 : ℝ) 1, G (x, L) =
      massDensity L / (L + u) ^ 2 := fun L hL => by
    obtain ⟨m0, m1⟩ := massRoot_mem hL
    have e : ∫ x in Ioo (0 : ℝ) 1, G (x, L) =
        ∫ x in Ioo (0 : ℝ) 1, (Ioo 0 (massRoot L)).indicator
          (fun x => (1 + x) * ((L + u) ^ 2)⁻¹) x := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [hG, indicator_apply, indicator_apply]
      refine if_congr ?_ rfl rfl
      exact (lt_massRoot_iff hx hL).trans ⟨fun h => ⟨hx.1, h⟩, fun h => h.2⟩
    rw [e, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right
      (Ioo_subset_Ioo_right m1.le), integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le m0.le, intervalIntegral.integral_add
        (by simp) (by simp)]
    simp [massDensity]
    ring
  refine ⟨IntegrableOn.congr_fun (f := fun L => ∫ x in Ioo (0 : ℝ) 1, G (x, L))
    iG.integral_prod_right sl' measurableSet_Ioi, ?_⟩
  calc massShare u = ∫ x in Ioo (0 : ℝ) 1, (1 - x ^ 2) / (x ^ 2 + (1 - x) * u) := by
        rw [massShare, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ = ∫ x in Ioo (0 : ℝ) 1, ∫ L in Ioi (0 : ℝ), G (x, L) :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx => (val x hx).2.symm
    _ = ∫ L in Ioi (0 : ℝ), ∫ x in Ioo (0 : ℝ) 1, G (x, L) := integral_integral_swap iG
    _ = _ := setIntegral_congr_fun measurableSet_Ioi sl'

/-! ### The density -/

/-- **The density of the two classes in the squared photon momentum.** -/
def loopDensity (s L : ℝ) : ℝ :=
  (∫ p in ksUTri, densA s L p) / 8 + (∫ z in domB, densB s L z) / 16

/-- **The density in the squared photon momentum** of `unitDensity`. -/
def eucDensity (s L : ℝ) : ℝ :=
  loopDensity s L - loopDensity 0 L - massDensity L * ksDm s / 2

/-- **The two-loop density as an integral over the squared Euclidean photon momentum.** -/
theorem unitDensity_stieltjes {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    IntegrableOn (fun L => eucDensity s L / (L + u) ^ 2) (Ioi 0) ∧
      unitDensity s u = ∫ L in Ioi (0 : ℝ), eucDensity s L / (L + u) ^ 2 := by
  have iA : ∀ {t : ℝ}, 0 ≤ t →
      IntegrableOn (fun L => (∫ p in ksUTri, densA t L p) / (L + u) ^ 2) (Ioi 0) := fun ht => by
    simpa only [integral_div, IntegrableOn] using (exchangeA ht hu).2.1.integral_prod_left
  have iB : ∀ {t : ℝ}, 0 ≤ t →
      IntegrableOn (fun L => (∫ z in domB, densB t L z) / (L + u) ^ 2) (Ioi 0) := fun ht => by
    simpa only [integral_div, IntegrableOn] using (exchangeB ht hu).2.1.integral_prod_left
  obtain ⟨im, em⟩ := massShare_stieltjes hu
  have a1 := iA hs
  have a0 := iA le_rfl
  have b1 := iB hs
  have b0 := iB le_rfl
  have j1 := (a1.sub a0).const_mul (1 / 8)
  have j2 := (b1.sub b0).const_mul (1 / 16)
  have j3 := im.const_mul (ksDm s / 2)
  have e : ∀ L, eucDensity s L / (L + u) ^ 2 =
      1 / 8 * ((∫ p in ksUTri, densA s L p) / (L + u) ^ 2 -
        (∫ p in ksUTri, densA 0 L p) / (L + u) ^ 2) +
      1 / 16 * ((∫ z in domB, densB s L z) / (L + u) ^ 2 -
        (∫ z in domB, densB 0 L z) / (L + u) ^ 2) -
      ksDm s / 2 * (massDensity L / (L + u) ^ 2) := fun L => by
    unfold eucDensity loopDensity
    ring
  simp only [e]
  refine ⟨(j1.add j2).sub j3, ?_⟩
  have h := integral_sub (j1.add j2) j3
  have h' := integral_add j1 j2
  simp only [Pi.add_apply, Pi.sub_apply] at h h'
  rw [h, h', integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub a1 a0, integral_sub b1 b0, ← em, ← unitNestA_stieltjes hs hu,
    ← unitNestB_stieltjes hs hu, unitDensity, unitClasses]
  ring

end

end QED.FourLoop.DressedLoop.Bridge

end
