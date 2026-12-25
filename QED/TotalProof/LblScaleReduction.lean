/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblScale
public import QED.TotalProof.LblTriBasic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The leading constant as an integral over the shapes of the momentum triangle

`leadReduction`: from the absolute integrability of the twelve terms in the five variables
`(Q₁, Q₂, t), (x, y)` (`LeadAbs`) and the integral over the scale (`leadScale`),
`lblLead = 1 / (48 π) ∫ shapeInt`, with an absolutely convergent integral. The substitution is
`(Q₁, Q₂) = (r q, r)`, whose Jacobian is `r`.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-- Absolute integrability in the five variables, for each of the twelve terms. -/
def LeadAbs : Prop := ∀ i : Fin 12, IntegrableOn
  (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => weight p.1.1 p.1.2.1 p.1.2.2 *
    leadKernel p.1.1 p.1.2.1 p.1.2.2 i *
    loopInt (p.1.1 ^ 2) (p.1.2.1 ^ 2) (thirdSq p.1.1 p.1.2.1 p.1.2.2) p.2.1 p.2.2 i)
  (domain ×ˢ tri)

/-- Reduction to the integral over the shapes. -/
def LeadReduction : Prop := IntegrableOn shapeInt shapeDomain ∧
  lblLead = 1 / (48 * Real.pi) * ∫ p in shapeDomain, shapeInt p

/-! ### The substitution -/

/-- Lebesgue measure on the half line. -/
private noncomputable abbrev hl : Measure ℝ := volume.restrict (Ioi 0)
private noncomputable abbrev cosM : Measure ℝ := volume.restrict (Ioo (-1) 1)
private noncomputable abbrev triM : Measure (ℝ × ℝ) := volume.restrict tri

private theorem lintegral_scale {r : ℝ} (hr : 0 < r) {g : ℝ → ENNReal} (hg : Measurable g) :
    ENNReal.ofReal r * ∫⁻ q, g (r * q) ∂hl = ∫⁻ q, g q ∂hl := by
  have hm : Measurable (fun q : ℝ => r * q) := measurable_const_mul r
  have hi := hg.indicator (measurableSet_Ioi (a := (0 : ℝ)))
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  conv_rhs => rw [← Real.smul_map_volume_mul_left hr.ne']
  rw [lintegral_smul_measure, lintegral_map hi hm, abs_of_pos hr, smul_eq_mul]
  congr 1
  refine lintegral_congr fun q => ?_
  by_cases hq : 0 < q
  · rw [indicator_of_mem (mem_Ioi.mpr hq), indicator_of_mem (mem_Ioi.mpr (mul_pos hr hq))]
  · rw [indicator_of_notMem (by simpa using hq), indicator_of_notMem]
    simpa using mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp hq)

private theorem map_scale {Z : Type*} [MeasurableSpace Z] (ζ : Measure Z) [SFinite ζ] :
    Measure.map (fun p : (ℝ × Z) × ℝ => ((p.2 * p.1.1, p.1.2), p.2))
      (((hl.prod ζ).prod hl).withDensity fun p => ENNReal.ofReal p.2) = (hl.prod ζ).prod hl := by
  have hm : Measurable (fun p : (ℝ × Z) × ℝ => ((p.2 * p.1.1, p.1.2), p.2)) := by fun_prop
  have hd : Measurable (fun p : (ℝ × Z) × ℝ => ENNReal.ofReal p.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hm]
  change ∫⁻ a, (f ∘ fun p : (ℝ × Z) × ℝ => ((p.2 * p.1.1, p.1.2), p.2)) a ∂_ = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hd (hf.comp hm),
    lintegral_prod_symm' _ (hd.mul (hf.comp hm)), lintegral_prod_symm' _ hf]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hfr : Measurable fun q : ℝ × Z => f (q, r) := hf.comp (by fun_prop)
  have hfr' : Measurable fun q : ℝ × Z => f ((r * q.1, q.2), r) := hf.comp (by fun_prop)
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [lintegral_const_mul _ hfr', lintegral_prod_symm' _ hfr, lintegral_prod_symm' _ hfr',
    ← lintegral_const_mul _ hfr'.lintegral_prod_left']
  exact lintegral_congr fun z => lintegral_scale (mem_Ioi.mp hr)
    (g := fun q => f ((q, z), r)) (hf.comp (by fun_prop))

/-- The reordering `((q, (t, w)), r) ↦ ((q, (r, t)), w)`. -/
private theorem reorder {T W : Type*} [MeasurableSpace T] [MeasurableSpace W] (τ : Measure T)
    (ω : Measure W) [SFinite τ] [SFinite ω] :
    MeasurePreserving (fun p : (ℝ × T × W) × ℝ => ((p.1.1, p.2, p.1.2.1), p.1.2.2))
      ((hl.prod (τ.prod ω)).prod hl) ((hl.prod (hl.prod τ)).prod ω) := by
  have h1 := measurePreserving_prodAssoc hl (τ.prod ω) hl
  have h2 := (MeasurePreserving.id hl).prod (Measure.measurePreserving_swap
    (μ := τ.prod ω) (ν := hl))
  have h3 := (MeasurePreserving.id hl).prod ((measurePreserving_prodAssoc hl τ ω).symm)
  have h4 := (measurePreserving_prodAssoc hl (hl.prod τ) ω).symm
  exact h4.comp (h3.comp (h2.comp h1))

/-- **The substitution** `(Q₁, Q₂) = (r q, r)` in the five-dimensional integral. -/
private theorem substitution {F : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ}
    (hF : Integrable F ((hl.prod (hl.prod cosM)).prod triM)) :
    Integrable (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => p.2 * F ((p.2 * p.1.1, p.2, p.1.2.1), p.1.2.2))
      ((hl.prod (cosM.prod triM)).prod hl) ∧
    ∫ p, p.2 * F ((p.2 * p.1.1, p.2, p.1.2.1), p.1.2.2) ∂((hl.prod (cosM.prod triM)).prod hl) =
      ∫ p, F p ∂((hl.prod (hl.prod cosM)).prod triM) := by
  let ν := (hl.prod (cosM.prod triM)).prod hl
  let s : (ℝ × ℝ × ℝ × ℝ) × ℝ → (ℝ × ℝ × ℝ × ℝ) × ℝ := fun p => ((p.2 * p.1.1, p.1.2), p.2)
  have hs : Measurable s := by unfold s; fun_prop
  have hd : Measurable (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => ENNReal.ofReal p.2) := by fun_prop
  have hlt : ∀ᵐ p ∂ν, ENNReal.ofReal p.2 < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hr := reorder cosM triM
  have hG := hr.integrable_comp hF.aestronglyMeasurable |>.mpr hF
  have hmap := map_scale (cosM.prod triM)
  have hG' := hG
  rw [← hmap] at hG'
  have hpos : ∀ᵐ p ∂ν, (ENNReal.ofReal p.2).toReal = p.2 := by
    have h : ∀ᵐ r ∂hl, 0 < r := ae_restrict_mem measurableSet_Ioi
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with p hp
    exact ENNReal.toReal_ofReal hp.le
  have hI := hG'.comp_measurable hs
  rw [integrable_withDensity_iff_integrable_smul' hd hlt] at hI
  have he : (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => (ENNReal.ofReal p.2).toReal •
      ((F ∘ fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => ((p.1.1, p.2, p.1.2.1), p.1.2.2)) ∘ s) p) =ᵐ[ν]
      fun p => p.2 * F ((p.2 * p.1.1, p.2, p.1.2.1), p.1.2.2) := by
    filter_upwards [hpos] with p hp
    rw [hp]
    rfl
  refine ⟨hI.congr he, ?_⟩
  rw [← integral_congr_ae he, ← integral_withDensity_eq_integral_toReal_smul hd hlt]
  have h1 := integral_map hs.aemeasurable hG'.aestronglyMeasurable
  rw [hmap] at h1
  refine h1.symm.trans ?_
  have h2 := integral_map hr.measurable.aemeasurable (hr.map_eq ▸ hF.aestronglyMeasurable)
  rw [hr.map_eq] at h2
  exact h2.symm

/-! ### Homogeneity and nondegenerate shapes -/

private theorem third_pos {q t : ℝ} (ht : -1 < t ∧ t < 1) :
    0 < q ^ 2 + 2 * q * 1 * t + 1 ^ 2 := by
  nlinarith [sq_nonneg (q + t), mul_pos (sub_pos.2 ht.2) (neg_lt_iff_pos_add.1 ht.1)]

/-- The leading kernels are homogeneous in the two momenta. -/
theorem lead_homogeneous {r q t : ℝ} (hr : 0 < r) (hq : 0 < q) (ht : -1 < t ∧ t < 1)
    (i : Fin 12) : r * (weight (r * q) r t * leadKernel (r * q) r t i) =
      √(1 - t ^ 2) * q ^ 3 * leadKernel q 1 t i * r ^ scalePow i := by
  have hD : (r * q) ^ 2 + 2 * (r * q) * r * t + r ^ 2 =
      r ^ 2 * (q ^ 2 + 2 * q * 1 * t + 1 ^ 2) := by ring
  have hp := (third_pos (q := q) ht).ne'
  fin_cases i <;>
    simp only [leadKernel, scalePow, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    simp only [weight, lead1, lead2, lead3, lead4, lead5, lead6, lead7, lead8, lead9, lead10,
      lead11, lead12, hD] <;>
    generalize √(1 - t ^ 2) = w at * <;>
    generalize q ^ 2 + 2 * q * 1 * t + 1 ^ 2 = E at * <;>
    field_simp
  simp only [mul_zero]

/-- Almost every shape is nondegenerate and without a right angle. -/
theorem lead_shape_ae : ∀ᵐ p : ℝ × ℝ ∂volume.restrict shapeDomain,
    Shape (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) := by
  have hm : MeasurableSet shapeDomain := measurableSet_Ioi.prod measurableSet_Ioo
  rw [ae_restrict_iff' hm]
  have key : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ 0 ∧ p.2 ≠ -p.1 ∧ p.1 * p.2 ≠ -1 := by
    have hms : MeasurableSet {p : ℝ × ℝ | p.2 ≠ 0 ∧ p.2 ≠ -p.1 ∧ p.1 * p.2 ≠ -1} := by
      refine (measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        ((measurableSet_eq_fun measurable_snd measurable_fst.neg).compl.inter
          (measurableSet_eq_fun (measurable_fst.mul measurable_snd) measurable_const).compl)
    rw [Measure.ae_prod_iff_ae_ae hms]
    refine Filter.Eventually.of_forall fun q => ?_
    have h1 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    have h2 : ∀ᵐ t : ℝ, t ≠ -q := by simp [ae_iff]
    have h3 : ∀ᵐ t : ℝ, t ≠ -1 / q := by simp [ae_iff]
    filter_upwards [h1, h2, h3] with t a b c
    refine ⟨a, b, fun h => ?_⟩
    have hq : q ≠ 0 := by rintro rfl; simp at h
    exact c (by field_simp; linarith)
  filter_upwards [key] with p hp hd
  obtain ⟨h1, h2, h3⟩ := hp
  have hq : 0 < p.1 := hd.1
  have ht : -1 < p.2 ∧ p.2 < 1 := hd.2
  have hd : 0 < 1 - p.2 ^ 2 := by nlinarith
  refine ⟨⟨by positivity, one_pos, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold thirdSq
    nlinarith [sq_nonneg (p.1 * p.2 + 1), mul_pos (pow_pos hq 2) hd, sq_nonneg (p.1 + p.2)]
  · unfold triDisc thirdSq
    nlinarith [mul_pos (pow_pos hq 2) hd]
  · intro h; unfold thirdSq at h; exact h3 (by nlinarith)
  · intro h; unfold thirdSq at h
    have : p.1 * (p.1 + p.2) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact hq.ne' h
    · exact h2 (by linarith)
  · intro h; unfold thirdSq at h
    have : p.1 * p.2 = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact hq.ne' h
    · exact h1 h

/-! ### One term -/

private theorem triangle_const_mul {f : ℝ × ℝ → ℝ} {c : ℝ}
    (h : Integrable (fun w => c * f w) triM) :
    ∫ w, c * f w ∂triM = c * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f (x, y) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [integral_const_mul]
    congr 1
    exact setIntegral_tri_interval ((integrable_const_mul_iff (IsUnit.mk0 c hc) f).mp h)

private theorem dom_measure :
    (volume : Measure (ℝ × ℝ × ℝ)).restrict domain = hl.prod (hl.prod cosM) := by
  rw [Measure.prod_restrict, Measure.prod_restrict]; rfl

private theorem shape_measure :
    (volume : Measure (ℝ × ℝ)).restrict shapeDomain = hl.prod cosM := by
  rw [Measure.prod_restrict]; rfl

private theorem abs_measure : (volume : Measure ((ℝ × ℝ × ℝ) × ℝ × ℝ)).restrict (domain ×ˢ tri) =
    (hl.prod (hl.prod cosM)).prod triM := by
  rw [← dom_measure, Measure.prod_restrict]; rfl

/-- The integral of one term over the momenta, before and after the scale is integrated out. -/
private theorem one_term (h : LeadAbs) (i : Fin 12) :
    IntegrableOn (fun q : ℝ × ℝ × ℝ => weight q.1 q.2.1 q.2.2 *
      leadKernel q.1 q.2.1 q.2.2 i * loopFun q.1 q.2.1 q.2.2 i) domain ∧
    IntegrableOn (fun p : ℝ × ℝ => √(1 - p.2 ^ 2) * p.1 ^ 3 * leadKernel p.1 1 p.2 i *
      scaleFun (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) i) shapeDomain ∧
    ∫ q in domain, weight q.1 q.2.1 q.2.2 * leadKernel q.1 q.2.1 q.2.2 i *
        loopFun q.1 q.2.1 q.2.2 i =
      1 / 2 * ∫ p in shapeDomain, √(1 - p.2 ^ 2) * p.1 ^ 3 * leadKernel p.1 1 p.2 i *
        scaleFun (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) i := by
  have hF := h i
  rw [IntegrableOn, abs_measure] at hF
  -- the Feynman integral inside
  have h1 : ∀ᵐ q ∂hl.prod (hl.prod cosM), (∫ w, weight q.1 q.2.1 q.2.2 *
      leadKernel q.1 q.2.1 q.2.2 i * loopInt (q.1 ^ 2) (q.2.1 ^ 2) (thirdSq q.1 q.2.1 q.2.2)
        w.1 w.2 i ∂triM) =
      weight q.1 q.2.1 q.2.2 * leadKernel q.1 q.2.1 q.2.2 i * loopFun q.1 q.2.1 q.2.2 i := by
    filter_upwards [hF.prod_right_ae] with q hq
    exact triangle_const_mul hq
  obtain ⟨hS, hSe⟩ := substitution hF
  -- the scale integral
  let c : ℝ → ℝ → ℝ := fun q t => √(1 - t ^ 2) * q ^ 3 * leadKernel q 1 t i
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun z => c z.1 z.2.1 *
    (scaleInt (z.1 ^ 2) 1 (thirdSq z.1 1 z.2.1) z.2.2.1 z.2.2.2 i / 2)
  have hassoc := measurePreserving_prodAssoc hl cosM triM
  have hgood : ∀ᵐ z : ℝ × ℝ × ℝ × ℝ ∂hl.prod (cosM.prod triM),
      (0 < z.1 ∧ (-1 < z.2.1 ∧ z.2.1 < 1)) ∧
        Shape (z.1 ^ 2) 1 (thirdSq z.1 1 z.2.1) ∧ z.2.2 ∈ tri := by
    have a1 := lead_shape_ae
    rw [shape_measure] at a1
    have a2 : ∀ᵐ p : ℝ × ℝ ∂hl.prod cosM, 0 < p.1 ∧ (-1 < p.2 ∧ p.2 < 1) := by
      rw [← shape_measure]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
    have a3 : ∀ᵐ w ∂triM, w ∈ tri := ae_restrict_mem measurableSet_tri
    have b1 : ∀ᵐ y ∂(hl.prod cosM).prod triM, (0 < y.1.1 ∧ (-1 < y.1.2 ∧ y.1.2 < 1)) ∧
        Shape (y.1.1 ^ 2) 1 (thirdSq y.1.1 1 y.1.2) ∧ y.2 ∈ tri := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae a1,
        Measure.quasiMeasurePreserving_fst.ae a2, Measure.quasiMeasurePreserving_snd.ae a3]
        with y c1 c2 c3
      exact ⟨c2, c1, c3⟩
    exact hassoc.symm.quasiMeasurePreserving.ae b1
  have hin : ∀ᵐ z ∂hl.prod (cosM.prod triM), (∫ r, r * (weight (r * z.1) r z.2.1 *
      leadKernel (r * z.1) r z.2.1 i * loopInt ((r * z.1) ^ 2) (r ^ 2)
        (thirdSq (r * z.1) r z.2.1) z.2.2.1 z.2.2.2 i) ∂hl) = g z := by
    filter_upwards [hgood] with z ⟨⟨hq, ht⟩, hsh, hw⟩
    have hsc := (leadScale _ _ _ _ _ hsh hw.1 hw.2.1 hw.2.2 i).2
    unfold g
    rw [← hsc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have h3 : thirdSq (r * z.1) r z.2.1 = r ^ 2 * thirdSq z.1 1 z.2.1 := by unfold thirdSq; ring
    have hh := lead_homogeneous (mem_Ioi.mp hr) hq ht i
    rw [h3, mul_pow, ← mul_assoc r, hh, mul_one, mul_assoc]
  have hg : Integrable g (hl.prod (cosM.prod triM)) := hS.integral_prod_left.congr hin
  have hg' := (hassoc.integrable_comp hg.aestronglyMeasurable).mpr hg
  have h2 : ∀ᵐ p ∂hl.prod cosM, (∫ w, g (p.1, p.2, w) ∂triM) =
      1 / 2 * (√(1 - p.2 ^ 2) * p.1 ^ 3 * leadKernel p.1 1 p.2 i *
        scaleFun (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) i) := by
    filter_upwards [hg'.prod_right_ae] with p hp
    have e (w : ℝ × ℝ) : g (p.1, p.2, w) = 1 / 2 * c p.1 p.2 *
        scaleInt (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) w.1 w.2 i := by unfold g; ring
    have hp' : Integrable (fun w => g (p.1, p.2, w)) triM := hp
    simp only [e] at hp' ⊢
    rw [triangle_const_mul hp']
    simp only [scaleFun, c]
    ring
  have hfin := hg'.integral_prod_left.congr h2
  refine ⟨?_, ?_, ?_⟩
  · rw [IntegrableOn, dom_measure]
    exact hF.integral_prod_left.congr h1
  · rw [IntegrableOn, shape_measure]
    exact (integrable_const_mul_iff (IsUnit.mk0 (1 / 2 : ℝ) (by norm_num)) _).mp hfin
  · rw [dom_measure, shape_measure, ← integral_congr_ae h1, ← integral_prod _ hF, ← hSe,
      integral_prod _ hS, integral_congr_ae hin, ← integral_const_mul, ← integral_congr_ae h2]
    have hp := integral_prod _ hg'
    have hm := integral_map hassoc.measurable.aemeasurable
      (hassoc.map_eq ▸ hg.aestronglyMeasurable)
    rw [hassoc.map_eq] at hm
    exact hm.trans hp

/-- **Reduction to the shapes**, from the absolute integrability in five variables. -/
theorem leadReduction (h : LeadAbs) : LeadReduction := by
  have hs : shapeInt = fun p => ∑ i, √(1 - p.2 ^ 2) * p.1 ^ 3 * leadKernel p.1 1 p.2 i *
      scaleFun (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) i := by
    funext p
    unfold shapeInt
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have h1 := fun i => (one_term h i).1
  have h2 := fun i => (one_term h i).2.1
  refine ⟨?_, ?_⟩
  · rw [hs]
    exact integrable_finsetSum _ fun i _ => h2 i
  · unfold lblLead
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ fun i _ => h1 i, hs, integral_finsetSum _ fun i _ => h2 i,
      Finset.sum_congr rfl fun i _ => (one_term h i).2.2, ← Finset.mul_sum]
    ring

end QED.TotalProof.Lbl

end
