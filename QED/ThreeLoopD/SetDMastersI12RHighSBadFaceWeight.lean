/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceDelta
import QED.ThreeLoopD.SetDMastersI12RHighSBadDom
import QED.ThreeLoopD.SetDMastersI12RHighPt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Set (d), master `I₁₂`: the truncation weight in the bulk face

In the correction to the common scale difference of
`QED/ThreeLoopD/SetDMastersI12RHighSBadFaceDelta.lean`, change (x) to (t=xs)
for fixed (s>1). The image is a product region and the integral separates.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The extra truncation-weight term on the reflected sector. -/
@[expose] noncomputable def i12HSFaceWeight (ε : ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  i12SecWt ε p.1 p.2.1 * (((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) *
    i12HSFt ε p.2.1 p.2.2) * (1 - ((1 - p.1 * p.2.1 : ℝ) : ℂ) ^ (-ε))

private def i12HSFaceSwap : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl ℝ))).trans
      MeasurableEquiv.prodAssoc

private theorem i12HSFaceSwap_preserving : MeasurePreserving i12HSFaceSwap volume volume := by
  have hs := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).prod (MeasurePreserving.id (volume : Measure ℝ))
  have ha : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) volume volume :=
    volume_preserving_prodAssoc
  exact ha.comp (hs.comp ha.symm)

private theorem i12HSFaceWeight_factor (ε : ℂ) {x s u : ℝ} (hx : 0 < x)
    (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) :
    i12HSFaceWeight ε (x, s, u) =
      (s : ℂ) * ((s : ℂ) ^ (-(2 * ε) - 1) *
        (((x * s : ℝ) : ℂ) ^ (ε - 1) *
          (1 - ((1 - x * s : ℝ) : ℂ) ^ (-ε)) *
          (((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) *
            ((2 - 3 * ε) * ((u : ℂ) ^ (-2 * ε) * ((1 - u : ℝ) : ℂ) ^ ε))))) := by
  have hu₁ := sub_pos.mpr hu.2
  have hK : 0 < s * i12HSk u := mul_pos hs (div_pos hu.1 hu₁)
  have he : (x : ℂ) ^ (ε - 1) * (s : ℂ) ^ (2 * ε - 1) *
      (i12HSw ε u * ((s * i12HSk u : ℝ) : ℂ) ^ (-3 * ε)) =
      (s : ℂ) * (s : ℂ) ^ (-(2 * ε) - 1) *
        ((x * s : ℝ) : ℂ) ^ (ε - 1) * ((u : ℂ) ^ (-2 * ε) * ((1 - u : ℝ) : ℂ) ^ ε) := by
    have hsE : (s : ℂ) = exp (Real.log s : ℂ) := by rw [← ofReal_exp, Real.exp_log hs]
    rw [i12HSw, i12_cpow_lin hx, i12_cpow_lin hs, i12_cpow_lin hu.1, i12_cpow_lin hu₁,
      i12_cpow_lin hK, i12_cpow_lin hs, i12_cpow_lin (mul_pos hx hs),
      i12_cpow_lin hu.1, i12_cpow_lin hu₁, hsE]
    simp only [← exp_add]
    congr 1
    rw [Real.log_mul hx.ne' hs.ne', i12HSk, Real.log_mul hs.ne' (div_pos hu.1 hu₁).ne',
      Real.log_div hu.1.ne' hu₁.ne']
    push_cast
    ring
  unfold i12HSFaceWeight i12SecWt i12HSFt
  linear_combination
    (((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * (2 - 3 * ε) *
      (1 - ((1 - x * s : ℝ) : ℂ) ^ (-ε))) * he

/-- The truncation-weight correction evaluates as a difference of beta factors. -/
theorem integral_i12HSFaceWeight {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 3) :
    IntegrableOn (i12HSFaceWeight ε) i12HSDom ∧
    (∫ p in i12HSDom, i12HSFaceWeight ε p) =
      ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * ((2 - 3 * ε) * i12HSBw ε) *
        (1 / ε - i12HSBeta ε (1 - ε)) / (2 * ε) := by
  let S := Ioi (1 : ℝ) ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  let A : ℝ → ℂ := fun s => (s : ℂ) ^ (-(2 * ε) - 1)
  let B : ℝ → ℂ := fun t => (t : ℂ) ^ (ε - 1) * (1 - ((1 - t : ℝ) : ℂ) ^ (-ε))
  let C : ℝ → ℂ := fun u => ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) *
    ((2 - 3 * ε) * ((u : ℂ) ^ (-2 * ε) * ((1 - u : ℝ) : ℂ) ^ ε))
  let F : ℝ × ℝ × ℝ → ℂ := fun p => A p.1 * (B p.2.1 * C p.2.2)
  have hs : MeasurableSet S := measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hdom : i12HSFaceSwap ⁻¹' i12HSDom = i12HSChart ⁻¹' S := by
    ext ⟨s, x, u⟩
    change (s ∈ Ioi (1 : ℝ) ∧ x ∈ Ioo (0 : ℝ) s⁻¹ ∧ u ∈ Ioo (0 : ℝ) 1) ↔
      (s ∈ Ioi (1 : ℝ) ∧ s * x ∈ Ioo (0 : ℝ) 1 ∧ u ∈ Ioo (0 : ℝ) 1)
    constructor
    · rintro ⟨hs, hx, hu⟩
      have hp : 0 < s := zero_lt_one.trans hs
      refine ⟨hs, ⟨mul_pos hp hx.1, ?_⟩, hu⟩
      rw [mul_comm, ← lt_div_iff₀ hp, one_div]
      exact hx.2
    · rintro ⟨hs, hx, hu⟩
      have hp : 0 < s := zero_lt_one.trans hs
      refine ⟨hs, ⟨pos_of_mul_pos_right hx.1 hp.le, ?_⟩, hu⟩
      rw [← one_div, lt_div_iff₀ hp, mul_comm]
      exact hx.2
  have ht := i12HS_chart_scale hs (fun _ hp => zero_lt_one.trans hp.1) F
  have hPt : EqOn (i12HSFaceWeight ε ∘ i12HSFaceSwap)
      (fun p => (p.1 : ℂ) * F (i12HSChart p)) (i12HSChart ⁻¹' S) := by
    rintro ⟨s, x, u⟩ hp
    have h : (s, x, u) ∈ i12HSFaceSwap ⁻¹' i12HSDom := by rwa [hdom]
    obtain ⟨hS, hX, hU⟩ := h
    have hS' : 0 < s := zero_lt_one.trans hS
    change i12HSFaceWeight ε (x, s, u) = _
    have hx : 0 < x := hX.1
    have hu : u ∈ Ioo (0 : ℝ) 1 := hU
    rw [i12HSFaceWeight_factor ε hx hS' hu]
    dsimp [F, B, i12HSChart]
    rw [mul_comm s x, mul_assoc]
  have hE : (- (2 * ε) - 1).re < -1 := by simp; linarith
  have hiA : IntegrableOn A (Ioi 1) := integrableOn_Ioi_cpow_of_lt hE zero_lt_one
  have hvA : (∫ s in Ioi (1 : ℝ), A s) = 1 / (2 * ε) := by
    dsimp [A]
    rw [integral_Ioi_cpow_of_lt hE zero_lt_one, sub_add_cancel, ofReal_one, one_cpow,
      neg_div_neg_eq]
  have hB := i12HS_cpow_unit (r := ε - 1) (by simp; linarith)
  have hn : 0 < (1 - ε).re := by simp; linarith
  obtain ⟨hiB', hvB'⟩ := i12HS_beta_sub_one h0 hn
  rw [show (1 - ε) - 1 = -ε by ring] at hiB' hvB'
  have eB : B = fun t : ℝ => (t : ℂ) ^ (ε - 1) -
      (t : ℂ) ^ (ε - 1) * ((1 - t : ℝ) : ℂ) ^ (-ε) := by
    funext t
    dsimp [B]
    rw [mul_sub, mul_one]
  have hiB : IntegrableOn B (Ioo 0 1) := by rw [eB]; exact hB.1.sub hiB'
  have hvB : (∫ t in Ioo (0 : ℝ) 1, B t) = 1 / ε - i12HSBeta ε (1 - ε) := by
    rw [eB, integral_sub hB.1 hiB', hB.2, sub_add_cancel, hvB']
  obtain ⟨hiC', hvC'⟩ := i12HS_beta_unit (p := -2 * ε) (q := ε) (by simp; linarith)
    (by linarith)
  have hiC : IntegrableOn C (Ioo 0 1) := (hiC'.const_mul _).const_mul _
  have hvC : (∫ u in Ioo (0 : ℝ) 1, C u) =
      ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * ((2 - 3 * ε) * i12HSBw ε) := by
    dsimp [C]
    rw [integral_const_mul, integral_const_mul, hvC', i12HSBw, mul_comm (Gamma (1 + ε))]
    congr 2
    rw [show -2 * ε + 1 = 1 - 2 * ε by ring, show 1 - 2 * ε + (ε + 1) = 2 - ε by ring,
      add_comm ε 1]
  have hiF : IntegrableOn F S := by
    unfold S IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod,
      ← Measure.prod_restrict]
    exact hiA.mul_prod (hiB.mul_prod hiC)
  have hPre := measurableSet_i12HSDom.preimage i12HSFaceSwap.measurable
  constructor
  · apply (i12HSFaceSwap_preserving.integrableOn_comp_preimage
      i12HSFaceSwap.measurableEmbedding).1
    rw [hdom]
    exact IntegrableOn.congr_fun (ht.1.1 hiF) hPt.symm (hdom ▸ hPre)
  · rw [← i12HSFaceSwap_preserving.setIntegral_preimage_emb i12HSFaceSwap.measurableEmbedding]
    change (∫ p in i12HSFaceSwap ⁻¹' i12HSDom, (i12HSFaceWeight ε ∘ i12HSFaceSwap) p) = _
    rw [hdom, setIntegral_congr_fun (hdom ▸ hPre) hPt, ← ht.2]
    unfold S
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    change (∫ p : ℝ × ℝ × ℝ, A p.1 * (B p.2.1 * C p.2.2)
      ∂((volume.restrict (Ioi 1)).prod (volume.restrict (Ioo 0 1 ×ˢ Ioo 0 1)))) = _
    rw [integral_prod_mul A (fun q : ℝ × ℝ => B q.1 * C q.2),
      Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul B C, hvA, hvB, hvC]
    ring

end QED.ThreeLoopD
