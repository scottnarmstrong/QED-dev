/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadSplit
import QED.ThreeLoopD.SetDMastersI12RHighSBadDom
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Set (d), master `I₁₂`: the common scale difference of the bulk faces

The two face integrands of
`QED/ThreeLoopD/SetDMastersI12RHighSBadSplit.lean` share a term proportional
to the difference of the two scale powers. On the full region (s>1), this
term separates into a subtracted scale integral, a power integral, and a beta
integral.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The portion of the full chart above `s=1`. -/
abbrev i12HSFaceRegion : Set (ℝ × ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ (Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1)

/-- The (h^{2ε-1}-h₀^{2ε-1}) term common to the two bulk faces. -/
@[expose] noncomputable def i12HSFaceDelta (ε : ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  i12SecWt ε p.1 p.2.1 *
    ((((i12H p.1 : ℝ) : ℂ) ^ (2 * ε - 1) - ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1)) *
      i12HSFt ε p.2.1 p.2.2)

/-- The integral over the full common face, including its absolute convergence. -/
theorem integral_i12HSFaceDelta {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 3) :
    IntegrableOn (i12HSFaceDelta ε) i12HSFaceRegion ∧
    (∫ p in i12HSFaceRegion, i12HSFaceDelta ε p) =
      i12HSP (2 * ε - 1) ε * ((2 - 3 * ε) * i12HSBw ε) / ε := by
  let A : ℝ → ℂ := fun x => (x : ℂ) ^ (ε - 1) *
    (((i12H x : ℝ) : ℂ) ^ (2 * ε - 1) - ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1))
  let B : ℝ → ℂ := fun s => (s : ℂ) ^ (-ε - 1)
  let C : ℝ → ℂ := fun u => (2 - 3 * ε) * ((u : ℂ) ^ (-2 * ε) * ((1 - u : ℝ) : ℂ) ^ ε)
  let F : ℝ × ℝ × ℝ → ℂ := fun p => A p.1 * (B p.2.1 * C p.2.2)
  have he : EqOn (i12HSFaceDelta ε) F i12HSFaceRegion := by
    intro p hp
    unfold i12HSFaceDelta
    rw [i12HS_domTerm_eq ε (zero_lt_one.trans hp.2.1) hp.2.2.1 hp.2.2.2]
    dsimp [F, A, B, C]
    rw [mul_assoc]
  have hiA : IntegrableOn A (Ioo 0 1) := i12HS_integrableOn_P _ h0
  have hb : (-ε - 1).re < -1 := by simp only [sub_re, neg_re, one_re]; linarith
  have hiB : IntegrableOn B (Ioi 1) := integrableOn_Ioi_cpow_of_lt hb zero_lt_one
  obtain ⟨hiC, hvC⟩ := i12HS_beta_unit (p := -2 * ε) (q := ε)
    (by simp; linarith) (by linarith)
  have hiF : IntegrableOn F i12HSFaceRegion := by
    unfold IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod,
      ← Measure.prod_restrict]
    exact hiA.mul_prod (hiB.mul_prod (hiC.const_mul _))
  have hs : MeasurableSet i12HSFaceRegion :=
    measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioo)
  refine ⟨hiF.congr_fun he.symm hs, ?_⟩
  have hvB : (∫ s in Ioi (1 : ℝ), B s) = 1 / ε := by
    dsimp [B]
    rw [integral_Ioi_cpow_of_lt hb zero_lt_one, sub_add_cancel, ofReal_one, one_cpow,
      neg_div_neg_eq]
  have hvC' : (∫ u in Ioo (0 : ℝ) 1, C u) = (2 - 3 * ε) * i12HSBw ε := by
    dsimp [C]
    rw [integral_const_mul, hvC, i12HSBw, mul_comm (Gamma (1 + ε))]
    congr 3 <;> ring
  rw [setIntegral_congr_fun hs he, Measure.volume_eq_prod, ← Measure.prod_restrict]
  change (∫ p : ℝ × ℝ × ℝ, A p.1 * (B p.2.1 * C p.2.2)
    ∂((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioi 1 ×ˢ Ioo 0 1)))) = _
  rw [integral_prod_mul A (fun q : ℝ × ℝ => B q.1 * C q.2),
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul B C, hvB, hvC']
  change i12HSP (2 * ε - 1) ε * (1 / ε * ((2 - 3 * ε) * i12HSBw ε)) = _
  ring

end QED.ThreeLoopD
