/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetProjective
public import QED.DimReg.FacetCone
public import QED.ThreeLoopE.SetEMastersI4Def
public import QED.ThreeLoopE.SetEMastersPhysicalShared
import QED.ThreeLoopE.SetEMastersI4P1Red

/-!
# The master `I₄` is the line value of its label

The lines `D₅, D₆, D₇, D₁, D₂, D₃` of `f3c` carry the parameters `a, b, c, l, m, n` of `i4U`, `i4F`.
The facet relation of the overall ultraviolet row writes `3ε` times the line value as a sum over the
terms of `F` in dimension `6 - 2ε`. These integrals converge near `ε = 0`, and their projective
form is `i4PInt`. The lists are generated; all checks are done by the kernel.
-/

@[expose] public section

open Complex Filter MeasureTheory Set QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector
open QED.DimReg.LineCont QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (atRe Irr)
open QED.Integration.ChengWu (openSimplex mem_openSimplex)
open QED.Integration.Feynman (simplexPoint)
open QED.ThreeLoopD (i12K0)

namespace QED.ThreeLoopE

/-- The terms of `U` (generated). -/
def i4FacetU : NPoly := [
  ([0, 0, 0, 1, 1, 1], 1), ([0, 0, 1, 1, 0, 1], 1), ([0, 0, 1, 1, 1, 0], 1),
  ([0, 1, 0, 0, 1, 1], 1), ([0, 1, 0, 1, 0, 1], 1), ([0, 1, 0, 1, 1, 0], 1),
  ([0, 1, 1, 0, 0, 1], 1), ([0, 1, 1, 0, 1, 0], 1), ([1, 0, 0, 0, 1, 1], 1),
  ([1, 0, 0, 1, 0, 1], 1), ([1, 0, 1, 0, 0, 1], 1), ([1, 0, 1, 0, 1, 0], 1),
  ([1, 0, 1, 1, 0, 0], 1), ([1, 1, 0, 0, 1, 0], 1), ([1, 1, 0, 1, 0, 0], 1),
  ([1, 1, 1, 0, 0, 0], 1)]

/-- The terms of `F` (generated). -/
def i4FacetF : NPoly := [
  ([0, 0, 2, 1, 0, 1], 1), ([0, 0, 2, 1, 1, 0], 1), ([0, 1, 1, 1, 0, 1], 2),
  ([0, 1, 1, 1, 1, 0], 2), ([0, 1, 2, 0, 0, 1], 1), ([0, 1, 2, 0, 1, 0], 1),
  ([0, 2, 0, 0, 1, 1], 1), ([0, 2, 0, 1, 0, 1], 1), ([0, 2, 0, 1, 1, 0], 1),
  ([0, 2, 1, 0, 0, 1], 1), ([0, 2, 1, 0, 1, 0], 1), ([1, 0, 1, 1, 0, 1], 2),
  ([1, 0, 2, 0, 0, 1], 1), ([1, 0, 2, 0, 1, 0], 1), ([1, 0, 2, 1, 0, 0], 1),
  ([1, 1, 0, 0, 1, 1], 2), ([1, 1, 0, 1, 0, 1], 2), ([1, 1, 1, 0, 0, 1], 2),
  ([1, 1, 1, 0, 1, 0], 2), ([1, 1, 1, 1, 0, 0], 2), ([1, 1, 2, 0, 0, 0], 1),
  ([1, 2, 0, 0, 1, 0], 1), ([1, 2, 0, 1, 0, 0], 1), ([1, 2, 1, 0, 0, 0], 1),
  ([2, 0, 0, 0, 1, 1], 1), ([2, 0, 0, 1, 0, 1], 1), ([2, 0, 1, 0, 0, 1], 1),
  ([2, 0, 1, 0, 1, 0], 1), ([2, 0, 1, 1, 0, 0], 1), ([2, 1, 0, 0, 1, 0], 1),
  ([2, 1, 0, 1, 0, 0], 1), ([2, 1, 1, 0, 0, 0], 1)]

/-- The rows `(μ, -m)` (generated). -/
def i4FacetRows : List (List ℤ) := [
  [-1, -1, -1, -2, -2, -2, 6], [-1, -1, -1, -1, -1, -1, 4], [-1, 0, 0, -2, -2, 0, 4],
  [0, 0, -1, 0, -2, -2, 4], [0, 0, 0, -1, 0, 0, 1], [0, 0, 0, 0, -1, 0, 1],
  [0, 0, 0, 0, 0, -1, 1], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 1, 0, -1], [0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 1, 1, 1, -1],
  [0, 1, 1, 0, 0, 1, -1], [0, 1, 1, 1, 1, 1, -2], [1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 1, -1],
  [1, 0, 1, 1, 1, 1, -2], [1, 1, 0, 1, 0, 0, -1], [1, 1, 0, 1, 1, 1, -2], [1, 1, 1, 1, 1, 1, -3]]

/-- The completeness certificate: new rows with their crossing vectors (generated). -/
def i4FacetS : List (List ℤ × List (List ℤ)) := [
  ([0, 0, 1, 1, 1, 0, -1], [
    [0, 0, 0, 0, 1, 3, 1], [0, 3, 0, 0, 1, 0, 1], [3, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 0, 1],
    [0, 0, 0, 1, 0, 3, 1], [0, 3, 0, 1, 0, 0, 1], [3, 0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 0, 1],
    [0, 0, 1, 0, 0, 3, 1], [0, 3, 1, 0, 0, 0, 1], [3, 0, 1, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 1]]),
  ([1, 1, 0, 1, 0, 0, -1], [
    [1, 0, 1, 0, 0, 0, 1], [1, 0, 1, 0, 0, 2, 1], [1, 0, 3, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0, 1],
    [0, 1, 1, 0, 0, 2, 1], [0, 1, 3, 0, 0, 0, 1], [1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 1, 2, 1],
    [1, 0, 0, 0, 3, 0, 1], [0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 0, 3, 0, 1],
    [0, 0, 0, 1, 3, 0, 1], [0, 0, 3, 1, 0, 0, 1]]),
  ([0, 0, 0, -1, 0, 0, 1], []),
  ([0, 1, 1, 1, 1, 1, -2], [
    [0, 0, 0, 1, 0, 1, 1], [0, 0, 1, 1, 0, 0, 1], [0, 0, 0, 1, 1, 0, 1], [2, 0, 0, 1, 0, 1, 1],
    [0, 1, 0, 1, 0, 0, 1], [2, 1, 0, 1, 0, 0, 1], [2, 0, 1, 1, 0, 0, 1], [2, 0, 0, 1, 1, 0, 1],
    [1, 0, 0, 0, 2, 0, 1], [2, 0, 0, 0, 2, 0, 1], [1, 0, 0, 0, 1, 1, 1], [2, 0, 0, 0, 1, 1, 1],
    [1, 0, 2, 0, 0, 0, 1], [2, 0, 2, 0, 0, 0, 1], [1, 0, 1, 0, 0, 1, 1], [2, 0, 1, 0, 0, 1, 1],
    [2, 1, 1, 0, 0, 0, 1], [2, 1, 0, 0, 1, 0, 1]]),
  ([0, 0, -1, 0, -2, -2, 4], [
    [0, 0, 0, 1, 0, 2, 1], [1, 0, 0, 1, 0, 2, 1], [0, 0, 0, 1, 2, 0, 1], [0, 0, 2, 1, 1, 0, 1],
    [0, 0, 2, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [3, 0, 2, 0, 0, 3, 2], [2, 0, 2, 0, 0, 3, 2],
    [1, 0, 0, 1, 2, 0, 1], [0, 1, 0, 0, 2, 0, 1], [0, 1, 0, 0, 1, 1, 1], [0, 2, 2, 0, 0, 3, 2],
    [0, 1, 0, 1, 2, 0, 1], [0, 1, 2, 0, 1, 0, 1], [0, 1, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1],
    [1, 0, 2, 0, 0, 1, 1], [0, 3, 2, 0, 0, 3, 2], [0, 2, 0, 0, 2, 0, 1], [0, 2, 0, 0, 1, 1, 1]]),
  ([0, 0, 0, 0, 0, -1, 1], [
    [0, 0, 0, 1, 1, 1, 1], [0, 2, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1, 1, 1], [1, 0, 0, 1, 1, 1, 1],
    [0, 1, 1, 0, 0, 1, 1], [0, 2, 1, 0, 0, 1, 1]]),
  ([0, 0, 0, 0, -1, 0, 1], [
    [2, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 1], [0, 2, 0, 1, 1, 0, 1]]),
  ([0, 1, 1, 0, 0, 1, -1], [
    [0, 0, 1, 1, 1, 0, 1], [1, 1, 0, 1, 1, 0, 1], [0, 1, 0, 1, 1, 0, 1], [1, 0, 1, 1, 1, 0, 1]]),
  ([1, 1, 0, 1, 1, 1, -2], [
    [1, 0, 1, 1, 0, 0, 1], [1, 0, 2, 1, 0, 0, 1], [1, 1, 1, 0, 0, 0, 1], [0, 1, 2, 1, 0, 0, 1],
    [0, 2, 1, 0, 0, 0, 1], [0, 2, 2, 0, 0, 0, 1]]),
  ([1, 1, 1, 1, 1, 1, -3], [
    [1, 0, 0, 1, 0, 1, 1], [0, 0, 1, 1, 0, 1, 1], [1, 1, 0, 0, 1, 0, 1], [1, 1, 0, 1, 0, 0, 1],
    [0, 1, 1, 0, 1, 0, 1], [0, 2, 0, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 1], [0, 2, 0, 1, 0, 0, 1],
    [0, 1, 1, 1, 0, 0, 1]]),
  ([-1, 0, 0, -2, -2, 0, 4], [
    [2, 0, 2, 3, 2, 3, 3]]),
  ([-1, -1, -1, -2, -2, -2, 6], []),
  ([1, 0, 0, 0, 1, 1, -1], [
    [1, 2, 0, 1, 0, 0, 1], [1, 1, 2, 0, 0, 0, 1], [1, 2, 1, 0, 0, 0, 1]]),
  ([1, 0, 1, 1, 1, 1, -2], [
    [0, 2, 1, 0, 1, 0, 1], [1, 2, 0, 0, 1, 0, 1]]),
  ([0, 1, 0, 1, 1, 1, -1], [])]

/-- **The facet family of the lines of `I₄`**, in the order `a, b, c, l, m, n`. -/
def i4Facet : FacetFamily 6 where
  G := i4FacetU ++ i4FacetF
  U := i4FacetRows
  w := fun _ => 3
  one_le_w := by decide
  h := 5
  one_le_h := by decide
  Lp := 4
  ne_nil := by decide
  coeff_pos := by decide +kernel
  deg := by decide +kernel
  valid := by decide +kernel
  zero_row := by decide +kernel
  slope := by decide +kernel
  complete := complete_of_coneCheck (Lp := 4) (S := i4FacetS) (by decide +kernel)

/-- The Lee–Pomeransky polynomial of `I₄` in the variables of `D₁, D₂, D₃, D₅, D₆, D₇`. -/
def i4LP (x : Fin 6 → ℝ) : ℝ :=
  i4U (x 3) (x 4) (x 5) (x 0) (x 1) (x 2) + i4F (x 3) (x 4) (x 5) (x 0) (x 1) (x 2)

theorem i4FacetU_eval (x : Fin 6 → ℝ) :
    i4FacetU.eval x = i4U (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp [i4FacetU, NPoly.eval, mono, Fin.prod_univ_succ, i4U]
  ring

theorem i4FacetF_eval (x : Fin 6 → ℝ) :
    i4FacetF.eval x = i4F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp [i4FacetF, NPoly.eval, mono, Fin.prod_univ_succ, i4F]
  ring

private def i4Tuple : (Fin 5 → ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans ((MeasurableEquiv.refl ℝ).prodCongr
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ)))))))

private theorem i4Tuple_mp : MeasurePreserving i4Tuple volume volume :=
  (((MeasurePreserving.id volume).prod ((((MeasurePreserving.id volume).prod
    ((((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ => ℝ)))).comp
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)))).comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)))).comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)

private theorem i4Tuple_apply (x : Fin 5 → ℝ) : i4Tuple x = (x 0, x 1, x 2, x 3, x 4) := rfl

/-- **The raised integrals and the projective integral**: `∫ F G ^ (-(3 - ε)) = Γ Γ / Γ · P`. -/
theorem i4_raised_eq {ε : ℂ} (hε : |ε.re| < 1 / 10) :
    (∀ t ∈ i4FacetF, LPConvergent i4Facet.g (onePlus 6 t.1) (4 - 2 * ε + 2)) ∧
    (i4FacetF.map fun t => (t.2 : ℂ) *
      lpIntegral i4Facet.g (onePlus 6 t.1) (4 - 2 * ε + 2)).sum =
      Gamma (1 + 3 * ε) * Gamma (2 - 4 * ε) / Gamma (3 - ε) * i4PInt ε := by
  have hr := abs_lt.1 hε
  have hc : ∀ t ∈ i4FacetF, LPConvergent i4Facet.g (onePlus 6 t.1) (4 - 2 * ε + 2) := by
    intro t ht
    refine i4Facet.lpConvergent_of_slack fun u hu => ?_
    rw [show 4 - 2 * ε + 2 = 2 * ((3 : ℤ) : ℂ) - 2 * ε by push_cast; ring]
    have h : ∀ t ∈ i4FacetF, ∀ u ∈ i4FacetRows, 1 ≤ ∑ i : Fin 6, u.getD i 0 *
        (1 + (t.1.getD i 0 : ℤ)) + u.getD 6 0 * 3 ∧ |u.getD 6 0| ≤ 10 := by decide +kernel
    exact re_slack_pos hε (h t ht u hu)
  refine ⟨hc, ?_⟩
  have h := (sum_lpIntegral_eq_proj (m := 5) 3 4 i4FacetU i4FacetF (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (D := 4 - 2 * ε + 2) (a := 1 + 3 * ε) (b := 2 - 4 * ε) (by push_cast; ring)
    (by push_cast; ring) (by simp; linarith) (by simp; linarith) (ZPoly.ofN i4FacetF) (by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      exact ⟨(by decide +kernel : ∀ t ∈ i4FacetF, ∑ i : Fin 6, t.1.getD i 0 = 4) s hs, hc s hs⟩)).2
  rw [ZPoly.ofN, List.map_map] at h
  simp only [Function.comp_def, Int.cast_natCast] at h
  refine h.trans ?_
  rw [show (4 - 2 * ε + 2) / 2 = 3 - ε by ring, i4PInt,
    ← i4Tuple_mp.setIntegral_preimage_emb i4Tuple.measurableEmbedding]
  have hs : i4Tuple ⁻¹' i4Dom = openSimplex 5 := by
    ext x
    simp [i4Tuple_apply, i4Dom, mem_openSimplex, Fin.forall_fin_succ, Fin.sum_univ_succ,
      add_assoc, and_assoc]
  rw [hs]
  refine congrArg _ (setIntegral_congr_fun LPChange.measurableSet_openSimplex fun x hx => ?_)
  have hy := LPChange.simplexPoint_pos hx
  have hF : (i4FacetF.eval (simplexPoint x) : ℂ) ≠ 0 := by
    rw [i4FacetF_eval]
    exact ofReal_ne_zero.2 (i4F_pos (hy _) (hy _) (hy _) (hy _) (hy _) (hy _)).ne'
  have h5 : simplexPoint x 5 = 1 - (x 0 + x 1 + x 2 + x 3 + x 4) := by
    rw [show (5 : Fin 6) = Fin.last 5 from rfl, QED.Integration.TwoLoop.simplexPoint_last]
    simp [Fin.sum_univ_succ, add_assoc]
  have hF' : (i4FacetF.eval (simplexPoint x) : ℂ) * (i4FacetF.eval (simplexPoint x) : ℂ) ^
      (-(1 + 3 * ε)) = (i4FacetF.eval (simplexPoint x) : ℂ) ^ (-3 * ε) := by
    rw [show -3 * ε = 1 + -(1 + 3 * ε) by ring, cpow_add _ _ hF, cpow_one]
  change ((ZPoly.eval (ZPoly.ofN i4FacetF) (simplexPoint x) : ℝ) : ℂ) * _ * _ = _
  rw [ZPoly.eval_ofN, mul_right_comm, hF', mul_comm, i4FacetU_eval, i4FacetF_eval, h5,
    show -(2 - 4 * ε) = -2 + 4 * ε by ring, i4Tuple_apply]
  have hx (i : Fin 5) : simplexPoint x i.castSucc = x i :=
    QED.Integration.TwoLoop.simplexPoint_castSucc x i
  exact hx 0 ▸ hx 1 ▸ hx 2 ▸ hx 3 ▸ hx 4 ▸ rfl

/-- **The master `I₄` is the value of its label**, in every irrational dimension near `4`. -/
theorem setEMasterI4_eq_of_irr {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {ε : ℂ}
    (hε : ‖ε‖ < 1 / 100) (hd : Irr (4 - 2 * ε)) (hv : F3cIsUnitValue i4LP I f3cLRI4 ε) :
    setEMasterI4 ε = f3cNormalized I f3cLRI4 ε := by
  have hr : |ε.re| < 1 / 10 := (abs_re_le_norm ε).trans_lt (hε.trans (by norm_num))
  have h0 : ε ≠ 0 := by
    rintro rfl
    exact hd 4 (by simp)
  obtain ⟨w, h, v, -, hb, ⟨J, hM, hC, rfl, hJ⟩, hI⟩ := hv
  let σ : Equiv.Perm (Fin 6) := Equiv.addRight 3
  have hG : i4LP = fun x => i4Facet.g (x ∘ σ) := by
    funext x
    simp only [FacetFamily.g, i4Facet, NPoly.eval, List.map_append, List.sum_append]
    exact congrArg₂ (· + ·) (i4FacetU_eval (x ∘ σ)).symm (i4FacetF_eval (x ∘ σ)).symm
  have hpos (x : Fin 6 → ℝ) (hx : x ∈ posOrthant 6) : 0 < i4LP x := by
    rw [hG]
    exact i4Facet.g_pos ((comp_perm_mem_posOrthant σ).2 hx)
  have hm : Measurable i4LP := by
    unfold i4LP i4U i4F
    fun_prop
  have hc : ∀ᶠ l in atRe, LPConvergent i4Facet.g (lineNu (w ∘ σ) (fun _ => 1) l)
      (lineD h (4 - 2 * ε) l) := by
    filter_upwards [hb (fun _ => 1) ((4 - 2 * ε).re / 2)] with l hl
    refine (lpConvergent_perm σ i4Facet.g (lineNu w (fun _ => 1) l) _).1 ?_
    rw [← hG, lpConvergent_iff_re hm hpos]
    refine hl.congr_fun (fun x _ => ?_) (measurableSet_posOrthant 6)
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
    · simp [lineNu]
    · congr 1
      simp [lineD]
      ring
  obtain ⟨J', hM', hC', hJ0, hJ'⟩ :=
    i4Facet.exists_lpLine_pos_of_eventually_converges (w ∘ σ) h (fun _ => 1) (fun _ => le_rfl) hd hc
  have hv : J 0 = i4Facet.Jline (fun _ => 1) (4 - 2 * ε) 0 :=
    IsLPLineValue.unique (P := i4Facet.g) (w := w ∘ σ) ⟨J, hM, hC, rfl, hJ.mono fun l hl => by
      rw [hl, hG]
      exact lpIntegral_perm σ i4Facet.g _ _⟩ ⟨J', hM', hC', hJ0, hJ'⟩
  have hf := i4Facet.slack_mul_Jline_zero [1, 1, 1, 1, 1, 1, -3] (fun _ => le_rfl) hd
  have hU : ∀ t ∈ i4FacetU, rowNat 6 [1, 1, 1, 1, 1, 1, -3] t.1 = 0 := by decide +kernel
  have hF : ∀ t ∈ i4FacetF, rowNat 6 [1, 1, 1, 1, 1, 1, -3] t.1 = 1 := by decide +kernel
  obtain ⟨hconv, hsum⟩ := i4_raised_eq hr
  have hs : (i4Facet.G.map fun t => ((rowNat 6 [1, 1, 1, 1, 1, 1, -3] t.1 * t.2 : ℤ) : ℂ) *
      i4Facet.Jline (fun i => 1 + (t.1.getD i 0 : ℤ)) (4 - 2 * ε + 2) 0).sum =
      Gamma (1 + 3 * ε) * Gamma (2 - 4 * ε) / Gamma (3 - ε) * i4PInt ε := by
    rw [← hsum, show i4Facet.G = i4FacetU ++ i4FacetF from rfl, List.map_append, List.sum_append,
      List.sum_eq_zero, zero_add]
    · refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      have he : (fun i : Fin 6 => ((1 + (t.1.getD i 0 : ℤ) : ℤ) : ℂ)) = onePlus 6 t.1 := by
        funext i
        simp [onePlus, natShift, expFn]
      rw [hF t ht, i4Facet.Jline_zero_eq_lpIntegral (fun i => by omega) hd.add_two
        (he ▸ hconv t ht), he]
      simp
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      simp [hU t ht]
  have hsl : slack [1, 1, 1, 1, 1, 1, -3] (fun _ : Fin 6 => ((1 : ℤ) : ℂ)) (4 - 2 * ε) = 3 * ε := by
    simp [slack, Fin.sum_univ_succ]
    ring
  rw [hsl, hs, ← hv] at hf
  have hn := abs_lt.1 hr
  have h2 : (2 : ℂ) - ε ≠ 0 := fun h => by
    have := congrArg re h
    simp at this
    linarith
  have hG2 : Gamma (2 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG4 : Gamma (2 - 4 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG3 : Gamma (3 - ε) = (2 - ε) * Gamma (2 - ε) := by
    rw [show 3 - ε = 2 - ε + 1 by ring, Gamma_add_one _ h2]
  rw [setEMasterI4_eq h0 (hε.trans (by norm_num)), f3cNormalized, hI, i12K0,
    show (4 - 2 * ε) / 2 = 2 - ε by ring,
    show 2 * (4 - 2 * ε) - ((6 : ℕ) : ℂ) = 2 - 4 * ε by push_cast; ring]
  rw [hG3, show (4 - 2 * ε) / 2 = 2 - ε by ring] at hf
  have hJv : J 0 = Gamma (1 + 3 * ε) * Gamma (2 - 4 * ε) / Gamma (2 - ε) * i4PInt ε / (3 * ε) := by
    rw [eq_div_iff (mul_ne_zero three_ne_zero h0), mul_comm, hf]
    field_simp
  rw [hJv]
  generalize Gamma (2 - 4 * ε) = A at *
  field_simp

end QED.ThreeLoopE
