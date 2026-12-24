/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Val8Wire
public import QED.ThreeLoopD.SetDMastersGamma
public import QED.DimReg.ThreeLoopVal8Dirichlet
public import QED.DimReg.IrrDim

/-!
# Identification of the I₁₈ value in the dotted I₃ certificate

Laporta–Remiddi (1996), eq. (14) in `sources/manifest.json`, gives the three-tadpole
normalization. In the checked set (d) family, the I₁₈ label has active polynomial
`x₀ x₁ x₂ (1 + x₀ + x₁ + x₂)`. Its Dirichlet integral gives the
product of three unit tadpoles after multiplication by the normalizing
Gamma factors.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector
  (atRe Irr eventually_re_gt eventuallyEq_nhdsNE_of_atRe zero_mem_halfPlane)

namespace QED.ThreeLoopD

open SetDCertFull

private def i18ActiveEmb : Fin 3 ↪ Fin 9 where
  toFun i := ⟨i.val + 3, by omega⟩
  inj' := fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

private noncomputable def i18Label : Fin 9 → ℤ := toVec 9 SetDCertI3.sdM18.1

private theorem i18_label_active (i : Fin 9) :
    i ∈ Set.range i18ActiveEmb ↔ 0 < i18Label i := by
  fin_cases i <;> decide +kernel

private theorem i18_label_on_active (i : Fin 3) : i18Label (i18ActiveEmb i) = 1 := by
  fin_cases i <;> decide +kernel

private theorem i18_active_poly (x : Fin 3 → ℝ) :
    lpPoly.eval (mellinZeroExtend i18ActiveEmb x) =
      (∏ i, x i) * (1 + ∑ i, x i) := by
  let y := mellinZeroExtend i18ActiveEmb x
  have he : facePointForLabel8 SetDCertI3.sdM18.1 y = y := by
    funext j
    unfold facePointForLabel8
    split_ifs with h
    · rfl
    · exact (mellinZeroExtend_off i18ActiveEmb x (mt (i18_label_active j).mp h)).symm
  have h := eval_retainFace8Terms SetDCertI3.sdM18.1 lpPolyLit y
  rw [he] at h
  have hr : retainFace8Terms SetDCertI3.sdM18.1 lpPolyLit =
      [([0,0,0,1,1,1,0,0,0],1), ([0,0,0,1,1,2,0,0,0],1),
        ([0,0,0,1,2,1,0,0,0],1), ([0,0,0,2,1,1,0,0,0],1)] := by
    decide +kernel
  rw [lpPoly_eq_lit, ← h, hr]
  have h3 : y 3 = x 0 := mellinZeroExtend_apply i18ActiveEmb x 0
  have h4 : y 4 = x 1 := mellinZeroExtend_apply i18ActiveEmb x 1
  have h5 : y 5 = x 2 := mellinZeroExtend_apply i18ActiveEmb x 2
  simp only [NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ, Fin.sum_univ_succ]
  norm_num [h3, h4, h5]
  ring

private theorem lpIntegrand_i18_active (ν : Fin 3 → ℂ) (d : ℂ)
    {x : Fin 3 → ℝ} (hx : x ∈ posOrthant 3) :
    lpIntegrand (fun y => lpPoly.eval (mellinZeroExtend i18ActiveEmb y)) ν d x =
      orthantSumWeight (fun i => ν i - d / 2) (d / 2) x := by
  have h := mem_posOrthant.mp hx
  unfold lpIntegrand orthantSumWeight
  dsimp only
  rw [i18_active_poly, cpow_ofReal_mul (Finset.prod_nonneg fun i _ => (h i).le)
    (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (h i).le))]
  rw [show (↑(∏ i, x i) : ℂ) ^ (-(d / 2)) = ∏ i, (x i : ℂ) ^ (-(d / 2)) by
    rw [show ∀ (s : Finset (Fin 3)),
        ((∏ i ∈ s, x i : ℝ) : ℂ) ^ (-(d / 2)) =
          ∏ i ∈ s, (x i : ℂ) ^ (-(d / 2)) from by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s hi ih =>
            rw [Finset.prod_insert hi, Finset.prod_insert hi,
              cpow_ofReal_mul (h i).le (Finset.prod_nonneg fun j _ => (h j).le), ih]]]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr (h i).ne')]
  congr 1
  ring

private theorem lpIntegral_i18_active (ν : Fin 3 → ℂ) (d : ℂ)
    (hn : ∀ i, 0 < (ν i - d / 2).re)
    (hd : 0 < (d / 2 - ∑ i, (ν i - d / 2)).re) :
    LPConvergent (fun x => lpPoly.eval (mellinZeroExtend i18ActiveEmb x)) ν d ∧
      lpIntegral (fun x => lpPoly.eval (mellinZeroExtend i18ActiveEmb x)) ν d =
        (∏ i, Gamma (ν i - d / 2)) * Gamma (d / 2 - ∑ i, (ν i - d / 2)) / Gamma (d / 2) := by
  obtain ⟨hI, he⟩ := integral_posOrthant_sum_power _ _ hn hd
  exact ⟨hI.congr_fun (fun _ hx => (lpIntegrand_i18_active ν d hx).symm)
      (measurableSet_posOrthant 3),
    (setIntegral_congr_fun (measurableSet_posOrthant 3)
      (fun _ hx => lpIntegrand_i18_active ν d hx)).trans he⟩

private noncomputable def i18ActiveSlope (j : Fin 9) : ℕ := if 0 < i18Label j then 5 else 0

private theorem i18_active_pos (x : Fin 3 → ℝ) (hx : x ∈ posOrthant 3) :
    0 < lpPoly.eval (mellinZeroExtend i18ActiveEmb x) := by
  rw [i18_active_poly]
  exact mul_pos (Finset.prod_pos fun i _ => mem_posOrthant.mp hx i)
    (add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun i _ => (mem_posOrthant.mp hx i).le))

private theorem i18_slope_on_active (i : Fin 3) : i18ActiveSlope (i18ActiveEmb i) = 5 := by
  simp [i18ActiveSlope, i18_label_on_active]

private theorem i18_active_converges (b : Fin 3 → ℝ) (c : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + (i18ActiveSlope (i18ActiveEmb i) : ℝ) * l.re - 1)) *
        lpPoly.eval (mellinZeroExtend i18ActiveEmb x) ^ (-(c + (4 : ℕ) * l.re)))
      (posOrthant 3) := by
  have H := Filter.eventually_all.mpr fun i : Fin 3 => eventually_re_gt (c - b i)
  filter_upwards [H, eventually_re_gt ((∑ i, b i) - 4 * c)] with l hl hl'
  let ν (i : Fin 3) : ℂ := ((b i + 5 * l.re : ℝ) : ℂ)
  let d : ℂ := ((2 * (c + 4 * l.re) : ℝ) : ℂ)
  have he : d / 2 = ((c + 4 * l.re : ℝ) : ℂ) := by push_cast [d]; ring
  have hn (i : Fin 3) : 0 < (ν i - d / 2).re := by
    rw [he]
    simp only [ν, sub_re, ofReal_re]
    linarith [hl i]
  have hd : 0 < (d / 2 - ∑ i, (ν i - d / 2)).re := by
    rw [he]
    simp only [ν, sub_re, re_sum, ofReal_re, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    norm_num [mul_re, add_re]
    linarith
  have hM : Measurable (fun x => lpPoly.eval (mellinZeroExtend i18ActiveEmb x)) :=
    by simp_rw [i18_active_poly]; fun_prop
  have h := (lpIntegral_i18_active ν d hn hd).1
  rw [lpConvergent_iff_re hM i18_active_pos, ← div_ofNat_re, he] at h
  simpa only [ν, ofReal_re, i18_slope_on_active, Nat.cast_ofNat] using h

private noncomputable def i18GammaLine (d l : ℂ) : ℂ :=
  Gamma (1 + 5 * l - lineD 4 d l / 2) ^ 3 *
    Gamma (2 * lineD 4 d l - 3 * (1 + 5 * l)) / Gamma (lineD 4 d l / 2)

private theorem meromorphicOn_i18GammaLine (d : ℂ) :
    MeromorphicOn (i18GammaLine d) TwoLoopSESector.halfPlane := by
  intro l _
  have hG {f : ℂ → ℂ} (hf : AnalyticAt ℂ f l) : MeromorphicAt (fun z => Gamma (f z)) l :=
    (Meromorphic.Gamma _).comp_analyticAt hf
  unfold i18GammaLine lineD
  exact ((hG (by fun_prop)).pow 3 |>.fun_mul (hG (by fun_prop))).fun_div (hG (by fun_prop))

private theorem continuousAt_i18GammaLine {d : ℂ} (hd : Irr d) :
    ContinuousAt (i18GammaLine d) 0 := by
  have hG {f : ℂ → ℂ} (hf : ContinuousAt f 0) (hn : ∀ k : ℕ, f 0 ≠ -(k : ℂ)) :
      ContinuousAt (fun z => Gamma (f z)) 0 :=
    (differentiableAt_Gamma _ hn).continuousAt.comp hf
  have h1 : ContinuousAt (fun l => Gamma (1 + 5 * l - lineD 4 d l / 2)) 0 := by
    apply hG (by unfold lineD; fun_prop)
    intro k hk
    simp only [lineD, mul_zero, add_zero] at hk
    apply hd (2 + 2 * k)
    push_cast
    linear_combination -2 * hk
  have h2 : ContinuousAt (fun l => Gamma (2 * lineD 4 d l - 3 * (1 + 5 * l))) 0 := by
    apply hG (by unfold lineD; fun_prop)
    intro k hk
    simp only [lineD, mul_zero, add_zero, mul_one] at hk
    apply hd ((3 - k) / 2)
    push_cast
    linear_combination hk / 2
  have h3 : ContinuousAt (fun l => (Gamma (lineD 4 d l / 2))⁻¹) 0 :=
    (TwoLoopSESector.analyticAt_inv_Gamma_comp (by unfold lineD; fun_prop)).continuousAt
  have h4 : ContinuousAt (fun l => Gamma (1 + 5 * l - lineD 4 d l / 2) ^ 3) 0 := h1.pow 3
  exact (h4.fun_mul h2).fun_mul h3

private theorem eventually_i18GammaLine_eq (d : ℂ) :
    ∀ᶠ l in atRe, i18GammaLine d l =
      lpIntegral (fun x => lpPoly.eval (mellinZeroExtend i18ActiveEmb x))
        (lineNu (i18ActiveSlope ∘ i18ActiveEmb) (i18Label ∘ i18ActiveEmb) l) (lineD 4 d l) := by
  have hν (l : ℂ) :
      lineNu (i18ActiveSlope ∘ i18ActiveEmb) (i18Label ∘ i18ActiveEmb) l =
        fun _ => 1 + 5 * l := by
    funext i
    norm_num [lineNu, i18_slope_on_active, i18_label_on_active]
  have hD (l : ℂ) : (lineD 4 d l).re / 2 = d.re / 2 + 4 * l.re := by
    norm_num [lineD, mul_re, add_re]
    ring
  filter_upwards [eventually_re_gt (d.re / 2 - 1), eventually_re_gt (3 - 2 * d.re)] with l h1 h2
  rw [hν, (lpIntegral_i18_active _ _ ?_ ?_).2]
  · have hsum : lineD 4 d l / 2 - ∑ i : Fin 3, (1 + 5 * l - lineD 4 d l / 2) =
        2 * lineD 4 d l - 3 * (1 + 5 * l) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    simp only [i18GammaLine, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsum]
  · intro i
    norm_num [sub_re, add_re, mul_re, div_ofNat_re, hD]
    linarith
  · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    norm_num [sub_re, mul_re, add_re, div_ofNat_re, hD]
    linarith

/-- At the I₁₈ label the continued value is the cube of the unit tadpole. -/
theorem val8_sdM18_eq_tadpole {d : ℂ} (hd : Irr d) :
    val8 (toVec 9 SetDCertI3.sdM18.1) d = Gamma (1 - d / 2) ^ 3 := by
  obtain ⟨K, σ, hg⟩ := exists_equiv_mellinActiveEmb8 i18ActiveEmb (fun i hi => by
    have := congrArg Fin.val hi
    change i.val + 3 = 8 at this
    omega)
  have h0 : ∀ i : Fin 9, 0 ≤ i18Label i := by decide +kernel
  have h8 : i18Label 8 = 0 := by decide +kernel
  have hlin : face8HasLinearTerms SetDCertI3.sdM18.1 = true := by decide +kernel
  have hnon (i : Fin 9) : i18Label i ≠ -1 := by have := h0 i; omega
  obtain ⟨J, hMer, hCont, hVal, hFar⟩ := exists_mellinActiveLine_val8 σ i18Label none
    (by intro i; have := h0 i; omega) (by intro i; simp [hnon i]) h8.le hd
    i18ActiveSlope 4 (by decide) i18ActiveEmb hg i18_label_active i18_active_pos
    (face8_linear_witness _ hlin _ i18_label_active)
    (fun j hj => by simp [i18ActiveSlope, mt (i18_label_active j).mpr hj]) i18_active_converges
  have hEq : J =ᶠ[atRe] i18GammaLine d := by
    filter_upwards [hFar, eventually_i18GammaLine_eq d] with l h1 h2
    rw [h2, h1]
    simp only [Option.toList_none, powFamily_nil, NPoly.eval_toMv, id, lpIntegral,
      lpIntegrand, mellinWeightIter]
  have hJ := tendsto_nhds_unique
    ((hCont.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsNE_of_atRe hMer (meromorphicOn_i18GammaLine d) hEq zero_mem_halfPlane))
    ((continuousAt_i18GammaLine hd).tendsto.mono_left nhdsWithin_le_nhds)
  have hS : ∑ i : Fin 9, i18Label i = 3 := by decide +kernel
  have hP (i : Fin 9) : max 1 (i18Label i) = 1 := by fin_cases i <;> decide +kernel
  have hs : ∑ i : Fin 9, (i18Label i : ℂ) = 3 := by exact_mod_cast hS
  have hD : Gamma (d / 2) ≠ 0 := Gamma_ne_zero fun k hk => by
    apply hd (-2 * k)
    push_cast
    linear_combination 2 * hk
  have hS' : Gamma (2 * d - 3) ≠ 0 := Gamma_ne_zero fun k hk => by
    apply hd ((3 - k) / 2)
    push_cast
    linear_combination hk / 2
  change val8 i18Label d = _
  rw [hVal, hJ, mellinActiveFactor8, i18GammaLine, hs]
  simp only [Option.toList_none, List.length_nil, pow_zero, one_mul, hP, Int.cast_one,
    Gamma_one, inv_one, Finset.prod_const_one, lineD, mul_zero, add_zero, mul_one]
  rw [mul_comm (2 : ℂ) d] at hS'
  field_simp [hD, hS']

/-- The normalized continued value agrees with LR96's I₁₈ near the puncture. -/
theorem setDMasterI18_eq_val8Normalized_of_irr {ε : ℂ}
    (hd : Irr (4 - 2 * ε)) :
    setDMasterI18 ε = setDVal8Normalized SetDCertI3.sdM18.1 ε := by
  unfold setDMasterI18 setDVal8Normalized lr96I18 lr96C
  rw [val8_sdM18_eq_tadpole hd, lr96LoopFactor_four_sub]
  have ht : tadpole 1 1 (4 - 2 * ε) = Gamma (1 - (4 - 2 * ε) / 2) := by
    simp [tadpole]
  rw [ht, mul_pow, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

/-- The normalized continued value agrees with LR96's I₁₈ near the puncture. -/
theorem setDMasterI18_eq_val8Normalized_of_nonreal {ε : ℂ}
    (him : ε.im ≠ 0) :
    setDMasterI18 ε = setDVal8Normalized SetDCertI3.sdM18.1 ε :=
  setDMasterI18_eq_val8Normalized_of_irr (irr_dim him)

end QED.ThreeLoopD
