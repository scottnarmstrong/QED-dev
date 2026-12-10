/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterHarmonicModel
public import QED.Polylog.HPLRegular
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic
import QED.Polylog.HPLLowWeight

/-!
# Set (e), master I₄: harmonic regularization of the fixed model

The shuffle expansion in the single word at one is a logarithmic
expansion in the endpoint distance. Its constant term agrees
with the reciprocal Chen transport value.
-/

@[expose] public section

open Set Real Filter Topology Polynomial QED.Polylog.HPL

namespace QED.ThreeLoopE

private theorem i4_endpoint_one_sub_right :
    Tendsto (fun u : ℝ => 1 - u) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have H : ContinuousAt (fun u : ℝ => 1 - u) 0 :=
      continuousAt_const.sub continuousAt_id
    simpa only [sub_zero] using H.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact sub_lt_self 1 hx

private theorem i4_model_hpl_has_expansion (w : List Letter) :
    ∃ P : Polynomial ℝ, I4OuterLogExpansion (𝓝[>] 0) (fun u => hpl w (1 - u)) P := by
  have ha : Letter.zero ≠ .one := by decide
  have hno (e : Letter) : i4ReciprocalCoordinate i4OuterHarmonicRoot .zero .one e
      ∉ Ioo 0 1 := by
    cases e <;> norm_num [i4ReciprocalCoordinate, i4OuterHarmonicRoot, mem_Ioo]
  obtain ⟨P, _, hP⟩ := i4_reciprocal_word_right_expansion
    i4_outer_harmonic_root_injective ha hno w
  refine ⟨C (i4OuterHarmonicWordSign w) * P, ?_⟩
  refine i4_outer_log_expansion_congr
    (i4_outer_log_expansion_mul_const hP (i4OuterHarmonicWordSign w)) ?_
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [i4_outer_harmonic_model_word, ← mul_assoc, i4_outer_harmonic_word_sign_square, one_mul]

private theorem i4_collapse_log_expansion {F : ℝ → ℝ} {a : ℝ} {P : Polynomial ℝ}
    (hF : Tendsto F (𝓝[>] 0) (𝓝 a)) (hP : I4OuterLogExpansion (𝓝[>] 0) F P) :
    I4OuterLogExpansion (𝓝[>] 0) F (C a) := by
  have hR : Tendsto (fun x => F x - P.eval (log x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [pow_zero, mul_one] using hP 0
  have hV : Tendsto (fun x => P.eval (log x)) (𝓝[>] 0) (𝓝 a) := by
    simpa only [sub_sub_cancel, sub_zero] using hF.sub hR
  have hdeg : P.degree ≤ 0 := by
    by_contra! h
    exact (not_tendsto_atTop_of_tendsto_nhds hV.abs)
      ((Polynomial.abs_tendsto_atBot P h).comp tendsto_log_nhdsGT_zero)
  have he := i4_outer_finite_part_eq tendsto_log_nhdsGT_zero hF hP
  rwa [P.eq_C_of_degree_le_zero hdeg, ← he] at hP

private theorem i4_hpl_at_right_convergent {w : List Letter} (h : w.head? ≠ some .one) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => hpl w (1 - u)) (C (hpl w 1)) := by
  obtain ⟨P, hP⟩ := i4_model_hpl_has_expansion w
  exact i4_collapse_log_expansion
    ((tendsto_hpl_of_head_ne_one h).comp i4_endpoint_one_sub_right) hP

private theorem i4_hpl_reg_expansion_sum (L : List (ℚ × ℕ × List Letter))
    (hL : ∀ t ∈ L, t.2.2.head? ≠ some .one) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => evalExp (-log u) (hpl · (1 - u)) L)
      ((L.map fun t => C ((t.1 : ℝ) * hpl t.2.2 1) * (-X) ^ t.2.1).sum) := by
  induction L with
  | nil =>
    simpa [evalExp] using i4_outer_log_expansion_const (𝓝[>] 0) 0
  | cons t L ih =>
    have h₀ := i4_hpl_at_right_convergent (hL t List.mem_cons_self)
    have h₁ := i4_outer_log_expansion_mul
      (i4_outer_log_expansion_mul_const
        (i4_outer_log_expansion_pow
          (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_log (𝓝[>] 0)) (-1))
          t.2.1) (t.1 : ℝ)) h₀
    have h₂ := i4_outer_log_expansion_add h₁
      (ih fun a ha => hL a (List.mem_cons_of_mem _ ha))
    have hP : C (t.1 : ℝ) * (C (-1) * X) ^ t.2.1 * C (hpl t.2.2 1) =
        C ((t.1 : ℝ) * hpl t.2.2 1) * (-X) ^ t.2.1 := by
      rw [C_mul, map_neg, map_one, neg_one_mul]
      ring
    rw [hP] at h₂
    simpa only [evalExp, List.map_cons, List.sum_cons, mul_assoc, neg_one_mul] using h₂

theorem i4_outer_hpl_reg_log_expansion (w : List Letter) :
    ∃ P : Polynomial ℝ, P.coeff 0 = hplReg w ∧
      I4OuterLogExpansion (𝓝[>] 0) (fun u => hpl w (1 - u)) P := by
  let L := regExpandWord w
  refine ⟨(L.map fun t => C ((t.1 : ℝ) * hpl t.2.2 1) * (-X) ^ t.2.1).sum, ?_, ?_⟩
  · rw [coeff_zero_eq_eval_zero, eval_listSum, hplReg, evalExp, List.map_map]
    congr 1
    congr 1
    funext t
    simp only [Function.comp_apply, eval_mul, eval_C, eval_pow, eval_neg, eval_X, neg_zero]
    ring
  · refine i4_outer_log_expansion_congr
      (i4_hpl_reg_expansion_sum L (fun _ => head_ne_one_of_mem_regExpandWord w)) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hx : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩
    rw [hpl_eq_regExpand w hx, hpl_one hx, sub_sub_cancel]

theorem i4_outer_harmonic_endpoint_eq_reg (w : List Letter) :
    i4ReciprocalEndpointWord i4OuterHarmonicRoot .zero .one w =
      i4OuterHarmonicWordSign w * hplReg w := by
  have ha : Letter.zero ≠ .one := by decide
  have hno (e : Letter) : i4ReciprocalCoordinate i4OuterHarmonicRoot .zero .one e
      ∉ Ioo 0 1 := by
    cases e <;> norm_num [i4ReciprocalCoordinate, i4OuterHarmonicRoot, mem_Ioo]
  obtain ⟨P, hp, hP⟩ := i4_reciprocal_word_right_expansion
    i4_outer_harmonic_root_injective ha hno w
  obtain ⟨Q, hq, hQ⟩ := i4_outer_hpl_reg_log_expansion w
  have hR := i4_outer_log_expansion_mul_const hQ (i4OuterHarmonicWordSign w)
  have he : (fun u => i4ReciprocalWord i4OuterHarmonicRoot .zero .one w (1 - u)) =ᶠ[𝓝[>] 0]
      (fun u => i4OuterHarmonicWordSign w * hpl w (1 - u)) :=
    Eventually.of_forall fun _ => i4_outer_harmonic_model_word _ _
  have hx := i4_outer_log_expansion_sub (i4_outer_log_expansion_congr hP he) hR
  have hx' := i4_outer_log_expansion_congr hx (Eventually.of_forall fun _ => sub_self _)
  have hz := i4_outer_finite_part_eq tendsto_log_nhdsGT_zero tendsto_const_nhds hx'
  rw [coeff_sub, mul_coeff_zero, coeff_C_zero, hp, hq, eq_comm, sub_eq_zero] at hz
  exact hz

end QED.ThreeLoopE

end
