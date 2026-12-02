/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2TriLog
import QED.ThreeLoopD.SetDMastersI5C1Kx
import QED.Polylog.ExtraIntegrals
import QED.Polylog.Deriv

/-!
# Polylogarithm primitives of the inner triangle log moments

Polarization replaces the product of `log (1 - u)` and
`log (1 + αu)` by a squared logarithm of `(1 - u)/(1 + αu)`.
Its primitive uses the same dilogarithm and trilogarithm as the other
logarithmic terms.
-/

public section

open Set Real Filter Topology MeasureTheory QED.Polylog

namespace QED.ThreeLoopD

/-- The triangle logarithm in the Möbius variable with fixed coefficients. -/
@[expose] noncomputable def i5C2TriWeight (a C u : ℝ) : ℝ :=
  C + log (1 - u) + 3 * log (1 + a * u) - 2 * log u

/-- The part of the linear log-moment primitive independent of its constant shift. -/
@[expose] noncomputable def i5C2WeightPrim1 (a u : ℝ) : ℝ :=
  -Li₂ u - 3 * i5C2NegLi2 (a * u) - log u ^ 2

/-- A primitive of the first triangle log moment. -/
@[expose] noncomputable def i5C2TriMom1Prim (a C u : ℝ) : ℝ :=
  C * log u + i5C2WeightPrim1 a u

/-- A dilogarithmic and trilogarithmic primitive of the squared real logarithm. -/
@[expose] noncomputable def i5C2TriSquareF (v : ℝ) : ℝ :=
  log v ^ 2 * log (1 - v) + 2 * log v * Li₂ v - 2 * Li₃ v

/-- The squared-log primitive for the ratio in the triangle substitution. -/
@[expose] noncomputable def i5C2TriSquareR (a v : ℝ) : ℝ :=
  i5C2TriSquareF v - log v ^ 2 * log (1 + a * v) -
    2 * log v * i5C2NegLi2 (a * v) + 2 * i5C2NegLi3 (a * v)

/-- The squared-log primitive for the reciprocal in the triangle substitution. -/
@[expose] noncomputable def i5C2TriSquareP (v : ℝ) : ℝ :=
  i5C2TriSquareF v - log v ^ 3 / 3

/-- A primitive of the second triangle log moment. -/
@[expose] noncomputable def i5C2TriMom2Prim (a C u : ℝ) : ℝ :=
  C ^ 2 * log u + 2 * C * i5C2WeightPrim1 a u +
    4 * i5C2TriSquareF (1 - u) + 12 * i5C2TriSquareP (1 / (1 + a * u)) -
    3 * i5C2TriSquareR a ((1 - u) / (1 + a * u)) + 4 / 3 * log u ^ 3 -
    4 * (-log u * Li₂ u + Li₃ u) - 12 * (-log u * i5C2NegLi2 (a * u) + i5C2NegLi3 (a * u))

private theorem hasDerivAt_i5C2TriNegLi2_mul {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun v => i5C2NegLi2 (a * v)) (-log (1 + a * u) / u) u := by
  have h := (hasDerivAt_i5C2NegLi2 (mul_pos ha hu)).comp u ((hasDerivAt_id' u).const_mul a)
  exact h.congr_deriv (by field_simp)

private theorem hasDerivAt_i5C2TriNegLi3_mul {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun v => i5C2NegLi3 (a * v)) (i5C2NegLi2 (a * u) / u) u := by
  have h := (hasDerivAt_i5C2NegLi3 (mul_pos ha hu)).comp u ((hasDerivAt_id' u).const_mul a)
  exact h.congr_deriv (by field_simp)

private theorem hasDerivAt_i5C2WeightPrim1 {a u : ℝ} (ha : 0 < a) (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i5C2WeightPrim1 a)
      ((log (1 - u) + 3 * log (1 + a * u) - 2 * log u) / u) u := by
  unfold i5C2WeightPrim1
  refine (((hasDerivAt_Li₂' hu).neg.sub ((hasDerivAt_i5C2TriNegLi2_mul ha hu.1).const_mul 3)).sub
    ((hasDerivAt_log hu.1.ne').pow 2)).congr_deriv ?_
  ring

/-- Derivative of the first log-moment primitive. -/
theorem hasDerivAt_i5C2TriMom1Prim {a u : ℝ} (ha : 0 < a) (hu : u ∈ Ioo (0 : ℝ) 1) (C : ℝ) :
    HasDerivAt (i5C2TriMom1Prim a C) (i5C2TriWeight a C u / u) u := by
  unfold i5C2TriMom1Prim i5C2TriWeight
  exact (((hasDerivAt_log hu.1.ne').const_mul C).add
    (hasDerivAt_i5C2WeightPrim1 ha hu)).congr_deriv (by ring)

private theorem hasDerivAt_i5C2TriSquareF {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i5C2TriSquareF (-log v ^ 2 / (1 - v)) v := by
  have hL := hasDerivAt_log hv.1.ne'
  have hv1 := (sub_pos.mpr hv.2).ne'
  have hM := ((hasDerivAt_id' v).const_sub 1).log hv1
  unfold i5C2TriSquareF
  have h := (((hL.pow 2).mul hM).add ((hL.mul (hasDerivAt_Li₂' hv)).const_mul 2)).sub
    ((hasDerivAt_Li₃' hv).const_mul 2)
  convert h using 1
  · funext v
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    ring
  · simp only [Pi.pow_apply]
    ring

private theorem hasDerivAt_i5C2TriSquareR {a v : ℝ}
    (ha : 0 < a) (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i5C2TriSquareR a) (-log v ^ 2 / (1 - v) - a * log v ^ 2 / (1 + a * v)) v := by
  have hv0 := hv.1
  have hL := hasDerivAt_log hv0.ne'
  have hM := (((hasDerivAt_id' v).const_mul a).const_add 1).log
    (show 1 + a * v ≠ 0 by positivity)
  have hN := hasDerivAt_i5C2TriNegLi2_mul ha hv0
  have hT := hasDerivAt_i5C2TriNegLi3_mul ha hv0
  unfold i5C2TriSquareR
  have h := (((hasDerivAt_i5C2TriSquareF hv).sub ((hL.pow 2).mul hM)).sub
    ((hL.mul hN).const_mul 2)).add (hT.const_mul 2)
  convert h using 1
  · funext v
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    ring
  · simp only [Pi.pow_apply]
    ring

private theorem hasDerivAt_i5C2TriSquare_minus {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v => i5C2TriSquareF (1 - v)) (log (1 - u) ^ 2 / u) u := by
  have hv : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h := (hasDerivAt_i5C2TriSquareF hv).comp u ((hasDerivAt_id' u).const_sub 1)
  exact h.congr_deriv (by rw [sub_sub_cancel]; ring)

private theorem hasDerivAt_i5C2TriSquare_plus {a u : ℝ}
    (ha : 0 < a) (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v => i5C2TriSquareP (1 / (1 + a * v))) (log (1 + a * u) ^ 2 / u) u := by
  have hu0 := hu.1
  have hA : 0 < 1 + a * u := by positivity
  have hp : 1 / (1 + a * u) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hA).2 (by linarith [mul_pos ha hu0])⟩
  have hv := (hasDerivAt_const u (1 : ℝ)).div
    (((hasDerivAt_id' u).const_mul a).const_add 1) hA.ne'
  unfold i5C2TriSquareP
  have h := ((hasDerivAt_i5C2TriSquareF hp).sub
    (((hasDerivAt_log hp.1.ne').pow 3).div_const 3)).comp u hv
  refine h.congr_deriv ?_
  rw [log_div one_ne_zero hA.ne', log_one, zero_sub, neg_sq,
    show 1 - 1 / (1 + a * u) = a * u / (1 + a * u) by field_simp; ring]
  norm_num
  field_simp
  ring

private theorem hasDerivAt_i5C2TriSquare_ratio {a u : ℝ}
    (ha : 0 < a) (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v => i5C2TriSquareR a ((1 - v) / (1 + a * v)))
      ((log (1 - u) - log (1 + a * u)) ^ 2 / u) u := by
  have hu0 := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hA : 0 < 1 + a * u := by positivity
  have hv : (1 - u) / (1 + a * u) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hA).2 (by linarith [mul_pos ha hu0])⟩
  have h := (hasDerivAt_i5C2TriSquareR ha hv).comp u
    (((hasDerivAt_id' u).const_sub 1).div
      (((hasDerivAt_id' u).const_mul a).const_add 1) hA.ne')
  refine h.congr_deriv ?_
  rw [log_div hu1.ne' hA.ne',
    show 1 - (1 - u) / (1 + a * u) = (1 + a) * u / (1 + a * u) by field_simp; ring,
    show 1 + a * ((1 - u) / (1 + a * u)) = (1 + a) / (1 + a * u) by field_simp; ring]
  have h1a : 1 + a ≠ 0 := by positivity
  field_simp
  ring

private theorem hasDerivAt_i5C2TriLog_prod_minus {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v => -log v * Li₂ v + Li₃ v) (log u * log (1 - u) / u) u := by
  refine ((((hasDerivAt_log hu.1.ne').neg.mul (hasDerivAt_Li₂' hu)).add
    (hasDerivAt_Li₃' hu)).congr_deriv ?_)
  simp only [Pi.neg_apply]
  ring

private theorem hasDerivAt_i5C2TriLog_prod_plus {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun v => -log v * i5C2NegLi2 (a * v) + i5C2NegLi3 (a * v))
      (log u * log (1 + a * u) / u) u := by
  refine ((((hasDerivAt_log hu.ne').neg.mul (hasDerivAt_i5C2TriNegLi2_mul ha hu)).add
    (hasDerivAt_i5C2TriNegLi3_mul ha hu)).congr_deriv ?_)
  simp only [Pi.neg_apply]
  ring

/-- Derivative of the second log-moment primitive. -/
theorem hasDerivAt_i5C2TriMom2Prim {a u : ℝ} (ha : 0 < a) (hu : u ∈ Ioo (0 : ℝ) 1) (C : ℝ) :
    HasDerivAt (i5C2TriMom2Prim a C) (i5C2TriWeight a C u ^ 2 / u) u := by
  have hL := hasDerivAt_log hu.1.ne'
  unfold i5C2TriMom2Prim i5C2TriWeight
  refine ((((((((hL.const_mul (C ^ 2)).add ((hasDerivAt_i5C2WeightPrim1 ha hu).const_mul
    (2 * C))).add ((hasDerivAt_i5C2TriSquare_minus hu).const_mul 4)).add
    ((hasDerivAt_i5C2TriSquare_plus ha hu).const_mul 12)).sub
    ((hasDerivAt_i5C2TriSquare_ratio ha hu).const_mul 3)).add
    ((hL.pow 3).const_mul (4 / 3))).sub ((hasDerivAt_i5C2TriLog_prod_minus hu).const_mul 4)).sub
    ((hasDerivAt_i5C2TriLog_prod_plus ha hu.1).const_mul 12)).congr_deriv ?_
  norm_num
  ring

private theorem i5C2_contOn_log_pow_mul {f : ℝ → ℝ} (n : ℕ)
    (hf : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0) (hfc : ContinuousOn f (Ico 0 1)) :
    ContinuousOn (fun v => log v ^ n * f v) (Ico 0 1) := by
  intro v hv
  rcases hv.1.eq_or_lt with he | hne
  · subst v
    have h : ContinuousWithinAt (fun v => log v ^ n * f v) (Ioi 0) 0 := by
      simpa only [ContinuousWithinAt, hf0, mul_zero] using i5C1_tendsto_log_pow_mul n hf hf0
    have he : insert (0 : ℝ) (Ioi 0) = Ici 0 := by ext x; simp [le_iff_eq_or_lt, eq_comm]
    exact (he ▸ h.insert).mono Ico_subset_Ici_self
  · exact ((continuousAt_log hne.ne').continuousWithinAt.pow n).mul (hfc v hv)

private theorem continuousOn_i5C2TriSquareF : ContinuousOn i5C2TriSquareF (Ico 0 1) := by
  have hc : Ico (0 : ℝ) 1 ⊆ Icc (-1) 1 := fun _ hx => ⟨by linarith [hx.1], hx.2.le⟩
  have hL : ContinuousOn (fun v : ℝ => log (1 - v)) (Ico 0 1) :=
    ContinuousOn.log (by fun_prop) fun _ hx => (sub_pos.mpr hx.2).ne'
  have hL' : DifferentiableAt ℝ (fun v : ℝ => log (1 - v)) 0 := by
    exact (((hasDerivAt_id' (0 : ℝ)).const_sub 1).log (by norm_num)).differentiableAt
  have h1 := i5C2_contOn_log_pow_mul 2 hL' (by norm_num) hL
  have h2 := i5C2_contOn_log_pow_mul 1 hasDerivAt_Li₂_zero.differentiableAt
    Li₂_zero (continuousOn_Li₂.mono hc)
  unfold i5C2TriSquareF
  convert (h1.add (h2.const_mul 2)).sub ((continuousOn_Li₃.mono hc).const_mul 2) using 1
  funext v
  simp only [Pi.add_apply, Pi.sub_apply, pow_one]
  ring

private theorem continuousOn_i5C2TriSquareR {a : ℝ} (ha : 0 < a) :
    ContinuousOn (i5C2TriSquareR a) (Ico 0 1) := by
  have hL : ContinuousOn (fun v : ℝ => log (1 + a * v)) (Ico 0 1) :=
    ContinuousOn.log (by fun_prop) fun _ hx => by have := hx.1; positivity
  have hL' : DifferentiableAt ℝ (fun v : ℝ => log (1 + a * v)) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add 1).log (by norm_num)).differentiableAt
  have h1 := i5C2_contOn_log_pow_mul 2 hL' (by norm_num) hL
  have hMap : MapsTo (fun v : ℝ => a * v) (Ico 0 1) (Ici 0) := fun _ hv => mul_nonneg ha.le hv.1
  have hz : DifferentiableAt ℝ (fun v => i5C2NegLi2 (a * v)) 0 := by
    have hd := (hasDerivAt_id' (0 : ℝ)).const_mul a
    have hA := (hd.const_add 1)
    have hB := hd.div hA (by norm_num)
    have h := hasDerivAt_Li₂_zero
    rw [← show a * (0 : ℝ) / (1 + a * 0) = 0 by norm_num] at h
    unfold i5C2NegLi2
    exact (((h.comp 0 hB).neg).sub (((hA.log (by norm_num)).pow 2).div_const 2)).differentiableAt
  have h2 := i5C2_contOn_log_pow_mul 1 hz (by simp [i5C2NegLi2_zero])
    (continuousOn_i5C2NegLi2.comp (by fun_prop) hMap)
  unfold i5C2TriSquareR
  have h := ((continuousOn_i5C2TriSquareF.sub h1).sub (h2.const_mul 2)).add
    ((continuousOn_i5C2NegLi3.comp (by fun_prop) hMap).const_mul 2)
  convert h using 1
  funext v
  simp only [Pi.add_apply, Pi.sub_apply, pow_one, Function.comp_apply]
  ring

private theorem continuousOn_i5C2TriSquareP : ContinuousOn i5C2TriSquareP (Ioo 0 1) := by
  unfold i5C2TriSquareP
  exact (continuousOn_i5C2TriSquareF.mono Ioo_subset_Ico_self).sub
    ((ContinuousOn.log continuousOn_id (fun _ hx => hx.1.ne')).pow 3 |>.div_const 3)

private theorem i5C2_triMom_continuous_pieces {a q : ℝ} (ha : 0 < a) (hq : q ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn log (Icc q 1) ∧ ContinuousOn Li₂ (Icc q 1) ∧
      ContinuousOn Li₃ (Icc q 1) ∧ ContinuousOn (fun u => i5C2NegLi2 (a * u)) (Icc q 1) ∧
      ContinuousOn (fun u => i5C2NegLi3 (a * u)) (Icc q 1) := by
  have hMap : MapsTo (fun u : ℝ => a * u) (Icc q 1) (Ici 0) :=
    fun _ hu => mul_nonneg ha.le (hq.1.le.trans hu.1)
  have hc : Icc q 1 ⊆ Icc (-1 : ℝ) 1 := fun _ hu => ⟨by linarith [hu.1, hq.1], hu.2⟩
  exact ⟨ContinuousOn.log continuousOn_id (fun _ h => (hq.1.trans_le h.1).ne'),
    continuousOn_Li₂.mono hc, continuousOn_Li₃.mono hc,
    continuousOn_i5C2NegLi2.comp (by fun_prop) hMap,
    continuousOn_i5C2NegLi3.comp (by fun_prop) hMap⟩

private theorem continuousOn_i5C2TriMom1Prim {a q : ℝ} (ha : 0 < a)
    (hq : q ∈ Ioo (0 : ℝ) 1) (C : ℝ) :
    ContinuousOn (i5C2TriMom1Prim a C) (Icc q 1) := by
  obtain ⟨hL, hD, _, hN, _⟩ := i5C2_triMom_continuous_pieces ha hq
  unfold i5C2TriMom1Prim i5C2WeightPrim1
  exact (hL.const_mul C).add (((hD.neg).sub (hN.const_mul 3)).sub (hL.pow 2))

private theorem continuousOn_i5C2TriMom2Prim {a q : ℝ} (ha : 0 < a)
    (hq : q ∈ Ioo (0 : ℝ) 1) (C : ℝ) :
    ContinuousOn (i5C2TriMom2Prim a C) (Icc q 1) := by
  obtain ⟨hL, hD, hT, hN, hNT⟩ := i5C2_triMom_continuous_pieces ha hq
  have hF : ContinuousOn (fun u => i5C2TriSquareF (1 - u)) (Icc q 1) :=
    continuousOn_i5C2TriSquareF.comp (by fun_prop) fun _ hu =>
      ⟨by linarith [hu.2], by linarith [hu.1, hq.1]⟩
  have hA : ∀ u ∈ Icc q 1, 0 < 1 + a * u := fun u hu => by
    have := hq.1.trans_le hu.1
    positivity
  have hP : ContinuousOn (fun u => i5C2TriSquareP (1 / (1 + a * u))) (Icc q 1) :=
    continuousOn_i5C2TriSquareP.comp (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun u hu => (hA u hu).ne') fun u hu => by
    have hu0 := hq.1.trans_le hu.1
    exact ⟨by positivity, (div_lt_one (hA u hu)).2 (by linarith [mul_pos ha hu0])⟩
  have hR : ContinuousOn (fun u => i5C2TriSquareR a ((1 - u) / (1 + a * u))) (Icc q 1) :=
    (continuousOn_i5C2TriSquareR ha).comp (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun u hu => (hA u hu).ne') fun u hu => by
    have hu0 := hq.1.trans_le hu.1
    exact ⟨div_nonneg (sub_nonneg.mpr hu.2) (hA u hu).le,
      (div_lt_one (hA u hu)).2 (by linarith [mul_pos ha hu0])⟩
  unfold i5C2TriMom2Prim i5C2WeightPrim1
  have p := ((hD.neg.sub (hN.const_mul 3)).sub (hL.pow 2)).const_mul (2 * C)
  have f := (((hL.const_mul (C ^ 2)).add p).add (hF.const_mul 4)).add (hP.const_mul 12)
  have g := ((f.sub (hR.const_mul 3)).add ((hL.pow 3).const_mul (4 / 3))).sub
    (((hL.neg.mul hD).add hT).const_mul 4)
  exact g.sub (((hL.neg.mul hN).add hNT).const_mul 12)

theorem i5C2_integrableOn_triInv {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun u : ℝ => 1 / u) (Ioo q 1) :=
  ((ContinuousOn.div continuousOn_const continuousOn_id
    fun _ hu => (hq.1.trans_le hu.1).ne').integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem i5C2_integrableOn_triMom2 {a q : ℝ} (ha : 0 < a) (hq : q ∈ Ioo (0 : ℝ) 1) (C : ℝ) :
    IntegrableOn (fun u => i5C2TriWeight a C u ^ 2 / u) (Ioo q 1) :=
  (intervalIntegral.integrableOn_deriv_of_nonneg (continuousOn_i5C2TriMom2Prim ha hq C)
    (fun _ hu => hasDerivAt_i5C2TriMom2Prim ha ⟨hq.1.trans hu.1, hu.2⟩ C)
    fun _ hu => div_nonneg (sq_nonneg _) (hq.1.trans hu.1).le).mono_set Ioo_subset_Ioc_self

theorem i5C2_integrableOn_triMom1 {a q : ℝ} (ha : 0 < a) (hq : q ∈ Ioo (0 : ℝ) 1) (C : ℝ) :
    IntegrableOn (fun u => i5C2TriWeight a C u / u) (Ioo q 1) := by
  refine Integrable.mono' ((i5C2_integrableOn_triMom2 ha hq C).add (i5C2_integrableOn_triInv hq))
    (show Measurable (fun u => i5C2TriWeight a C u / u) by
      unfold i5C2TriWeight
      fun_prop).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_
  have hu0 := hq.1.trans hu.1
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos hu0, Pi.add_apply, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hu0.le
  rw [← sq_abs]
  nlinarith [sq_nonneg (|i5C2TriWeight a C u| - 1)]

/-- Definite integral of the first triangle log moment. -/
theorem i5C2_integral_triMom1 {a q : ℝ} (ha : 0 < a) (hq : q ∈ Ioo (0 : ℝ) 1) (C : ℝ) :
    (∫ u in Ioo q 1, i5C2TriWeight a C u / u) =
      i5C2TriMom1Prim a C 1 - i5C2TriMom1Prim a C q := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq.2.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.2.le
    (continuousOn_i5C2TriMom1Prim ha hq C)
    (fun _ hu => hasDerivAt_i5C2TriMom1Prim ha ⟨hq.1.trans hu.1, hu.2⟩ C)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq.2.le).2
      ((integrableOn_Ioc_iff_integrableOn_Ioo).2 (i5C2_integrableOn_triMom1 ha hq C)))

/-- Definite integral of the second triangle log moment. -/
theorem i5C2_integral_triMom2 {a q : ℝ} (ha : 0 < a) (hq : q ∈ Ioo (0 : ℝ) 1) (C : ℝ) :
    (∫ u in Ioo q 1, i5C2TriWeight a C u ^ 2 / u) =
      i5C2TriMom2Prim a C 1 - i5C2TriMom2Prim a C q := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq.2.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.2.le
    (continuousOn_i5C2TriMom2Prim ha hq C)
    (fun _ hu => hasDerivAt_i5C2TriMom2Prim ha ⟨hq.1.trans hu.1, hu.2⟩ C)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq.2.le).2
      ((integrableOn_Ioc_iff_integrableOn_Ioo).2 (i5C2_integrableOn_triMom2 ha hq C)))

end QED.ThreeLoopD
