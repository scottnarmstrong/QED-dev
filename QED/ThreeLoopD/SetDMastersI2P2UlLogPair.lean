/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QED.Polylog.ParamHPL
public import QED.TwoLoop.UnitXCloseDilog
public import QED.Polylog.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Products of affine logarithms in the angular integral

Integrating one logarithm by parts reduces a pair of distinct affine
logarithms to a dilogarithm with an affine argument. The primitive
extends continuously to both logarithmic singularities bounding the
integration interval.
-/

public section

open Set Real MeasureTheory Filter Topology QED.Polylog QED.TwoLoop.UnitXClose
open scoped Interval

namespace QED.ThreeLoopD

private theorem i2P2Ul_square_log_unit :
    IntervalIntegrable (fun x : ℝ => log x ^ 2) volume (-1) 1 := by
  have hp : IntervalIntegrable (fun x : ℝ => log x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (by
      simpa only [sq_abs] using ParamHPL.integrableOn_abs_log_pow_Ioo 2)
  have hn := (IntervalIntegrable.iff_comp_neg (by simp)).mp hp
  have hn' : IntervalIntegrable (fun x : ℝ => log x ^ 2) volume (-1) 0 := by
    simpa only [log_neg_eq_log, neg_zero] using hn.symm
  exact hn'.trans hp

theorem intervalIntegrable_i2P2Ul_log_sq (a l r : ℝ) :
    IntervalIntegrable (fun x => log (x-a)^2) volume l r := by
  let R := max |l-a| |r-a| + 1
  have hR : 0 < R := by
    unfold R
    linarith [(abs_nonneg (l-a)).trans (le_max_left |l-a| |r-a|)]
  have he (x : ℝ) (hx : x ≠ 0) : log (x * R) ^ 2 =
      log x ^ 2 + (2 * log R) * log x + log R ^ 2 := by
    rw [log_mul hx hR.ne']
    ring
  have hq : IntervalIntegrable (fun x : ℝ => log (x * R) ^ 2) volume (-1) 1 := by
    have H := (i2P2Ul_square_log_unit.add
      ((intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).const_mul (2 * log R))).add
      (intervalIntegrable_const (c := log R ^ 2))
    have hne : ∀ᵐ x ∂volume.restrict (Ι (-1 : ℝ) 1), x ≠ 0 :=
      ae_restrict_of_ae (by simp [ae_iff])
    exact H.congr_ae (hne.mono fun x hx => (he x hx).symm)
  have hq' := hq.comp_mul_right (c := R⁻¹)
  have hI : IntervalIntegrable (fun x : ℝ => log x ^ 2) volume (-R) R := by
    have hx (x : ℝ) : x * R⁻¹ * R = x := by rw [mul_assoc, inv_mul_cancel₀ hR.ne', mul_one]
    simpa only [div_inv_eq_mul, neg_one_mul, one_mul, hx] using hq'
  have hl : l - a ∈ Icc (-R) R := by
    unfold R
    exact ⟨by linarith [neg_abs_le (l-a), le_max_left |l-a| |r-a|],
      by linarith [le_abs_self (l-a), le_max_left |l-a| |r-a|]⟩
  have hr : r - a ∈ Icc (-R) R := by
    unfold R
    exact ⟨by linarith [neg_abs_le (r-a), le_max_right |l-a| |r-a|],
      by linarith [le_abs_self (r-a), le_max_right |l-a| |r-a|]⟩
  have H := hI.mono_set (show [[l-a, r-a]] ⊆ [[-R, R]] from by
    rw [uIcc_of_le (by linarith : -R ≤ R)]
    exact uIcc_subset_Icc hl hr)
  simpa only [sub_add_cancel] using H.comp_sub_right a

theorem intervalIntegrable_i2P2Ul_log_pair (a b l r : ℝ) :
    IntervalIntegrable (fun x => log (x-a)*log (x-b)) volume l r := by
  have hi := ((intervalIntegrable_i2P2Ul_log_sq a l r).add
    (intervalIntegrable_i2P2Ul_log_sq b l r)).const_mul (1/2)
  refine hi.mono_fun (by fun_prop : Measurable
    (fun x : ℝ => log (x-a)*log (x-b))).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  change ‖log (x-a)*log (x-b)‖ ≤ ‖(1/2 : ℝ) * (log (x-a)^2 + log (x-b)^2)‖
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (show 0 ≤ (1/2 : ℝ) * (log (x-a)^2 + log (x-b)^2) by positivity),
    abs_mul]
  have h := sq_nonneg (|log (x-a)| - |log (x-b)|)
  rw [sub_sq, sq_abs, sq_abs] at h
  linarith

/-- Dilogarithm on the real half-line up to and including one. -/
@[expose] noncomputable def i2P2Ul_dilog (x : ℝ) : ℝ :=
  if x = 1 then π^2/6 else dilogI x

theorem i2P2Ul_dilog_le_eq {x : ℝ} (hx : -1 < x) (h1 : x ≤ 1) :
    i2P2Ul_dilog x = Li₂ x := by
  rcases h1.eq_or_lt with rfl | h
  · simp [i2P2Ul_dilog, Li₂_one]
  · rw [i2P2Ul_dilog, ite_eq_right h.ne, dilogI_eq_Li₂ ⟨hx, h⟩]

private theorem continuousOn_i2P2Ul_dilog : ContinuousOn i2P2Ul_dilog (Iic 1) := by
  intro x (hx : x ≤ 1)
  rcases hx.eq_or_lt with rfl | hx
  · have hc := continuousOn_Li₂ 1 (right_mem_Icc.mpr (by norm_num))
    have hE : Icc (-1 : ℝ) 1 ∈ 𝓝[Iic 1] 1 := by
      have hh : Ioi (-1 : ℝ) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds (by norm_num)
      exact mem_of_superset (inter_mem (nhdsWithin_le_nhds hh) self_mem_nhdsWithin)
        (fun y hy => ⟨hy.1.le, hy.2⟩)
    have hsub : ∀ᶠ y in 𝓝[Iic 1] 1, y ∈ Ioi (-1 : ℝ) ∩ Iic 1 :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))) self_mem_nhdsWithin
    have hf := hc.mono_of_mem_nhdsWithin hE
    have hg : i2P2Ul_dilog =ᶠ[𝓝[Iic 1] 1] Li₂ :=
      hsub.mono (fun y hy => i2P2Ul_dilog_le_eq hy.1 hy.2)
    rw [ContinuousWithinAt, i2P2Ul_dilog_le_eq (by norm_num) le_rfl]
    exact hf.tendsto.congr' hg.symm
  · have hf := (hasDerivAt_dilogI hx).continuousAt.continuousWithinAt (s := Iic 1)
    rw [ContinuousWithinAt, i2P2Ul_dilog, ite_eq_right hx.ne]
    apply hf.tendsto.congr'
    have he : ∀ᶠ y in 𝓝[Iic 1] x, y ∈ Iio (1 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds hx)
    exact he.mono (fun y hy => by
      rw [i2P2Ul_dilog, ite_eq_right (show y < 1 from hy).ne])

@[expose] noncomputable def i2P2Ul_logAffine (a x : ℝ) : ℝ :=
  (x-a) * (log (x-a) - 1)

private theorem continuous_i2P2Ul_logAffine (a : ℝ) :
    Continuous (i2P2Ul_logAffine a) := by
  have h : Continuous fun x : ℝ => x-a := by fun_prop
  convert (continuous_mul_log.comp h).sub h using 1
  funext x
  unfold i2P2Ul_logAffine
  simp only [Function.comp_apply, Pi.sub_apply]
  ring

private theorem hasDerivAt_i2P2Ul_logAffine {a x : ℝ} (hx : x ≠ a) :
    HasDerivAt (i2P2Ul_logAffine a) (log (x-a)) x := by
  have h := (hasDerivAt_id' x).sub_const a
  have hl := (h.log (sub_ne_zero.mpr hx)).sub_const 1
  refine (h.mul hl).congr_deriv ?_
  simp only [one_mul]
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hx)]
  ring

/-- Primitive of the product of two distinct affine logarithms. -/
@[expose] noncomputable def i2P2Ul_logPairPrim (a b x : ℝ) : ℝ :=
  (i2P2Ul_logAffine a x - i2P2Ul_logAffine a b) * log (x-b) -
    i2P2Ul_logAffine a x + x + (b-a) * i2P2Ul_dilog ((x-b)/(a-b))

private theorem continuous_i2P2Ul_affine_mul_log {a b : ℝ} (hab : a ≠ b) :
    Continuous (fun x => (i2P2Ul_logAffine a x - i2P2Ul_logAffine a b) * log (x-b)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x b with he | h
  · subst x
    have hD := (hasDerivAt_i2P2Ul_logAffine hab.symm).tendsto_slope
    rw [ContinuousAt, sub_self, zero_mul]
    have hL : Tendsto (fun x : ℝ => (x-b) * log (x-b)) (𝓝 b) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => x - b) := by fun_prop
      have h := (continuous_mul_log.comp hc).continuousAt
        (x := b)
      change Tendsto ((fun x : ℝ => x * log x) ∘ fun x => x - b) (𝓝 b) (𝓝 0)
      simpa only [ContinuousAt, Function.comp_apply, sub_self, zero_mul] using h
    have hp := hD.mul (hL.mono_left (nhdsWithin_le_nhds (s := {b}ᶜ)))
    rw [mul_zero] at hp
    rw [← nhdsNE_sup_pure b, tendsto_sup]
    refine ⟨hp.congr' ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x-b ≠ 0 := sub_ne_zero.mpr (show x ≠ b from hx)
      rw [slope_fun_def_field]
      field_simp [hx']
    · simp only [tendsto_pure_left, sub_self, zero_mul]
      exact fun _ hs => mem_of_mem_nhds hs
  · exact (((continuous_i2P2Ul_logAffine a).continuousAt).sub continuousAt_const).mul
      (((continuousAt_id.sub continuousAt_const).log (sub_ne_zero.mpr h)))

private theorem hasDerivAt_i2P2Ul_logPairPrim {a b x : ℝ} (hab : a ≠ b) (ha : x ≠ a)
    (hb : x ≠ b) (harg : (x-b)/(a-b) < 1) :
    HasDerivAt (i2P2Ul_logPairPrim a b) (log (x-a)*log (x-b)) x := by
  let g (v : ℝ) := (v-b)/(a-b)
  have hA := sub_ne_zero.mpr hab
  have hB := sub_ne_zero.mpr hb
  have hx := sub_ne_zero.mpr ha
  have hg : HasDerivAt g (1/(a-b)) x := ((hasDerivAt_id' x).sub_const b).div_const _
  have hd := (hasDerivAt_dilogI_of_ne harg (div_ne_zero hB hA)).comp x hg
  have hd' : HasDerivAt (i2P2Ul_dilog ∘ g) (-log (1 - g x) / g x * (1/(a-b))) x := by
    refine hd.congr_of_eventuallyEq ?_
    have he := (hg.continuousAt.eventually_lt continuousAt_const harg)
    filter_upwards [he] with y hy
    simp only [Function.comp_apply, i2P2Ul_dilog, ite_eq_right hy.ne]
  have hl := ((hasDerivAt_id' x).sub_const b).log hB
  have hF := hasDerivAt_i2P2Ul_logAffine ha
  have h := ((((hF.sub_const (i2P2Ul_logAffine a b)).mul hl).sub hF).add
    (hasDerivAt_id' x)).add (hd'.const_mul (b-a))
  have harg' : 1 - g x = (x-a)/(b-a) := by
    unfold g
    rw [show b-a = -(a-b) by ring, div_neg]
    field_simp
    ring
  convert h using 1
  · rfl
  · rw [harg', log_div hx (sub_ne_zero.mpr hab.symm),
      show log (b-a) = log (a-b) by rw [show b-a = -(a-b) by ring, log_neg_eq_log] ]
    simp only [one_div, i2P2Ul_logAffine, g, show log (b-a) = log (a-b) by
      rw [show b-a = -(a-b) by ring, log_neg_eq_log] ]
    field_simp [hA, hB]
    ring

/-- Integral of the product of the affine logarithms between their admissible endpoints. -/
theorem integral_i2P2Ul_log_pair {a b l r : ℝ} (hab : a ≠ b) (hlr : l < r)
    (ha : a ∉ Ioo l r) (hb : b ∉ Ioo l r)
    (harg : ∀ x ∈ Ioo l r, (x-b)/(a-b) < 1) :
    (∫ x in l..r, log (x-a)*log (x-b)) =
      i2P2Ul_logPairPrim a b r - i2P2Ul_logPairPrim a b l := by
  have hc : ContinuousOn (fun x : ℝ => (x-b)/(a-b)) (Icc l r) := by fun_prop
  have hm : MapsTo (fun x : ℝ => (x-b)/(a-b)) (Icc l r) (Iic 1) := by
    have he : closure (Ioo l r) = Icc l r := closure_Ioo hlr.ne
    rw [← he]
    exact closure_minimal (fun x hx => (harg x hx).le)
      (isClosed_Iic.preimage (by fun_prop : Continuous (fun x : ℝ => (x-b)/(a-b))))
  have hP : ContinuousOn (i2P2Ul_logPairPrim a b) (Icc l r) := by
    have H := (((continuous_i2P2Ul_affine_mul_log hab).continuousOn.sub
      (continuous_i2P2Ul_logAffine a).continuousOn).add continuous_id.continuousOn).add
      ((continuousOn_const (c := b-a)).mul (continuousOn_i2P2Ul_dilog.comp hc hm))
    convert H using 1
    rfl
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr.le hP ?_
    (intervalIntegrable_i2P2Ul_log_pair a b l r)
  intro x hx
  exact hasDerivAt_i2P2Ul_logPairPrim hab (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx))
    (harg x hx)

end QED.ThreeLoopD
