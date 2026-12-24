/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilAvg
public import QED.DimReg.SchwingerJetVal
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Averages of dilations with the weight `t ^ (s - 1) exp (-t)` for `-1 < s`

For `-1 < s < 0` this weight is not integrable at `0`, but its difference to its dilation by `2` is.

* `integral_wtLow`: `∫ t ^ (s - 1) (exp (-t) - exp (-2 t)) = (1 - 2 ^ (-s)) Γ(s)`.
* `hasVal_wt_low`: the average of a function with the value `v` has the value `Γ(s) v`.
* `Split.Jet.hasVal_dens_low`, `Split.Jet.hasVal_densRho_low`: the density of a label has the value
  `jetVal` also if the slack `L_p d/2 - Σ n` is negative, but above `-1`.
-/

public section

open MeasureTheory Set Filter QED.DimReg.LineCont QED.DimReg.LineCont.FacetFamily.Split

namespace QED.DimReg.DilVal

/-- The difference of the weight and its dilation. -/
@[expose] noncomputable def wtLow (s t : ℝ) : ℝ :=
  t ^ (s - 1) * (Real.exp (-t) - Real.exp (-(2 * t)))

theorem exp_sub_bound {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.exp (-t) - Real.exp (-(2 * t)) ∧
    Real.exp (-t) - Real.exp (-(2 * t)) ≤ t * Real.exp (-t) := by
  have h : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 := Real.add_one_le_exp (-t)
  have h2 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
  have h3 := Real.exp_pos (-t)
  constructor <;> nlinarith

/-- A function `t ^ p (exp (-t) - exp (-2 t))` is integrable for `-2 < p`. -/
theorem integrable_low {p : ℝ} (hp : -2 < p) :
    IntegrableOn (fun t : ℝ => t ^ p * (Real.exp (-t) - Real.exp (-(2 * t)))) (Ioi 0) := by
  refine Integrable.mono' (integrable_wt (K := p + 2) (by linarith) one_pos) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul
      (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)) (by fun_prop)) measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 0 < t := ht
    obtain ⟨h1, h2⟩ := exp_sub_bound ht.le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) h1),
      show p + 2 - 1 = p + 1 by ring, Real.rpow_add_one ht.ne', one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht.le _)

theorem integrable_wtLow {s : ℝ} (hs : -1 < s) : IntegrableOn (wtLow s) (Ioi 0) :=
  integrable_low (by linarith)

theorem integral_wtLow {s : ℝ} (hs : -1 < s) (h0 : s ≠ 0) :
    ∫ t in Ioi 0, wtLow s t = (1 - 2 ^ (-s)) * Real.Gamma s := by
  have hs1 : 0 < s + 1 := by linarith
  have i1 := integrable_wt hs1 one_pos
  have i2 := (integrable_wt hs1 two_pos).const_mul 2
  have i3 := (integrable_wtLow hs).const_mul s
  let f : ℝ → ℝ := fun t => t ^ s * (Real.exp (-t) - Real.exp (-(2 * t)))
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (s * wtLow s t - (t ^ (s + 1 - 1) *
      Real.exp (-(1 * t)) - 2 * (t ^ (s + 1 - 1) * Real.exp (-(2 * t))))) t := fun t ht => by
    have h1 := (Real.hasDerivAt_rpow_const (p := s) (Or.inl (ne_of_gt ht))).fun_mul
      ((hasDerivAt_id' t).fun_neg.exp.fun_sub (((hasDerivAt_id' t).const_mul 2).fun_neg.exp))
    refine h1.congr_deriv ?_
    rw [wtLow, add_sub_cancel_right, one_mul]
    ring
  have hc : ContinuousWithinAt f (Ici 0) 0 := by
    have hf0 : f 0 = 0 := by simp [f]
    rw [ContinuousWithinAt, hf0]
    have h1 : Tendsto (fun t : ℝ => t ^ (s + 1)) (nhdsWithin 0 (Ici 0)) (nhds 0) := by
      have := (Real.continuousAt_rpow_const 0 (s + 1) (Or.inr hs1.le)).tendsto
      rw [Real.zero_rpow hs1.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht _) (exp_sub_bound ht).1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht'
      · rw [hf0]; exact Real.rpow_nonneg le_rfl _
      · rw [Real.rpow_add_one ht'.ne']
        refine mul_le_mul_of_nonneg_left ((exp_sub_bound ht).2.trans ?_) (Real.rpow_nonneg ht _)
        exact mul_le_of_le_one_right ht (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))
  have hi := i3.sub (i1.sub i2)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hi (integrable_low (by linarith)))
  have e1 := integral_sub i3 (i1.sub i2)
  have e2 := integral_sub i1 i2
  simp only [Pi.sub_apply, integral_const_mul] at e1 e2
  rw [e1, e2, Real.integral_rpow_mul_exp_neg_mul_Ioi hs1 one_pos,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hs1 two_pos, Real.Gamma_add_one h0,
    show f 0 = 0 by simp [f], one_div, one_div, inv_one, Real.one_rpow,
    Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_add, Real.rpow_add two_pos,
    Real.rpow_neg_one] at h
  refine mul_left_cancel₀ h0 ?_
  linear_combination h

variable {ι : Type*} [Fintype ι]

/-- **The average with the weight `t ^ (s - 1) exp (-t)`** for `-1 < s`, `s ≠ 0`. -/
theorem hasVal_wt_low (μ : ι → ℤ) {s : ℝ} (hs : -1 < s) (h0 : s ≠ 0) {g : (ι → ℝ) → ℂ} {v : ℂ}
    (hg : ContinuousOn g (orth ι))
    (hp : ∀ x ∈ orth ι, IntegrableOn (fun t => (wt s t : ℂ) * dil μ t g x) (Ioi 0))
    (h : HasVal g v) :
    HasVal (fun x => ∫ t in Ioi 0, (wt s t : ℂ) * dil μ t g x) (Real.Gamma s * v) := by
  set G : (ι → ℝ) → ℂ := fun x => ∫ t in Ioi 0, (wt s t : ℂ) * dil μ t g x with hG
  have h2 : (0 : ℝ) < 2 := two_pos
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hne : (2 : ℝ) ^ s ≠ 1 := h0.lt_or_gt.elim
    (fun h0 => (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h0).ne)
    fun h0 => (Real.one_lt_rpow one_lt_two h0).ne'
  let p : Dil ι := ⟨μ, 1 / 2, ((2 ^ s : ℝ) : ℂ), hh, by exact_mod_cast hne⟩
  -- the second part of the weight is a dilation of the average
  have key : ∀ x ∈ orth ι, ∀ t ∈ Ioi (0 : ℝ),
      ((t ^ (s - 1) * Real.exp (-(2 * t)) : ℝ) : ℂ) * dil μ t g x =
        (((2 : ℝ) ^ (1 - s) : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) ^ (∑ i, μ i)) *
          ((wt s (2 * t) : ℂ) * dil μ (2 * t) g fun i => (1 / 2 : ℝ) ^ μ i * x i) := by
    intro x _ t ht
    have ht : 0 < t := ht
    have e1 : (fun i => (2 * t) ^ μ i * ((1 / 2 : ℝ) ^ μ i * x i)) = fun i => t ^ μ i * x i := by
      funext i
      rw [← mul_assoc, ← mul_zpow]
      congr 2
      ring
    have e2 : (((1 / 2 : ℝ) : ℂ) ^ (∑ i, μ i)) * ((2 * t : ℝ) : ℂ) ^ (∑ i, μ i) =
        (t : ℂ) ^ (∑ i, μ i) := by
      rw [← mul_zpow]
      congr 1
      push_cast
      ring
    have e3 : (2 : ℝ) ^ (1 - s) * wt s (2 * t) = t ^ (s - 1) * Real.exp (-(2 * t)) := by
      rw [wt, Real.mul_rpow h2.le ht.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add h2]
      simp
    rw [← e3]
    simp only [dil, e1]
    rw [← e2]
    push_cast
    ring
  have hy : ∀ x ∈ orth ι, (fun i => (1 / 2 : ℝ) ^ μ i * x i) ∈ orth ι :=
    fun x hx => (scale_mem_orth μ hh).2 hx
  have hi2 : ∀ x ∈ orth ι, IntegrableOn (fun t =>
      ((t ^ (s - 1) * Real.exp (-(2 * t)) : ℝ) : ℂ) * dil μ t g x) (Ioi 0) := fun x hx => by
    refine IntegrableOn.congr_fun (Integrable.const_mul ?_ _) (fun t ht => (key x hx t ht).symm)
      measurableSet_Ioi
    have := (integrableOn_Ioi_comp_mul_left_iff (fun t => (wt s t : ℂ) *
      dil μ t g fun i => (1 / 2 : ℝ) ^ μ i * x i) 0 h2).2 (by simpa using hp _ (hy x hx))
    exact this
  have hv2 : ∀ x ∈ orth ι, ∫ t in Ioi 0, ((t ^ (s - 1) * Real.exp (-(2 * t)) : ℝ) : ℂ) *
      dil μ t g x = (((2 : ℝ) ^ (-s) : ℝ) : ℂ) * dil μ (1 / 2) G x := fun x hx => by
    rw [setIntegral_congr_fun measurableSet_Ioi (key x hx), integral_const_mul,
      integral_comp_mul_left_Ioi (fun t => (wt s t : ℂ) *
        dil μ t g fun i => (1 / 2 : ℝ) ^ μ i * x i) 0 h2, mul_zero, sub_eq_add_neg,
      Real.rpow_add h2, Real.rpow_one, Complex.real_smul]
    simp only [dil, hG]
    push_cast
    ring
  have hw : ∀ x t, (wtLow s t : ℂ) * dil μ t g x = (wt s t : ℂ) * dil μ t g x -
      ((t ^ (s - 1) * Real.exp (-(2 * t)) : ℝ) : ℂ) * dil μ t g x := fun x t => by
    rw [wtLow, wt]
    push_cast
    ring
  have h3 := hasVal_avg μ (integrable_wtLow hs) hg (fun x hx => by
    simp only [hw]
    exact (hp x hx).sub (hi2 x hx)) h
  rw [integral_wtLow hs h0] at h3
  have e4 : ((2 ^ s : ℝ) : ℂ) * ((2 ^ (-s) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add h2]; simp
  have h4 := (h3.const_mul (-((2 ^ s : ℝ) : ℂ))).congr (g' := app [p] G) fun x hx => by
    simp only [hw]
    rw [integral_sub (hp x hx) (hi2 x hx), hv2 x hx]
    simp only [app, p]
    linear_combination dil μ (1 / 2) G x * e4
  convert h4.of_sub_dil p using 1
  have h5 : (1 : ℂ) - ((2 ^ s : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne.symm)
  rw [eq_div_iff h5]
  push_cast at e4 ⊢
  linear_combination (-(Real.Gamma s : ℂ) * v) * e4

end QED.DimReg.DilVal

namespace QED.DimReg.LineCont.FacetFamily.Split.Jet

open QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.DilVal QED.DimReg.F3cJet
open QED.DimReg.TwoLoopSESector (Irr)

variable {N : ℕ} {F : FacetFamily N} {K : ℕ} {S : F.Split} {T : S.Jet K} {d : ℝ}

/-- **Lemma J** for a slack above `-1`. -/
theorem hasVal_dens_low {n : Fin K → ℤ} {ν : Fin N → ℤ} (h : T.Lift n ν) (hd : Irr d) (h0 : 0 < d)
    (hs : -1 < T.s n d) (hs0 : T.s n d ≠ 0) : HasVal (T.dens n ν d) (T.jet.jetVal n d) := by
  obtain ⟨v, h1⟩ := exists_hasVal_dens h hd h0
  have h4 := (hasVal_wt_low _ hs hs0 (continuousOn_dens h h0)
    (fun x hx => (integral_wt_dens h h0 hx).1) h1).congr fun x hx => (integral_wt_dens h h0 hx).2
  have h6 := ((hasVal_jetIntegrand T.jet rfl h.one_le hd (jetPow T.jet.P (T.ord n ν) 1)).const_mul
    (Real.Gamma (d / 2) * ((∏ i, (Complex.Gamma (ν i))⁻¹) * (-1) ^ (∑ b, T.ord n ν b)))).congr
      (g' := fun x => Real.Gamma (d / 2) * T.lpDens n ν d x) fun x _ => by
    have h7 (i : Fin N) : (x i : ℂ) ^ (lineNu T.jet.F.w ν 0 i - 1) = (x i : ℂ) ^ (ν i - 1) := by
      rw [lineNu_at_zero, ← Complex.cpow_intCast]; push_cast; rfl
    simp only [JetFamily.jetIntegrand, lpDens, h7, lineD_at_zero, Finset.prod_mul_distrib]
    change _ * (_ * jetEv _ _ (fun k => (mellinZeroExtend T.g x k : ℂ)) _) = _
    ring
  have h8 := h4.unique h6
  have h9 := T.jet.jetVal_eq_lift (p := T.pow ν) (fun b => T.pow_off ν)
    (fun i => (h.one_le i).trans (T.pow_face ν i).ge) h.le hd
  have h10 : T.pow ν ∘ T.jet.g = ν := funext (T.pow_face ν)
  have hs' : (T.jet.F.Lp * (d : ℂ) / 2 - ∑ b, (n b : ℂ)) = ((T.s n d : ℝ) : ℂ) := by
    simp only [s]
    push_cast
    rw [← mul_div_assoc]
    rfl
  have hΓ : (Real.Gamma (T.s n d) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.Gamma_ne_zero
    fun m hm => by
      rcases m with _ | m
      · exact hs0 (by simpa using hm)
      · push_cast at hm; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  convert h1 using 1
  have h11 (i : Fin N) : T.pow ν (T.jet.g i) = ν i := T.pow_face ν i
  rw [← mul_right_inj' hΓ, h8, h9, h10, hs', Complex.Gamma_ofReal, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, Complex.Gamma_ofReal]
  simp only [h11]
  field_simp
  unfold ord
  ring

end QED.DimReg.LineCont.FacetFamily.Split.Jet
