/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6AbelBalanced
public import QED.ThreeLoopE.SetEMastersI6AbelZ
public import QED.ThreeLoopE.SetEMastersI6LogProduct
import QED.Polylog.ExtraIntegrals

/-!
# The constant coefficient of the dotted set (e) master

The positive and subtracted terms of Abel's decomposition are evaluated
as separate lower integrals. Their finite values and the sign of the
original period justify the final subtraction.
-/

public section

open Set Real MeasureTheory QED.Polylog
open scoped ENNReal

namespace QED.ThreeLoopE

private noncomputable def i6UnitLower (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (f x y)

private theorem i6_unitLower_congr {f g : ℝ → ℝ → ℝ}
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, f x y = g x y) :
    i6UnitLower f = i6UnitLower g :=
  setLIntegral_congr_fun measurableSet_Ioo fun y hy =>
    setLIntegral_congr_fun measurableSet_Ioo fun x hx => congrArg ENNReal.ofReal (h x hx y hy)

private theorem i6_unitLower_add {f g : ℝ → ℝ → ℝ}
    (hf : Measurable (fun q : ℝ × ℝ => f q.1 q.2))
    (hf0 : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ f x y)
    (hg0 : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ g x y) :
    i6UnitLower (fun x y => f x y + g x y) = i6UnitLower f + i6UnitLower g := by
  let F (y x : ℝ) := ENNReal.ofReal (f x y)
  let G (y x : ℝ) := ENNReal.ofReal (g x y)
  have hF : Measurable (Function.uncurry F) := (hf.comp measurable_swap).ennreal_ofReal
  have hFm (y : ℝ) : Measurable (F y) :=
    hF.comp (show Measurable (fun x : ℝ => (y,x)) by fun_prop)
  unfold i6UnitLower
  calc
    _ = ∫⁻ y in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo (0 : ℝ) 1, F y x + G y x := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      exact setLIntegral_congr_fun measurableSet_Ioo fun x hx =>
        ENNReal.ofReal_add (hf0 x hx y hy) (hg0 x hx y hy)
    _ = _ := by
      simp_rw [lintegral_add_left (hFm _)]
      have hm : Measurable (fun y => ∫⁻ x in Ioo (0 : ℝ) 1, F y x) :=
        hF.lintegral_prod_right'
      exact lintegral_add_left hm _

private theorem i6_value_dilog_nonneg {c n : ℝ} (hc : 0 < c) (hn : 0 < n) :
    0 ≤ i6ValueADilog c n := by
  rw [← (i6_integral_aFiber hc hn).2]
  apply integral_nonneg_of_ae
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_
  let f (m l : ℝ) := ENNReal.ofReal ((i6U a 1 c l m n * i6F a 1 c l m n)⁻¹)
  have hpos {g : ℝ → ℝ≥0∞} (hg : Measurable g) (h : ∀ x > 0, 0 < g x) :
      0 < ∫⁻ x in Ioi (0 : ℝ), g x := by
    rw [setLIntegral_pos_iff hg]
    have hs : Ioo (0 : ℝ) 1 ⊆ Function.support g ∩ Ioi 0 :=
      fun x hx => ⟨(h x hx.1).ne', hx.1⟩
    exact (show 0 < volume (Ioo (0 : ℝ) 1) by simp).trans_le (measure_mono hs)
  have hf : Measurable (fun q : ℝ × ℝ => f q.1 q.2) := by unfold f i6U i6F; fun_prop
  suffices hh : 0 < ENNReal.ofReal (i6TwoPhotonZero a c n) from (ENNReal.ofReal_pos.mp hh).le
  rw [← i6_lintegral_twoPhotonZero ha hc hn]
  apply hpos hf.lintegral_prod_right'
  intro m hm
  have hfm : Measurable (f m) := by unfold f i6U i6F; fun_prop
  apply hpos hfm
  intro l hl
  have ha0 : 0 < a := ha
  unfold f i6U i6F
  rw [ENNReal.ofReal_pos]
  positivity

private theorem i6_original_density_nonneg {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ i6ValueUnitNumerator x u / (x * (u * (1 - u))) := by
  rw [← i6_unitKernel_density hx hu]
  have hu0 := hu.1
  have hx0 := hx.1
  have hu1 := sub_pos.mpr hu.2
  have hx1 := sub_pos.mpr hx.2
  exact mul_nonneg (by positivity) (i6_value_dilog_nonneg (by positivity) (by positivity))

private def i6OriginalP (x u : ℝ) : ℝ := x * u

private noncomputable def i6OriginalK (x u : ℝ) : ℝ := (1 - x) / (1 - x * u)

private theorem i6_original_chart {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    let p := i6OriginalP x u
    let k := i6OriginalK x u
    p ∈ Ioo (0 : ℝ) 1 ∧ k ∈ Ioo (0 : ℝ) 1 ∧ i6UnitAbelX p k = x ∧
      p / i6UnitAbelX p k = u := by
  dsimp only
  have hP : x * u < 1 := (mul_lt_mul_of_pos_left hu.2 hx.1).trans_le (by simpa using hx.2.le)
  have hpp := sub_pos.mpr hP
  have hxx : x * u < x := by simpa using mul_lt_mul_of_pos_left hu.2 hx.1
  have he : i6UnitAbelX (i6OriginalP x u) (i6OriginalK x u) = x := by
    unfold i6UnitAbelX i6OriginalP i6OriginalK
    field_simp
    ring
  refine ⟨⟨mul_pos hx.1 hu.1, hP⟩, ⟨div_pos (sub_pos.mpr hx.2) hpp,
    (div_lt_one hpp).2 (by linarith)⟩, he, ?_⟩
  rw [he]
  unfold i6OriginalP
  field_simp [hx.1.ne']

private theorem i6_abel_chart_inverse {p k : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    let x := i6UnitAbelX p k
    let u := p / x
    i6OriginalP x u = p ∧ i6OriginalK x u = k ∧
      ((1 - p) / x) / (x * (u * (1 - u))) = 1 / (p * (1 - k)) := by
  dsimp only
  let x := i6UnitAbelX p k
  let u := p / x
  have hp0 := hp.1
  have hp1 := sub_pos.mpr hp.2
  have hk1 := sub_pos.mpr hk.2
  have hx := i6_unitAbelX_mem hp hk
  have hx0 := hp.1.trans hx.1
  have hx0' : 0 < x := hx0
  have hu0 : 0 < u := by unfold u; positivity
  have hu1 : 0 < 1 - u := sub_pos.mpr ((div_lt_one hx0).2 hx.1)
  have hxk : 1 - x = (1 - p) * k := by unfold x i6UnitAbelX; ring
  have hX : x - p = (1 - p) * (1 - k) := by linarith only [hxk]
  have hp' : x * u = p := by unfold u; field_simp [hx0'.ne']
  have hk' : (1 - x) / (1 - x * u) = k := by rw [hxk, hp']; field_simp
  refine ⟨hp', hk', ?_⟩
  change ((1 - p) / x) / (x * (u * (1 - u))) = 1 / (p * (1 - k))
  have h1 : 1 - u = ((1 - p) * (1 - k)) / x := by
    rw [← hX]
    unfold u
    field_simp [hx0'.ne']
  rw [h1]
  unfold u
  field_simp [hx0'.ne']

private theorem i6_unitLower_abel_weight (G : ℝ → ℝ → ℝ)
    (hG : Measurable (fun q : ℝ × ℝ => G q.1 q.2)) :
    i6UnitLower (fun x u => G (i6OriginalP x u) (i6OriginalK x u) / (x * (u * (1 - u)))) =
      i6UnitLower (fun k p => G p k / (p * (1 - k))) := by
  let g (x u : ℝ) := ENNReal.ofReal
    (G (i6OriginalP x u) (i6OriginalK x u) / (x * (u * (1 - u))))
  have hg : Measurable (fun q : ℝ × ℝ => g q.1 q.2) := by
    unfold g
    apply Measurable.ennreal_ofReal
    exact (hG.comp (show Measurable (fun q : ℝ × ℝ =>
      (i6OriginalP q.1 q.2, i6OriginalK q.1 q.2)) by
      unfold i6OriginalP i6OriginalK
      fun_prop)).div (by fun_prop)
  change (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo (0 : ℝ) 1, g x u) = _
  rw [i6_unit_abel_cov g hg]
  refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun k hk => ?_
  obtain ⟨hP, hK, hW⟩ := i6_abel_chart_inverse hp hk
  have hx := i6_unitAbelX_mem hp hk
  have hx0 := hp.1.trans hx.1
  have hp1 := sub_pos.mpr hp.2
  have he : 0 ≤ (1 - p) / i6UnitAbelX p k := by positivity
  unfold g
  rw [hP, hK, ← ENNReal.ofReal_mul he]
  congr 1
  linear_combination G p k * hW

private theorem i6_abelLogP_nonneg {p k : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) : 0 ≤ i6UnitAbelLogP p k := by
  have hz := i6_unitAbelZ_mem hp hk
  have hz1 := hz.2.trans hp.2
  unfold i6UnitAbelLogP
  exact mul_nonneg (neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hz1.le) (by linarith [hz.1])))
    (neg_nonneg.mpr (log_nonpos hz.1.le hz1.le))

private theorem i6_abelLogN_nonneg {p k : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) : 0 ≤ i6UnitAbelLogN p k := by
  have hz := i6_unitAbelZ_mem hp hk
  have hz1 := hz.2.trans hp.2
  unfold i6UnitAbelLogN
  exact mul_nonneg (neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hz1.le) (by linarith [hz.1])))
    (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (log_nonpos hp.1.le hp.2.le))

private theorem i6_original_logProduct_nonpos {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) : i6UnitLogProduct x u ≤ 0 := by
  have hU := sub_pos.mpr hu.2
  have hv : 1 ≤ (1 - x * (2 - x) * u) / (1 - u) := by
    apply (le_div_iff₀ hU).mpr
    have hh := mul_nonneg (sq_nonneg (1 - x)) hu.1.le
    nlinarith only [hh]
  unfold i6UnitLogProduct
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))
      (log_nonpos hu.1.le hu.2.le)) (log_nonneg hv)

private theorem i6_measurable_li₂ : Measurable Li₂ := by
  unfold Li₂
  exact Measurable.tsum (fun _ => by fun_prop)

private theorem i6_unitLower_const_mul {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ → ℝ) :
    i6UnitLower (fun x y => a * f x y) = ENNReal.ofReal a * i6UnitLower f := by
  simp_rw [i6UnitLower, ENNReal.ofReal_mul ha, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem i6_unitLower_abelP :
    i6UnitLower (fun k p => (2 * i6AbelBalancedP p k + 2 * Li₂ (i6UnitAbelZ p k) +
      i6UnitAbelLogP p k) / (p * (1 - k))) =
        ENNReal.ofReal (2 * (π ^ 4 / 72 + π ^ 4 / 30)) +
          ENNReal.ofReal (7 * π ^ 4 / 180) + ENNReal.ofReal (π ^ 4 / 36) := by
  have hL := i6_measurable_li₂
  let A (k p : ℝ) := 2 * (i6AbelBalancedP p k / (p * (1 - k)))
  let B (k p : ℝ) := 2 * Li₂ (i6UnitAbelZ p k) / (p * (1 - k))
  let C (k p : ℝ) := i6UnitAbelLogP p k / (p * (1 - k))
  have hA : Measurable (fun q : ℝ × ℝ => A q.1 q.2) := by
    unfold A i6AbelBalancedP
    fun_prop (disch := assumption)
  have hB : Measurable (fun q : ℝ × ℝ => B q.1 q.2) := by
    unfold B i6UnitAbelZ
    fun_prop (disch := assumption)
  have hA0 k (hk : k ∈ Ioo (0 : ℝ) 1) p (hp : p ∈ Ioo (0 : ℝ) 1) : 0 ≤ A k p :=
    mul_nonneg (by norm_num) (div_nonneg (i6_abelBalancedP_nonneg hp hk)
      (mul_nonneg hp.1.le (sub_nonneg.mpr hk.2.le)))
  have hB0 k (hk : k ∈ Ioo (0 : ℝ) 1) p (hp : p ∈ Ioo (0 : ℝ) 1) : 0 ≤ B k p :=
    div_nonneg (mul_nonneg (by norm_num) (Li₂_nonneg (i6_unitAbelZ_mem hp hk).1.le))
      (mul_nonneg hp.1.le (sub_nonneg.mpr hk.2.le))
  have hC0 k (hk : k ∈ Ioo (0 : ℝ) 1) p (hp : p ∈ Ioo (0 : ℝ) 1) : 0 ≤ C k p :=
    div_nonneg (i6_abelLogP_nonneg hp hk) (mul_nonneg hp.1.le (sub_nonneg.mpr hk.2.le))
  calc
    _ = i6UnitLower (fun k p => A k p + B k p + C k p) := by
      apply i6_unitLower_congr
      intro k hk p hp
      unfold A B C
      simp only [add_div, mul_div_assoc]
    _ = i6UnitLower A + i6UnitLower B + i6UnitLower C := by
      rw [i6_unitLower_add (hA.add hB) (fun k hk p hp => add_nonneg (hA0 k hk p hp)
        (hB0 k hk p hp)) hC0, i6_unitLower_add hA hA0 hB0]
    _ = _ := by
      unfold A
      rw [i6_unitLower_const_mul (by norm_num), show i6UnitLower
        (fun k p => i6AbelBalancedP p k / (p * (1 - k))) =
          ENNReal.ofReal (π ^ 4 / 72 + π ^ 4 / 30) from i6_abelBalancedP_moment]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      rw [show i6UnitLower B = _ from i6_unit_abel_dilog_moment,
        show i6UnitLower C = _ from i6_unit_abelLogP_moment]

private theorem i6_unitLower_abelN :
    i6UnitLower (fun k p => (2 * i6AbelBalancedN p k + i6UnitAbelLogN p k) /
      (p * (1 - k))) =
        ENNReal.ofReal (2 * (π ^ 4 / 72)) + ENNReal.ofReal (π ^ 4 / 36) := by
  have hL := i6_measurable_li₂
  let A (k p : ℝ) := 2 * (i6AbelBalancedN p k / (p * (1 - k)))
  let B (k p : ℝ) := i6UnitAbelLogN p k / (p * (1 - k))
  have hA : Measurable (fun q : ℝ × ℝ => A q.1 q.2) := by
    unfold A i6AbelBalancedN
    fun_prop (disch := assumption)
  have hA0 k (hk : k ∈ Ioo (0 : ℝ) 1) p (hp : p ∈ Ioo (0 : ℝ) 1) : 0 ≤ A k p :=
    mul_nonneg (by norm_num) (div_nonneg (i6_abelBalancedN_nonneg hp hk)
      (mul_nonneg hp.1.le (sub_nonneg.mpr hk.2.le)))
  have hB0 k (hk : k ∈ Ioo (0 : ℝ) 1) p (hp : p ∈ Ioo (0 : ℝ) 1) : 0 ≤ B k p :=
    div_nonneg (i6_abelLogN_nonneg hp hk) (mul_nonneg hp.1.le (sub_nonneg.mpr hk.2.le))
  calc
    _ = i6UnitLower (fun k p => A k p + B k p) := by
      apply i6_unitLower_congr
      intro k hk p hp
      unfold A B
      simp only [add_div, mul_div_assoc]
    _ = i6UnitLower A + i6UnitLower B := i6_unitLower_add hA hA0 hB0
    _ = _ := by
      unfold A
      rw [i6_unitLower_const_mul (by norm_num), show i6UnitLower
        (fun k p => i6AbelBalancedN p k / (p * (1 - k))) =
          ENNReal.ofReal (π ^ 4 / 72) from i6_abelBalancedN_moment]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      rw [show i6UnitLower B = _ from i6_unit_abelLogN_moment]

/-- The constant term of the normalized dotted master. -/
theorem setEI6F_zero : setEI6F 0 = setEI6F0 := by
  have hL := i6_measurable_li₂
  let P (p k : ℝ) := 2 * i6AbelBalancedP p k + 2 * Li₂ (i6UnitAbelZ p k) + i6UnitAbelLogP p k
  let N (p k : ℝ) := 2 * i6AbelBalancedN p k + i6UnitAbelLogN p k
  let d (x u : ℝ) := x * (u * (1 - u))
  let f (x u : ℝ) := i6ValueUnitNumerator x u / d x u
  let g (x u : ℝ) := P (i6OriginalP x u) (i6OriginalK x u) / d x u
  let h (x u : ℝ) := N (i6OriginalP x u) (i6OriginalK x u) / d x u
  let j (x u : ℝ) := -i6UnitLogProduct x u / d x u
  have hP : Measurable (fun q : ℝ × ℝ => P q.1 q.2) := by
    unfold P i6AbelBalancedP i6UnitAbelLogP i6UnitAbelZ
    fun_prop (disch := assumption)
  have hN : Measurable (fun q : ℝ × ℝ => N q.1 q.2) := by
    unfold N i6AbelBalancedN i6UnitAbelLogN i6UnitAbelZ
    fun_prop (disch := assumption)
  have hf : Measurable (fun q : ℝ × ℝ => f q.1 q.2) := by
    unfold f d i6ValueUnitNumerator
    fun_prop (disch := assumption)
  have hh : Measurable (fun q : ℝ × ℝ => h q.1 q.2) := by
    unfold h d
    exact (hN.comp (show Measurable (fun q : ℝ × ℝ =>
      (i6OriginalP q.1 q.2, i6OriginalK q.1 q.2)) by
      unfold i6OriginalP i6OriginalK
      fun_prop)).div (by fun_prop)
  have hf0 x (hx : x ∈ Ioo (0 : ℝ) 1) u (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ f x u :=
    i6_original_density_nonneg hx hu
  have hd0 x (hx : x ∈ Ioo (0 : ℝ) 1) u (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ d x u :=
    mul_nonneg hx.1.le (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le))
  have hh0 x (hx : x ∈ Ioo (0 : ℝ) 1) u (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ h x u := by
    obtain ⟨hp, hk, _, _⟩ := i6_original_chart hx hu
    exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (i6_abelBalancedN_nonneg hp hk))
      (i6_abelLogN_nonneg hp hk)) (hd0 x hx u hu)
  have hj0 x (hx : x ∈ Ioo (0 : ℝ) 1) u (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ j x u :=
    div_nonneg (neg_nonneg.mpr (i6_original_logProduct_nonpos hx hu)) (hd0 x hx u hu)
  have he : i6UnitLower f + i6UnitLower h + i6UnitLower j = i6UnitLower g := by
    rw [← i6_unitLower_add hf hf0 hh0, ← i6_unitLower_add (hf.add hh)
      (fun x hx u hu => add_nonneg (hf0 x hx u hu) (hh0 x hx u hu)) hj0]
    apply i6_unitLower_congr
    intro x hx u hu
    obtain ⟨hp, hk, hX, hU⟩ := i6_original_chart hx hu
    have e := i6_unitKernel_abel hp hk
    dsimp only at e
    rw [hU, hX, i6_unit_abelLog_split hp hk] at e
    unfold f g h j P N
    rw [← add_div, ← add_div]
    congr 1
    unfold i6UnitAbelBalanced i6AbelBalancedP i6AbelBalancedN at *
    rw [Li₂_one]
    linear_combination e
  have hgEval := (i6_unitLower_abel_weight P hP).trans i6_unitLower_abelP
  have hhEval := (i6_unitLower_abel_weight N hN).trans i6_unitLower_abelN
  change i6UnitLower g = _ at hgEval
  change i6UnitLower h = _ at hhEval
  have hjEval : i6UnitLower j = _ := i6_unit_logProduct_moment
  have hgFin : i6UnitLower g ≠ ⊤ := by rw [hgEval]; finiteness
  have hhFin : i6UnitLower h ≠ ⊤ := by rw [hhEval]; finiteness
  have hjFin : i6UnitLower j ≠ ⊤ := by rw [hjEval]; finiteness
  have hle : i6UnitLower f + i6UnitLower h ≤ i6UnitLower g := by
    rw [← he]
    exact le_self_add
  have hfhFin := ne_top_of_le_ne_top hgFin hle
  have hfFin : i6UnitLower f ≠ ⊤ := ne_top_of_le_ne_top hfhFin le_self_add
  have e := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hfhFin hjFin, ENNReal.toReal_add hfFin hhFin,
    hhEval, hjEval, hgEval] at e
  simp only [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      ENNReal.ofReal_ne_top] at e
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (π ^ 4 / 72)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π ^ 4 / 36),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π ^ 4 / 60),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (π ^ 4 / 72 + π ^ 4 / 30)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 7 * π ^ 4 / 180)] at e
  have hval : (i6UnitLower f).toReal = 4 / 45 * π ^ 4 := by linarith only [e]
  rw [setEI6F_zero_eq_unit]
  change ((i6UnitLower f).toReal : ℂ) = _
  rw [hval]
  unfold setEI6F0
  push_cast
  norm_num

end QED.ThreeLoopE
