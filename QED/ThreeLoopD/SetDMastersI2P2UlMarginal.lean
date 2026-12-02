/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlFubini
public import QED.ThreeLoopD.SetDMastersI2P2UlTriBound
import QED.ThreeLoopD.SetDMastersI2P1FWS
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The shifted-photon marginal of the mixed moment

Reflect the second angular cap across the simplex, then integrate the
two equal capped contributions and the full interval in the second
simplex coordinate. The fixed-`q` majorant permits the separate
Bochner integrals on each fiber.
-/

public section

open Set Real MeasureTheory Filter

namespace QED.ThreeLoopD

private theorem i2P2Ul_abs_mul_log_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x*log x| ≤ 1 := by
  rcases hx.1.eq_or_lt with he | hp
  · rw [← he, zero_mul, abs_zero]
    norm_num
  have hn := log_nonpos hp.le hx.2
  have hl := one_sub_inv_le_log_of_pos hp
  have hl' := mul_le_mul_of_nonneg_left hl hp.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hp.ne'] at hl'
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le hn)]
  linarith

private theorem i2P2Ul_abs_prim_le (s : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    |i2P2UlThetaPrim s θ| ≤ |log s|+4 := by
  have hsub : 1-θ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hθ.2, sub_le_self _ hθ.1⟩
  have h1 := i2P2Ul_abs_mul_log_le hθ
  have h2 := i2P2Ul_abs_mul_log_le hsub
  have h3 : |θ*log s| ≤ |log s| := by
    rw [abs_mul, abs_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
  have h4 : |2*θ| ≤ 2 := by rw [abs_of_nonneg (mul_nonneg (by norm_num) hθ.1)]; linarith [hθ.2]
  have h5 : |θ*log s-θ*log θ| ≤ |θ*log s|+|θ*log θ| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (θ*log s) (-(θ*log θ))
  unfold i2P2UlThetaPrim
  calc
    _ ≤ |θ*log s-θ*log θ+(1-θ)*log (1-θ)|+|2*θ| := abs_add_le _ _
    _ ≤ (|θ*log s-θ*log θ|+|(1-θ)*log (1-θ)|)+|2*θ| :=
      add_le_add_left (abs_add_le ..) _
    _ ≤ (|θ*log s|+|θ*log θ|+|(1-θ)*log (1-θ)|)+|2*θ| := by
      exact add_le_add_left (add_le_add_left h5 _) _
    _ ≤ _ := by linarith

private noncomputable def i2P2Ul_marked (q a b : ℝ) (T : ℝ × ℝ → ℝ) :
    ℝ × ℝ → ℝ :=
  (i2P2UlTri q).indicator fun p =>
    let s := q-p.1*p.2
    (a*T p+b*i2P2UlThetaPrim s (T p))/s

private noncomputable def i2P2Ul_capArg (q : ℝ) (p : ℝ × ℝ) : ℝ :=
  min 1 ((q-p.1*p.2)/(p.1*(1-p.1-p.2)))

private theorem i2P2Ul_capArg_mem {q : ℝ} {p : ℝ × ℝ} (hp : p ∈ i2P2UlTri q) :
    i2P2Ul_capArg q p ∈ Icc 0 1 := by
  obtain ⟨u,v⟩ := p
  have hw : 0 < 1-u-v := sub_pos.mpr hp.2.1.2
  have hA := mul_pos hp.1.1 hw
  exact ⟨le_min zero_le_one (div_nonneg (i2P2Ul_tri_s_pos hp).le hA.le), min_le_left _ _⟩

private theorem integrable_i2P2Ul_marked {q : ℝ} (hq : 0 < q) (a b : ℝ)
    {T : ℝ × ℝ → ℝ} (hT : Measurable T) (hTb : ∀ p ∈ i2P2UlTri q, T p ∈ Icc 0 1) :
    Integrable (i2P2Ul_marked q a b T) := by
  have h : Measurable (i2P2Ul_marked q a b T) := by
    unfold i2P2Ul_marked
    apply Measurable.indicator _ (measurableSet_i2P2UlTri q)
    unfold i2P2UlThetaPrim
    fun_prop
  refine ((integrable_i2P2Ul_triBound hq (by norm_num : (0 : ℝ) ≤ 5)).const_mul
    (|a|+|b|)).mono' h.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  obtain ⟨u,v⟩ := p
  by_cases hp : (u,v) ∈ i2P2UlTri q
  · have hs := i2P2Ul_tri_s_pos hp
    have hθ := hTb (u,v) hp
    unfold i2P2Ul_marked i2P2Ul_triBound
    rw [indicator_of_mem hp, Real.norm_eq_abs]
    change |(a*T (u,v)+b*i2P2UlThetaPrim (q-u*v) (T (u,v)))/(q-u*v)| ≤
      (|a|+|b|) * ((i2P2UlTri q).indicator
        (fun p => (5+|log (q-p.1*p.2)|)/(q-p.1*p.2)) (u,v))
    rw [indicator_of_mem hp, abs_div, abs_of_pos hs, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hs.le
    grw [abs_add_le, abs_mul, abs_mul, abs_of_nonneg hθ.1,
      i2P2Ul_abs_prim_le (q-u*v) hθ]
    nlinarith [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr hθ.2),
      mul_nonneg (abs_nonneg a) (abs_nonneg (log (q-u*v))), abs_nonneg a, abs_nonneg b]
  · unfold i2P2Ul_marked i2P2Ul_triBound
    rw [indicator_of_notMem hp]
    change ‖(0 : ℝ)‖ ≤ (|a|+|b|) * ((i2P2UlTri q).indicator _ (u,v))
    rw [indicator_of_notMem hp, norm_zero, mul_zero]

private theorem i2P2Ul_tri_swap_mem {q : ℝ} (p : ℝ × ℝ) :
    p.swap ∈ i2P2UlTri q ↔ p ∈ i2P2UlTri q := by
  have key (u v : ℝ) (h : (u,v) ∈ i2P2UlTri q) : (v,u) ∈ i2P2UlTri q := by
    obtain ⟨hu,hv,hq⟩ := h
    refine ⟨⟨hv.1, by linarith [hu.1, hv.2]⟩, ⟨hu.1, by linarith [hv.2]⟩, ?_⟩
    change v*u/(v+u) < q
    simpa only [mul_comm v u, add_comm v u] using hq
  exact ⟨key p.2 p.1, key p.1 p.2⟩

private theorem i2P2Ul_geom_thresh {u v q : ℝ} (hu : 0 < u) (hv : 0 < v)
    (_hw : 0 < 1-u-v) :
    (u*(1-u-v))*(v*(1-u-v))/((u*(1-u-v))+(v*(1-u-v))) < q-u*v ↔
      u*v/(u+v) < q := by
  have huv := add_pos hu hv
  have he : (u*(1-u-v))*(v*(1-u-v))/((u*(1-u-v))+(v*(1-u-v))) + u*v =
      u*v/(u+v) := by
    rw [show u*(1-u-v)+v*(1-u-v) = (u+v)*(1-u-v) by ring]
    field_simp [huv.ne', _hw.ne']
    ring
  rw [← he]
  constructor <;> intro H <;> linarith

private theorem i2P2Ul_fold_marked (q u v : ℝ) :
    let a := log q*i2P2Ul_elM q+i2P2Ul_elN q
    let b := i2P2Ul_elM q
    let f := i2P2Ul_marked q a b (i2P2Ul_capArg q)
    let g := i2P2Ul_marked q a b (fun _ => 1)
    i2P2Ul_fold (q,u,v) = (f (u,v)+f (v,u)-g (u,v))/q := by
  dsimp only
  by_cases hp : (u,v) ∈ i2P2UlTri q
  · have hp' : (v,u) ∈ i2P2UlTri q := (i2P2Ul_tri_swap_mem (q := q) (u,v)).2 hp
    have hF : (q,u,v) ∈ i2P2UlFoldDom := ⟨hp.1, hp.2.1,
      sub_pos.mp (i2P2Ul_tri_s_pos hp)⟩
    have hw := sub_pos.mpr hp.2.1.2
    have hth := (i2P2Ul_geom_thresh hp.1.1 hp.2.1.1 hw).2 hp.2.2
    rw [i2P2Ul_fold, ite_eq_left hF]
    unfold i2P2Ul_marked
    rw [indicator_of_mem hp, indicator_of_mem hp', indicator_of_mem hp]
    simp only [i2P2Ul_length, i2P2Ul_angular, i2P2Ul_capArg, mul_comm v u,
      show 1-v-u = 1-u-v by ring, ite_eq_left hth]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · have hp' : (v,u) ∉ i2P2UlTri q := fun H => hp ((i2P2Ul_tri_swap_mem (q := q) (u,v)).1 H)
    unfold i2P2Ul_marked
    rw [indicator_of_notMem hp, indicator_of_notMem hp', indicator_of_notMem hp]
    simp only [add_zero, sub_zero, zero_div]
    by_cases h : (q,u,v) ∈ i2P2UlFoldDom
    · have hth : ¬u*v/(u+v) < q := fun hq => hp ⟨h.1, h.2.1, hq⟩
      have hw := sub_pos.mpr h.2.1.2
      have hth' : _ := fun hh => hth ((i2P2Ul_geom_thresh h.1.1 h.2.1.1 hw).1 hh)
      rw [i2P2Ul_fold, ite_eq_left h]
      simp only [i2P2Ul_length, i2P2Ul_angular, ite_eq_right hth', zero_mul, add_zero, zero_div]
    · rw [i2P2Ul_fold, ite_eq_right h]

private theorem i2P2Ul_marked_marginal {q : ℝ} (hq : 0 < q) (a b : ℝ) :
    let f := i2P2Ul_marked q a b (i2P2Ul_capArg q)
    let g := i2P2Ul_marked q a b (fun _ => 1)
    let H (u : ℝ) := ∫ v : ℝ, 2*f (u,v)-g (u,v)
    Integrable H ∧ H =ᵐ[volume]
      (Ioo (0 : ℝ) 1).indicator (fun u => a*i2P2Ul_W0 q u+b*i2P2Ul_W1 q u) := by
  let T := i2P2Ul_capArg q
  let f := i2P2Ul_marked q a b T
  let g := i2P2Ul_marked q a b (fun _ => 1)
  have hc : Measurable T := by unfold T i2P2Ul_capArg; fun_prop
  have hf : Integrable f := integrable_i2P2Ul_marked hq a b hc (fun _ hp => i2P2Ul_capArg_mem hp)
  have hg : Integrable g := integrable_i2P2Ul_marked hq a b measurable_const (fun _ _ => by simp)
  have hi := (hf.const_mul 2).sub hg
  rw [Measure.volume_eq_prod] at hi
  refine ⟨hi.integral_prod_left, ?_⟩
  have hf1 : Integrable (i2P2Ul_marked q 1 0 T) :=
    integrable_i2P2Ul_marked hq 1 0 hc (fun _ hp => i2P2Ul_capArg_mem hp)
  have hf2 : Integrable (i2P2Ul_marked q 0 1 T) :=
    integrable_i2P2Ul_marked hq 0 1 hc (fun _ hp => i2P2Ul_capArg_mem hp)
  have hg1 : Integrable (i2P2Ul_marked q 1 0 (fun _ => 1)) :=
    integrable_i2P2Ul_marked hq 1 0 measurable_const (fun _ _ => by simp)
  have hg2 : Integrable (i2P2Ul_marked q 0 1 (fun _ => 1)) :=
    integrable_i2P2Ul_marked hq 0 1 measurable_const (fun _ _ => by simp)
  have h01 := (hf1.const_mul 2).sub hg1
  have h11 := (hf2.const_mul 2).sub hg2
  rw [Measure.volume_eq_prod] at h01 h11
  filter_upwards [i2P1FWS_ae q, h01.prod_right_ae, h11.prod_right_ae] with u hu hi0 hi1
  by_cases hU : u ∈ Ioo (0 : ℝ) 1
  · let V := i2P2Ul_V q u
    let W0 (v : ℝ) := (2*T (u,v)-1)/(q-u*v)
    let W1 (v : ℝ) := (2*i2P2UlThetaPrim (q-u*v) (T (u,v)) -
      i2P2UlThetaPrim (q-u*v) 1)/(q-u*v)
    have mem_iff (v : ℝ) : (u,v) ∈ i2P2UlTri q ↔ v ∈ Ioo 0 V :=
      ⟨fun h => (i2P2Ul_V_slice hU).2 h.2,
        fun h => ⟨hU, (i2P2Ul_V_slice hU).1 h⟩⟩
    have e0 : (fun v => 2*i2P2Ul_marked q 1 0 T (u,v) -
        i2P2Ul_marked q 1 0 (fun _ => 1) (u,v)) = (Ioo 0 V).indicator W0 := by
      ext v
      by_cases hv : v ∈ Ioo 0 V
      · simp only [i2P2Ul_marked, indicator_of_mem hv, indicator_of_mem ((mem_iff v).2 hv),
          W0, one_mul, zero_mul, add_zero]
        ring
      · simp only [i2P2Ul_marked, indicator_of_notMem hv,
          indicator_of_notMem (fun h => hv ((mem_iff v).1 h)), mul_zero, sub_zero]
    have e1 : (fun v => 2*i2P2Ul_marked q 0 1 T (u,v) -
        i2P2Ul_marked q 0 1 (fun _ => 1) (u,v)) = (Ioo 0 V).indicator W1 := by
      ext v
      by_cases hv : v ∈ Ioo 0 V
      · simp only [i2P2Ul_marked, indicator_of_mem hv, indicator_of_mem ((mem_iff v).2 hv),
          W1, one_mul, zero_mul, zero_add]
        ring
      · simp only [i2P2Ul_marked, indicator_of_notMem hv,
          indicator_of_notMem (fun h => hv ((mem_iff v).1 h)), mul_zero, sub_zero]
    change Integrable (fun v => 2*i2P2Ul_marked q 1 0 T (u,v) -
      i2P2Ul_marked q 1 0 (fun _ => 1) (u,v)) at hi0
    change Integrable (fun v => 2*i2P2Ul_marked q 0 1 T (u,v) -
      i2P2Ul_marked q 0 1 (fun _ => 1) (u,v)) at hi1
    rw [e0, integrable_indicator_iff measurableSet_Ioo] at hi0
    rw [e1, integrable_indicator_iff measurableSet_Ioo] at hi1
    have he : (fun v => 2*f (u,v)-g (u,v)) =
        (Ioo 0 V).indicator (fun v => a*W0 v+b*W1 v) := by
      ext v
      by_cases hv : v ∈ Ioo 0 V
      · simp only [f, g, i2P2Ul_marked, indicator_of_mem hv, indicator_of_mem ((mem_iff v).2 hv),
          W0, W1]
        ring
      · simp only [f, g, i2P2Ul_marked, indicator_of_notMem hv,
          indicator_of_notMem (fun h => hv ((mem_iff v).1 h)), mul_zero, sub_zero]
    change (∫ v, 2*f (u,v)-g (u,v)) =
      (Ioo (0 : ℝ) 1).indicator (fun u => a*i2P2Ul_W0 q u+b*i2P2Ul_W1 q u) u
    rw [he, integral_indicator measurableSet_Ioo, indicator_of_mem hU,
      integral_add (hi0.const_mul a) (hi1.const_mul b), integral_const_mul, integral_const_mul]
    obtain ⟨h0,h1⟩ := integral_i2P2Ul_sym_slice hq hU hu
    exact congrArg₂ (· + ·) (congrArg (a*·) h0) (congrArg (b*·) h1)
  · have hn v : (u,v) ∉ i2P2UlTri q := fun h => hU h.1
    change (∫ v, 2*f (u,v)-g (u,v)) =
      (Ioo (0 : ℝ) 1).indicator (fun u => a*i2P2Ul_W0 q u+b*i2P2Ul_W1 q u) u
    simp only [f, g, i2P2Ul_marked, indicator_of_notMem hU, indicator_of_notMem (hn _),
      mul_zero, sub_zero, integral_zero]

/-- At fixed positive `q`, the reduced simplex weights are integrable. -/
theorem integrableOn_i2P2Ul_W {q : ℝ} (hq : 0 < q) (a b : ℝ) :
    IntegrableOn (fun u => a*i2P2Ul_W0 q u+b*i2P2Ul_W1 q u) (Ioo 0 1) := by
  obtain ⟨hi,he⟩ := i2P2Ul_marked_marginal hq a b
  exact (integrable_indicator_iff measurableSet_Ioo).1 (hi.congr he)

/-- The signed marginal in the shifted photon variable. -/
@[expose] noncomputable def i2P2Ul_marginal (q : ℝ) : ℝ :=
  (∫ u in Ioo (0 : ℝ) 1, (log q*i2P2Ul_elM q+i2P2Ul_elN q)*i2P2Ul_W0 q u+
    i2P2Ul_elM q*i2P2Ul_W1 q u)/q

private theorem i2P2Ul_fold_marginal {q : ℝ} (hq : 0 < q) :
    (∫ p : ℝ × ℝ, i2P2Ul_fold (q,p)) = i2P2Ul_marginal q := by
  let a := log q*i2P2Ul_elM q+i2P2Ul_elN q
  let b := i2P2Ul_elM q
  let T := i2P2Ul_capArg q
  let f := i2P2Ul_marked q a b T
  let g := i2P2Ul_marked q a b (fun _ => 1)
  have hc : Measurable T := by unfold T i2P2Ul_capArg; fun_prop
  have hf : Integrable f := integrable_i2P2Ul_marked hq a b hc (fun _ hp => i2P2Ul_capArg_mem hp)
  have hg : Integrable g := integrable_i2P2Ul_marked hq a b measurable_const (fun _ _ => by simp)
  have hf' : Integrable (fun p : ℝ × ℝ => f p.swap) := by
    rw [Measure.volume_eq_prod] at hf ⊢
    exact hf.swap
  have he (p : ℝ × ℝ) : i2P2Ul_fold (q,p) = (f p+f p.swap-g p)/q :=
    i2P2Ul_fold_marked q p.1 p.2
  have hx : (∫ p : ℝ × ℝ, f p.swap) = ∫ p : ℝ × ℝ, f p := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_swap f
  simp_rw [he, integral_div]
  have hsum : Integrable (fun p : ℝ × ℝ => f p + f p.swap) := hf.add hf'
  rw [integral_sub hsum hg, integral_add hf hf', hx]
  have hs : (∫ p : ℝ × ℝ, 2*f p-g p) = (∫ p : ℝ × ℝ, f p)+(∫ p : ℝ × ℝ, f p)-
      (∫ p : ℝ × ℝ, g p) := by
    have h2 : Integrable (fun p : ℝ × ℝ => 2*f p) := hf.const_mul 2
    rw [integral_sub h2 hg, integral_const_mul]
    ring
  rw [← hs]
  have H := (hf.const_mul 2).sub hg
  change Integrable (fun p : ℝ × ℝ => 2*f p-g p) at H
  rw [Measure.volume_eq_prod] at H ⊢
  rw [integral_prod _ H, i2P2Ul_marginal]
  congr 1
  rw [← integral_indicator measurableSet_Ioo]
  exact integral_congr_ae (i2P2Ul_marked_marginal hq a b).2

private theorem i2P2Ul_fold_eq_marginal_ae :
    (fun q : ℝ => ∫ p : ℝ × ℝ, i2P2Ul_fold (q,p)) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator i2P2Ul_marginal := by
  refine Eventually.of_forall fun q => ?_
  by_cases hq : 0 < q
  · rw [indicator_of_mem (show q ∈ Ioi (0 : ℝ) from hq)]
    exact i2P2Ul_fold_marginal hq
  · rw [indicator_of_notMem (show q ∉ Ioi (0 : ℝ) from hq)]
    have he (p : ℝ × ℝ) : i2P2Ul_fold (q,p) = 0 := by
      unfold i2P2Ul_fold
      refine ite_eq_right (fun (h : (q,p) ∈ i2P2UlFoldDom) => ?_)
      exact hq ((mul_nonneg h.1.1.le h.2.1.1.le).trans_lt h.2.2)
    simp only [he, integral_zero]

theorem integrableOn_i2P2Ul_marginal : IntegrableOn i2P2Ul_marginal (Ioi 0) := by
  have hi := integrable_i2P2Ul_fold
  rw [Measure.volume_eq_prod] at hi
  exact (integrable_indicator_iff measurableSet_Ioi).1
    (hi.integral_prod_left.congr i2P2Ul_fold_eq_marginal_ae)

theorem integral_i2P2Ul_eq_marginal :
    ∫ p in i2Dom, i2P2Ul p = ∫ q in Ioi 0, i2P2Ul_marginal q := by
  have hi := integrable_i2P2Ul_fold
  rw [Measure.volume_eq_prod] at hi
  rw [integral_i2P2Ul_eq_fold, Measure.volume_eq_prod, integral_prod _ hi,
    ← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae i2P2Ul_fold_eq_marginal_ae

end QED.ThreeLoopD
