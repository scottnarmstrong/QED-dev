/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLEscape
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Words in the three poles at zero, one, and above one

On this subalphabet the real HPL kernels bound the moving-pole kernels
with unit constant. The above-one pole coalesces with one at parameter
zero and escapes to infinity at parameter one.
-/

public section

open Set Filter Topology MeasureTheory
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

/-- Sign of the fixed HPL kernel with the pole convention used for the outer variable. -/
@[expose] def collapseSign : I5C2Pole → ℂ
  | .one | .aboveOne => -1
  | _ => 1

/-- The limiting HPL at parameter zero with each pole collapsed to its real letter. -/
@[expose] noncomputable def collapsedHPL (w : List I5C2Pole) (t : ℝ) : ℂ :=
  (w.map collapseSign).prod * (hpl (w.map shadow) t : ℂ)

private theorem norm_sub_aboveOne_ge_both {s t : ℝ} (hs : s ∈ Ioo 0 1)
    (ht : t ∈ Ioo 0 1) :
    1 - t ≤ ‖(t : ℂ) - position s .aboveOne‖ ∧
      (s ^ 2 / (1 - s ^ 2)) ≤ ‖(t : ℂ) - position s .aboveOne‖ := by
  have hs0 := hs.1
  have hs1 := hs.2
  have ht1 := ht.2
  have hsq : 0 < 1 - s ^ 2 := by nlinarith
  have h : (1 - s ^ 2)⁻¹ = 1 + s ^ 2 / (1 - s ^ 2) := by
    field_simp
    ring
  rw [position, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, h]
  have hq : 0 ≤ s ^ 2 / (1 - s ^ 2) := div_nonneg (sq_nonneg _) hsq.le
  exact ⟨(by linarith : 1 - t ≤ -(t - (1 + s ^ 2 / (1 - s ^ 2)))).trans (neg_le_abs _),
    (by linarith : s ^ 2 / (1 - s ^ 2) ≤ -(t - (1 + s ^ 2 / (1 - s ^ 2)))).trans
      (neg_le_abs _)⟩

private theorem norm_kernel_le_shadow {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1)
    {a : I5C2Pole} (ha : ¬Escapes a) :
    ‖kernel s a t‖ ≤ a.shadow.kernel t := by
  rw [kernel, norm_inv]
  cases a
  case zero =>
    simp [shadow, position, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  case one =>
    rw [position, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.2.le), neg_sub]
    rfl
  case aboveOne =>
    exact inv_anti₀ (sub_pos.mpr ht.2) (norm_sub_aboveOne_ge_both hs ht).1
  all_goals exact (ha trivial).elim

private theorem norm_iterated_le_shadow {s x : ℝ} (hs : s ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (w : List I5C2Pole) (hw : ∀ a ∈ w, ¬Escapes a) :
    ‖iterated s w x‖ ≤ |hpl (w.map shadow) x| := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    by_cases hz : AllZero ((a :: w).map shadow)
    · rw [iterated_of_allZero hz, Complex.norm_real, Real.norm_eq_abs]
    have htail : ∀ b ∈ w, ¬Escapes b := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have h (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) x) :
        ‖kernel s a t * iterated s w t‖ ≤ a.shadow.kernel t * |hpl (w.map shadow) t| := by
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hx.2⟩
      rw [norm_mul]
      exact mul_le_mul (norm_kernel_le_shadow hs ht' (hw a (List.mem_cons_self ..))) (ih ht' htail)
        (norm_nonneg _) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_shadow_kernel a ht'))
    have hi := intervalIntegral.norm_integral_le_of_norm_le hx.1.le (ae_of_all _ h)
      (by simpa only [one_mul] using intervalIntegrable_shadow_abs hx hz 1)
    rw [congrFun (iterated_cons_of_not_allZero hz s) x]
    rwa [intervalIntegral_shadow_abs hz hx] at hi

private theorem integrableOn_hpl_abs (w : List Letter) :
    IntegrableOn (fun t => |hpl w t|) (Ioo (0 : ℝ) 1) := by
  have h0 := intervalIntegrable_kernel_mul_hpl_one (a := Letter.negOne) (by decide)
    (w := w) (by simp)
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (h0.norm.const_mul 2)
  refine hi.mono' ((continuousOn_hpl w).abs.aestronglyMeasurable measurableSet_Ioo) ?_
  apply (ae_restrict_iff' measurableSet_Ioo).2
  exact ae_of_all _ fun t ht => by
    have hk : 1 / 2 ≤ Letter.negOne.kernel t := half_le_shadow_kernel .negInv ht
    have hk0 := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hk
    simp only [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg hk0]
    have h := mul_le_mul_of_nonneg_right hk (abs_nonneg (hpl w t))
    linarith

theorem tendsto_iterated_aboveOne_param_one {w : List I5C2Pole}
    (hw : ∀ a ∈ w, ¬Escapes a) :
    Tendsto (fun s => iterated s (.aboveOne :: w) 1) (𝓝[<] 1) (𝓝 0) := by
  have hz : ¬AllZero ((.aboveOne :: w).map shadow) := by simp [shadow]
  have h (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ‖kernel s .aboveOne t * iterated s w t‖ ≤
        ((1 - s ^ 2) / s ^ 2) * |hpl (w.map shadow) t| := by
    have hs0 := hs.1
    have hs1 := hs.2
    have hsq : 0 < 1 - s ^ 2 := by nlinarith
    have hk : ‖kernel s .aboveOne t‖ ≤ (1 - s ^ 2) / s ^ 2 := by
      rw [kernel, norm_inv, ← inv_div]
      exact inv_anti₀ (div_pos (sq_pos_of_pos hs0) hsq) (norm_sub_aboveOne_ge_both hs ht).2
    rw [norm_mul]
    exact mul_le_mul hk (norm_iterated_le_shadow hs ht w hw) (norm_nonneg _) (by positivity)
  have hb (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ‖iterated s (.aboveOne :: w) 1‖ ≤
        ((1 - s ^ 2) / s ^ 2) * (∫ t in Ioo (0 : ℝ) 1, |hpl (w.map shadow) t|) := by
    rw [congrFun (iterated_cons_of_not_allZero hz s) 1,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    exact MeasureTheory.norm_integral_le_of_norm_le
      ((integrableOn_hpl_abs (w.map shadow)).const_mul _)
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ (h s hs)))
  have ht : Tendsto (fun s : ℝ => (1 - s ^ 2) / s ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => (1 - s ^ 2) / s ^ 2) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have hlim := ht.mul_const (∫ t in Ioo (0 : ℝ) 1, |hpl (w.map shadow) t|)
  rw [zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs using hb s hs

private theorem tendsto_kernel_collapse {a : I5C2Pole} (ha : ¬Escapes a)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (fun s => kernel s a t) (𝓝[>] 0)
      (𝓝 (collapseSign a * (a.shadow.kernel t : ℂ))) := by
  have hcmp : ((t : ℂ) - 1)⁻¹ = -(↑((1 - t)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
      show t - 1 = -(1 - t) by ring, inv_neg]
  cases a
  case zero =>
    simp [collapseSign, kernel, position, shadow]
  case one =>
    simpa only [kernel, position, collapseSign, shadow, Letter.kernel_one, neg_one_mul, ← hcmp]
      using (tendsto_const_nhds : Tendsto (fun _ : ℝ => ((t : ℂ) - 1)⁻¹)
        (𝓝[>] 0) (𝓝 (((t : ℂ) - 1)⁻¹)))
  case aboveOne =>
    have hc : ContinuousAt (fun s => position s .aboveOne) 0 :=
      Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.inv₀ (by fun_prop) (by norm_num))
    have hpos : position 0 .aboveOne = 1 := by norm_num [position]
    have htc : ((t : ℂ) - position 0 .aboveOne) ≠ 0 := by
      rw [hpos, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht.2.ne)
    have hs : ContinuousAt (fun s => kernel s .aboveOne t) 0 :=
      (continuousAt_const.sub hc).inv₀ htc
    have h := hs.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have he : kernel 0 .aboveOne t = ((t : ℂ) - 1)⁻¹ := by rw [kernel, hpos]
    rw [he] at h
    simpa only [collapseSign, shadow, Letter.kernel_one, neg_one_mul, ← hcmp] using h
  all_goals exact (ha trivial).elim

private theorem collapsedHPL_of_allZero {w : List I5C2Pole} (hw : AllZero (w.map shadow))
    (x : ℝ) : collapsedHPL w x = (hpl (w.map shadow) x : ℂ) := by
  have he : (w.map collapseSign).prod = 1 := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      have h : AllZero (a.shadow :: w.map shadow) := hw
      obtain ⟨ha, ht⟩ := allZero_cons.1 h
      have := (shadow_eq_zero_iff a).1 ha
      subst a
      rw [List.map_cons, List.prod_cons, ih ht]
      simp only [collapseSign, one_mul]
  simp only [collapsedHPL, he, one_mul]

private theorem integral_collapsedHPL_cons {a : I5C2Pole} {w : List I5C2Pole} (x : ℝ)
    (hz : ¬AllZero ((a :: w).map shadow)) :
    (∫ t in (0 : ℝ)..x, collapseSign a * (a.shadow.kernel t : ℂ) * collapsedHPL w t) =
      collapsedHPL (a :: w) x := by
  unfold collapsedHPL
  simp only [List.map_cons, List.prod_cons, congrFun (hpl_cons_of_not_allZero hz) x]
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  push_cast
  ring

theorem tendsto_iterated_param_zero {w : List I5C2Pole} (hw : ∀ a ∈ w, ¬Escapes a)
    {x : ℝ} (hx : x ∈ Ioc 0 1) (hhead : x = 1 → ∀ u,
      w ≠ .one :: u ∧ w ≠ .aboveOne :: u) :
    Tendsto (fun s => iterated s w x) (𝓝[>] 0) (𝓝 (collapsedHPL w x)) := by
  induction w generalizing x with
  | nil => simp [collapsedHPL]
  | cons a w ih =>
    by_cases hz : AllZero ((a :: w).map shadow)
    · rw [collapsedHPL_of_allZero hz]
      exact tendsto_const_nhds.congr' (.of_forall fun s =>
        (iterated_of_allZero hz s x).symm)
    have ha := hw a (List.mem_cons_self ..)
    have hw' : ∀ b ∈ w, ¬Escapes b := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have hi : IntervalIntegrable
        (fun t => a.shadow.kernel t * hpl (w.map shadow) t) volume 0 x := by
      rcases hx.2.eq_or_lt with rfl | hx1
      · obtain ⟨h1, hA⟩ := hhead rfl w
        have hn : a.shadow ≠ Letter.one := by
          cases a <;> simp_all [shadow]
        exact intervalIntegrable_kernel_mul_hpl_one hn hz
      · exact intervalIntegrable_kernel_mul_hpl hz hx.1.le hx1
    let μ := volume.restrict (Ioo 0 x)
    let f (s t : ℝ) := kernel s a t * iterated s w t
    let g (t : ℝ) := collapseSign a * (a.shadow.kernel t : ℂ) * collapsedHPL w t
    have hloc : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    have hmeas : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (f s) μ := by
      filter_upwards [hloc] with s hs
      exact (((continuousOn_kernel hs a).mul (continuousOn_iterated hs w)).mono
        (fun _ ht => ⟨ht.1, ht.2.trans_le hx.2⟩)).aestronglyMeasurable measurableSet_Ioo
    have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂μ,
        ‖f s t‖ ≤ ‖a.shadow.kernel t * hpl (w.map shadow) t‖ := by
      filter_upwards [hloc] with s hs
      apply (ae_restrict_iff' measurableSet_Ioo).2
      exact ae_of_all _ fun t ht => by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hx.2⟩
        have hk : 0 ≤ a.shadow.kernel t :=
          (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_shadow_kernel a ht')
        change ‖kernel s a t * iterated s w t‖ ≤ _
        rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
        exact mul_le_mul (norm_kernel_le_shadow hs ht' ha) (norm_iterated_le_shadow hs ht' w hw')
          (norm_nonneg _) hk
    have hl : ∀ᵐ t ∂μ, Tendsto (fun s => f s t) (𝓝[>] 0) (𝓝 (g t)) := by
      apply (ae_restrict_iff' measurableSet_Ioo).2
      exact ae_of_all _ fun t ht => by
        have ht1 : t < 1 := ht.2.trans_le hx.2
        exact (tendsto_kernel_collapse ha ⟨ht.1, ht1⟩).mul
          (ih hw' ⟨ht.1, ht1.le⟩ (fun he => (ht1.ne he).elim))
    have hh := MeasureTheory.tendsto_integral_filter_of_dominated_convergence _
      hmeas hb ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).1 hi.norm) hl
    have he : (∫ t in Ioo 0 x, g t) = collapsedHPL (a :: w) x := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1.le]
      exact integral_collapsedHPL_cons x hz
    rw [he] at hh
    apply hh.congr'
    filter_upwards [] with s
    rw [congrFun (iterated_cons_of_not_allZero hz s) x,
      intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]

end QED.ThreeLoopD.I5C2Pole
