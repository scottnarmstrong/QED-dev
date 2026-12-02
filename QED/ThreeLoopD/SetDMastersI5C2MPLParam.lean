/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLDelete
public import QED.ThreeLoopD.SetDMastersI5C2PoleBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parameter differentiation of the seven-pole integrals

Uniform HPL bounds on the deletion formula allow differentiation under each
integral. The fundamental theorem of calculus identifies the resulting
integral with the deletion formula evaluated at its upper endpoint.
-/

public section

open Set Filter Topology MeasureTheory
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

private theorem edgeDeletions_zero_coeff (s : ℝ) {w : List I5C2Pole}
    (hw : AllZero (w.map shadow)) :
    ∀ p ∈ edgeDeletions s w, p.1 = 0 := by
  induction w with
  | nil => simp [edgeDeletions]
  | cons a w ih =>
    have hw' : AllZero (a.shadow :: w.map shadow) := hw
    obtain ⟨ha, htail⟩ := allZero_cons.1 hw'
    have := (shadow_eq_zero_iff a).1 ha
    subst a
    cases w with
    | nil => simp [edgeDeletions, edge]
    | cons b w =>
      have hb' : AllZero (b.shadow :: w.map shadow) := htail
      obtain ⟨hb, _⟩ := allZero_cons.1 hb'
      have := (shadow_eq_zero_iff b).1 hb
      subst b
      intro p hp
      simp only [edgeDeletions, edge, sub_self, zero_div, neg_zero, List.mem_cons,
        List.mem_map] at hp
      rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
      · rfl
      · rfl
      · apply ih htail q
        simpa only [edgeDeletions, edge, sub_self, zero_div, neg_zero] using hq

theorem deletionDerivative_of_allZero (s : ℝ) {w : List I5C2Pole}
    (hw : AllZero (w.map shadow)) (x : ℝ) : deletionDerivative s w x = 0 := by
  cases w with
  | nil => rfl
  | cons a w =>
    have ha := (shadow_eq_zero_iff a).1 (allZero_cons.1 hw).1
    subst a
    rw [deletionDerivative, boundary_zero_pole, zero_mul, zero_add]
    unfold evalDeletions
    rw [List.map_congr_left (g := fun _ => (0 : ℂ))
      (fun p hp => by rw [edgeDeletions_zero_coeff s hw p hp, zero_mul])]
    simp

theorem continuousOn_deletionDerivative {s : ℝ} (hs : s ∈ Ioo 0 1)
    (w : List I5C2Pole) : ContinuousOn (deletionDerivative s w) (Ioo 0 1) := by
  cases w with
  | nil => exact continuousOn_const
  | cons a w =>
    exact fun _ hx => (hasDerivAt_deletionDerivative_cons hs hx a w).continuousAt.continuousWithinAt

@[expose] noncomputable def paramDensity (s : ℝ) (a : I5C2Pole) (w : List I5C2Pole)
    (x : ℝ) : ℂ :=
  speed s a * kernel s a x ^ 2 * iterated s w x + kernel s a x * deletionDerivative s w x

theorem continuousOn_paramDensity {s : ℝ} (hs : s ∈ Ioo 0 1)
    (a : I5C2Pole) (w : List I5C2Pole) : ContinuousOn (paramDensity s a w) (Ioo 0 1) := by
  unfold paramDensity
  exact ((continuousOn_const.mul ((continuousOn_kernel hs a).pow 2)).mul
    (continuousOn_iterated hs w)).add
    ((continuousOn_kernel hs a).mul (continuousOn_deletionDerivative hs w))

theorem norm_iterated_le_of_normFactor_le {s x F : ℝ} (hs : s ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) (hF : normFactor s ≤ F) (w : List I5C2Pole) :
    ‖iterated s w x‖ ≤ F ^ w.length * |hpl (w.map shadow) x| := by
  have hn : 0 ≤ normFactor s := (by norm_num : (0 : ℝ) ≤ 2).trans (normFactor_ge_two hs)
  exact (norm_iterated_le hs hx w).trans <|
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hF _) (abs_nonneg _)

private theorem norm_paramDensity_le {s x F C : ℝ} (hs : s ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (hF : normFactor s ≤ F) (hC : 0 ≤ C) (a : I5C2Pole) (w : List I5C2Pole)
    (hp : ‖speed s a * kernel s a x ^ 2‖ ≤ C * a.shadow.kernel x)
    (hd : ‖deletionDerivative s w x‖ ≤ (F + C) ^ w.length * |hpl (w.map shadow) x|) :
    ‖paramDensity s a w x‖ ≤
      (F + C) ^ (a :: w).length * (a.shadow.kernel x * |hpl (w.map shadow) x|) := by
  have hF0 : 0 ≤ F := (by norm_num : (0 : ℝ) ≤ 2).trans ((normFactor_ge_two hs).trans hF)
  have hk : 0 ≤ a.shadow.kernel x :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_shadow_kernel a hx)
  have hw := norm_iterated_le_of_normFactor_le hs hx (hF.trans (le_add_of_nonneg_right hC)) w
  have hK := (norm_kernel_le hs hx a).trans (mul_le_mul_of_nonneg_right hF hk)
  unfold paramDensity
  calc
    _ ≤ ‖speed s a * kernel s a x ^ 2 * iterated s w x‖ +
      ‖kernel s a x * deletionDerivative s w x‖ := norm_add_le _ _
    _ ≤ (C * a.shadow.kernel x) * ((F + C) ^ w.length * |hpl (w.map shadow) x|) +
      (F * a.shadow.kernel x) * ((F + C) ^ w.length * |hpl (w.map shadow) x|) := by
      simp only [norm_mul] at hp ⊢
      exact add_le_add (mul_le_mul hp hw (norm_nonneg _) (mul_nonneg hC hk))
        (mul_le_mul hK hd (norm_nonneg _) (mul_nonneg hF0 hk))
    _ = _ := by rw [List.length_cons, pow_succ]; ring

private theorem intervalIntegrable_paramDensity {s x F C : ℝ} (hs : s ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) {a : I5C2Pole} {w : List I5C2Pole}
    (haw : ¬AllZero ((a :: w).map shadow))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ‖paramDensity s a w t‖ ≤
      (F + C) ^ (a :: w).length * (a.shadow.kernel t * |hpl (w.map shadow) t|)) :
    IntervalIntegrable (paramDensity s a w) volume 0 x := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2
  refine (intervalIntegrable_shadow_abs hx haw ((F + C) ^ (a :: w).length)).1.mono' ?_ ?_
  · exact ((continuousOn_paramDensity hs a w).mono
      (fun _ ht => ⟨ht.1, ht.2.trans_lt hx.2⟩)).aestronglyMeasurable measurableSet_Ioc
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht =>
      h t ⟨ht.1, ht.2.trans_lt hx.2⟩)

private theorem integral_paramDensity_eq {s x : ℝ} (hs : s ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) {a : I5C2Pole} {w : List I5C2Pole}
    (hi : IntervalIntegrable (paramDensity s a w) volume 0 x) :
    (∫ t in (0 : ℝ)..x, paramDensity s a w t) = deletionDerivative s (a :: w) x := by
  simpa only [sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f' := paramDensity s a w)
    hx.1 (fun _ ht => hasDerivAt_deletionDerivative_cons hs ⟨ht.1, ht.2.trans hx.2⟩ a w)
    hi (tendsto_deletionDerivative_zero hs (a :: w))
    (((continuousOn_deletionDerivative hs (a :: w)).continuousAt
      (isOpen_Ioo.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds)

theorem norm_deletionDerivative_le {s F C : ℝ} (hs : s ∈ Ioo 0 1)
    (hF : normFactor s ≤ F) (hC : 0 ≤ C)
    (hP : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ a : I5C2Pole,
      ‖speed s a * kernel s a x ^ 2‖ ≤ C * a.shadow.kernel x) (w : List I5C2Pole) :
    ∀ x ∈ Ioo (0 : ℝ) 1,
      ‖deletionDerivative s w x‖ ≤ (F + C) ^ w.length * |hpl (w.map shadow) x| := by
  have hF0 : 0 ≤ F := (by norm_num : (0 : ℝ) ≤ 2).trans ((normFactor_ge_two hs).trans hF)
  induction w with
  | nil => intro x hx; simp [deletionDerivative]
  | cons a w ih =>
    intro x hx
    by_cases hw : AllZero ((a :: w).map shadow)
    · rw [deletionDerivative_of_allZero s hw, norm_zero]
      positivity
    · have h t (ht : t ∈ Ioo (0 : ℝ) 1) :=
        norm_paramDensity_le hs ht hF hC a w (hP t ht a) (ih t ht)
      rw [← integral_paramDensity_eq hs hx (intervalIntegrable_paramDensity hs hx hw h)]
      have hb := intervalIntegral.norm_integral_le_of_norm_le hx.1.le
        (ae_of_all _ fun t ht => h t ⟨ht.1, ht.2.trans_lt hx.2⟩)
        (intervalIntegrable_shadow_abs hx hw ((F + C) ^ (a :: w).length))
      rw [intervalIntegral.integral_const_mul, intervalIntegral_shadow_abs hw hx] at hb
      exact hb

/-- Differentiation in the pole parameter deletes each letter in turn with the
difference of its two neighboring logarithmic derivatives. -/
theorem hasDerivAt_iterated_param (w : List I5C2Pole) {s x : ℝ}
    (hs : s ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun y => iterated y w x) (deletionDerivative s w x) s := by
  induction w generalizing s x with
  | nil => exact hasDerivAt_const s 1
  | cons a w ih =>
    by_cases hw : AllZero ((a :: w).map shadow)
    · rw [deletionDerivative_of_allZero s hw,
        show (fun y => iterated y (a :: w) x) = _ from
          funext (fun y => iterated_of_allZero hw y x)]
      exact hasDerivAt_const s _
    · obtain ⟨r, hr, hrs⟩ := exists_between hs.1
      obtain ⟨d, hsd, hd⟩ := exists_between hs.2
      obtain ⟨C, hC, hP⟩ := exists_uniform_kernel_param_bound hr hd
      let F := normFactor d
      have hI (y : ℝ) (hy : y ∈ Icc r d) : y ∈ Ioo (0 : ℝ) 1 :=
        ⟨hr.trans_le hy.1, hy.2.trans_lt hd⟩
      have hF (y : ℝ) (hy : y ∈ Icc r d) : normFactor y ≤ F :=
        normFactor_mono (hI y hy).1.le hy.2 hd
      have hs' : s ∈ Icc r d := ⟨hrs.le, hsd.le⟩
      have hBound (y : ℝ) (hy : y ∈ Icc r d) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          ‖paramDensity y a w t‖ ≤
            (F + C) ^ (a :: w).length * (a.shadow.kernel t * |hpl (w.map shadow) t|) :=
        norm_paramDensity_le (hI y hy) ht (hF y hy) hC a w (hP y hy t ht a)
          (norm_deletionDerivative_le (hI y hy) (hF y hy) hC (hP y hy) w t ht)
      have hdens := intervalIntegrable_paramDensity hs hx hw (hBound s hs')
      have hct (y : ℝ) (hy : y ∈ Icc r d) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) x) :
          HasDerivAt (fun z => kernel z a t * iterated z w t) (paramDensity y a w t) y := by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hx.2⟩
        exact (hasDerivAt_kernel_param (hI y hy) ht' a).mul (ih (hI y hy) ht')
      have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Ioc 0 x)) (s := Icc r d)
        (F := fun y t => kernel y a t * iterated y w t)
        (F' := fun y => paramDensity y a w) (Icc_mem_nhds hrs hsd)
        (by filter_upwards [Icc_mem_nhds hrs hsd] with y hy
            using (intervalIntegrable_iterated_cons (hI y hy) hx hw).1.aestronglyMeasurable)
        (intervalIntegrable_iterated_cons hs hx hw).1 hdens.1.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun t ht y hy =>
          hBound y hy t ⟨ht.1, ht.2.trans_lt hx.2⟩)
        (intervalIntegrable_shadow_abs hx hw ((F + C) ^ (a :: w).length)).1
        ((ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun t ht y hy => hct y hy t ht)
      have hd' := he.2
      rw [← intervalIntegral.integral_of_le hx.1.le, integral_paramDensity_eq hs hx hdens] at hd'
      apply hd'.congr_of_eventuallyEq
      filter_upwards [] with y
      rw [congrFun (iterated_cons_of_not_allZero hw y) x, intervalIntegral.integral_of_le hx.1.le]

end QED.ThreeLoopD.I5C2Pole
