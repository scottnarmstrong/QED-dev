/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2PoleDiff
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order

/-!
# Uniform majorants for the pole kernels

Compact intervals of the pole parameter inside `(0,1)` give uniform bounds
for the kernels and their parameter derivatives in terms of real HPL kernels.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

theorem half_le_shadow_kernel (a : I5C2Pole) {v : ℝ} (hv : v ∈ Ioo 0 1) :
    1 / 2 ≤ a.shadow.kernel v := by
  have hv0 := hv.1
  have hv1 := hv.2
  cases a
  case zero =>
    change 1 / 2 ≤ v⁻¹
    rw [← one_div, le_div_iff₀ hv0]
    linarith
  case one | aboveOne =>
    change 1 / 2 ≤ (1 - v)⁻¹
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hv1)]
    linarith
  case negInv | negSubInv | posImag | negImag =>
    change 1 / 2 ≤ (1 + v)⁻¹
    rw [← one_div, le_div_iff₀ (show 0 < 1 + v by positivity)]
    linarith

theorem normFactor_mono {s d : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d) (hd : d < 1) :
    normFactor s ≤ normFactor d := by
  have hs2 : s ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hs hsd 2
  have hd0 := hs.trans hsd
  have hd2 : 0 < 1 - d ^ 2 := by nlinarith
  unfold normFactor
  exact div_le_div_of_nonneg_left (by positivity) hd2 (by linarith)

theorem sub_position_ne_zero_Icc {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Icc 0 1)
    {a : I5C2Pole} (ha0 : a ≠ .zero) (ha1 : a ≠ .one) :
    (v : ℂ) - position s a ≠ 0 := by
  rcases hv.1.eq_or_lt with he | hv0
  · subst v
    simpa using position_ne_zero hs ha0
  rcases hv.2.eq_or_lt with he | hv1
  · subst v
    rw [Complex.ofReal_one]
    exact sub_ne_zero.mpr (position_ne_one hs ha1).symm
  exact sub_position_ne_zero hs ⟨hv0, hv1⟩ a

private theorem continuousOn_position (a : I5C2Pole) {r d : ℝ} (hr : 0 < r) (hd : d < 1) :
    ContinuousOn (fun s => position s a) (Icc r d) :=
  fun _ hs => (hasDerivAt_position ⟨hr.trans_le hs.1, hs.2.trans_lt hd⟩ a).continuousAt
    |>.continuousWithinAt

private theorem continuousOn_speed (a : I5C2Pole) {r d : ℝ} (hr : 0 < r) (hd : d < 1) :
    ContinuousOn (fun s => speed s a) (Icc r d) := by
  have hs0 (s : ℝ) (hs : s ∈ Icc r d) : s ≠ 0 := (hr.trans_le hs.1).ne'
  have hs1 (s : ℝ) (hs : s ∈ Icc r d) : 1 - s ^ 2 ≠ 0 := by
    have hu := hs.2.trans_lt hd
    exact (by nlinarith [hr.trans_le hs.1] : 0 < 1 - s ^ 2).ne'
  have hI : ContinuousOn (fun s : ℝ => (s ^ 2)⁻¹) (Icc r d) :=
    ContinuousOn.inv₀ (by fun_prop) fun s hs => pow_ne_zero _ (hs0 s hs)
  cases a
  case zero | one => exact continuousOn_const
  case aboveOne =>
    exact Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => pow_ne_zero _ (hs1 s hs))
  case negInv | negSubInv =>
    exact Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => pow_ne_zero _ (hs0 s hs))
  case posImag =>
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hI.neg)
  case negImag =>
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hI)

private theorem exists_uniform_kernel_param_bound_letter
    {r d : ℝ} (hr : 0 < r) (hd : d < 1) (a : I5C2Pole) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc r d, ∀ v ∈ Ioo (0 : ℝ) 1,
      ‖speed s a * kernel s a v ^ 2‖ ≤ C * a.shadow.kernel v := by
  by_cases ha0 : a = .zero
  · subst a
    exact ⟨0, le_rfl, fun _ _ _ _ => by simp [speed]⟩
  by_cases ha1 : a = .one
  · subst a
    exact ⟨0, le_rfl, fun _ _ _ _ => by simp [speed]⟩
  let S := Icc r d ×ˢ Icc (0 : ℝ) 1
  have hfst : MapsTo Prod.fst S (Icc r d) := fun _ h => h.1
  have hK : ContinuousOn (fun p : ℝ × ℝ => kernel p.1 a p.2) S := by
    unfold kernel
    refine ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.sub
      ((continuousOn_position a hr hd).comp continuous_fst.continuousOn hfst)).inv₀ ?_
    exact fun _ hp => sub_position_ne_zero_Icc ⟨hr.trans_le hp.1.1, hp.1.2.trans_lt hd⟩ hp.2 ha0 ha1
  have hc : ContinuousOn (fun p : ℝ × ℝ => speed p.1 a * kernel p.1 a p.2 ^ 2) S :=
    ((continuousOn_speed a hr hd).comp continuous_fst.continuousOn hfst).mul (hK.pow 2)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨2 * max 0 M, by positivity, fun s hs v hv => ?_⟩
  calc
    ‖speed s a * kernel s a v ^ 2‖ ≤ M := hM (s, v) ⟨hs, Ioo_subset_Icc_self hv⟩
    _ ≤ max 0 M := le_max_right _ _
    _ ≤ 2 * max 0 M * a.shadow.kernel v := by
      have h := mul_le_mul_of_nonneg_left (half_le_shadow_kernel a hv)
        (show 0 ≤ 2 * max 0 M by positivity)
      linarith

theorem exists_uniform_kernel_param_bound {r d : ℝ} (hr : 0 < r) (hd : d < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc r d, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ a : I5C2Pole,
      ‖speed s a * kernel s a v ^ 2‖ ≤ C * a.shadow.kernel v := by
  classical
  let _ : Fintype I5C2Pole := Fintype.ofList
    [.zero, .one, .aboveOne, .negInv, .negSubInv, .posImag, .negImag] (by intro a; cases a <;> simp)
  choose c hc h using exists_uniform_kernel_param_bound_letter hr hd
  obtain ⟨M, hM⟩ := Finite.exists_le c
  refine ⟨M, (hc .zero).trans (hM .zero), fun s hs v hv a => (h a s hs v hv).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hM a) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans
    (half_le_shadow_kernel a hv))

end QED.ThreeLoopD.I5C2Pole
