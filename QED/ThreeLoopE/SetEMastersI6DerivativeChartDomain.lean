/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeChart
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Domain of the affine chart for the logarithmic period

The four coordinates are ordered as q, h, w, z. Inverting the quadratic
in w uses the root in the half-interval below one half.
-/

public section

open Set Real

namespace QED.ThreeLoopE

/-- Domain in the order of the four chart coordinates. -/
@[expose] def i6DerivDomain : Set (Fin 4 → ℝ) :=
  {p | p 2 ∈ Ioo (0 : ℝ) (1 / 2) ∧ p 0 ∈ Ioo (p 2) (1 - p 2) ∧
    p 3 ∈ Ioo (0 : ℝ) (p 1)}

/-- Chart into the positive orthant, ordered as c, n, m, a. -/
@[expose] noncomputable def i6DerivChart (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![i6ChartC (p 0), i6ChartN (p 0) (p 1), i6ChartM (p 2) (p 0) (p 1),
    i6ChartA (p 2) (p 0) (p 1) (p 3)]

/-- The chart's domain is measurable. -/
theorem i6_derivDomain_measurable : MeasurableSet i6DerivDomain := by
  change MeasurableSet {p : Fin 4 → ℝ |
    (0 < p 2 ∧ p 2 < 1 / 2) ∧ (p 2 < p 0 ∧ p 0 < 1 - p 2) ∧ (0 < p 3 ∧ p 3 < p 1)}
  exact ((measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
    (measurableSet_lt (measurable_pi_apply 2) measurable_const)).inter
      (((measurableSet_lt (measurable_pi_apply 2) (measurable_pi_apply 0)).inter
        (measurableSet_lt (measurable_pi_apply 0)
          (measurable_const.sub (measurable_pi_apply 2)))).inter
            ((measurableSet_lt measurable_const (measurable_pi_apply 3)).inter
              (measurableSet_lt (measurable_pi_apply 3) (measurable_pi_apply 1))))

private theorem i6_derivV_expand (w q : ℝ) : i6DerivV w q = q * (1 - q) - i6DerivW w := by
  unfold i6DerivV i6DerivW
  ring

private theorem i6_chartM_scale (w q h : ℝ) :
    i6ChartM w q h =
      (q * (h + 1 - q) / h) * i6DerivW w / (q * (1 - q) - i6DerivW w) := by
  rw [← i6_derivV_expand]
  unfold i6ChartM
  ring

private theorem i6W_strictMono : StrictMonoOn i6DerivW (Ioo (0 : ℝ) (1 / 2)) := by
  intro u hu v hv huv
  have hh : 0 < 1 - (u + v) := by linarith [hu.2, hv.2]
  have h := mul_pos (sub_pos.mpr huv) hh
  unfold i6DerivW
  nlinarith only [h]

private theorem i6_deriv_chart_witness {c n m a : ℝ}
    (hc : 0 < c) (hn : 0 < n) (hm : 0 < m) (ha : 0 < a) :
    ∃ p ∈ i6DerivDomain, i6DerivChart p = ![c, n, m, a] := by
  let q := c / (1 + c)
  let h := c / n
  let J := q * (h + 1 - q) / h
  let T := q * (1 - q)
  let W := m * T / (m + J)
  let w := (1 - sqrt (1 - 4 * W)) / 2
  have hq0 : 0 < q := by unfold q; positivity
  have hq1 : 0 < 1 - q := by
    apply sub_pos.mpr
    apply (div_lt_one (by positivity : 0 < 1 + c)).mpr
    linarith
  have hh : 0 < h := by unfold h; positivity
  have hT : 0 < T := by unfold T; positivity
  have hJ : 0 < J := by
    have H : 0 < h + 1 - q := by linarith
    unfold J
    positivity
  have hW : 0 < W := by unfold W; positivity
  have hWT : W < T := by
    unfold W
    apply (div_lt_iff₀ (by positivity : 0 < m + J)).mpr
    nlinarith only [mul_pos hT hJ]
  have hT4 : T ≤ 1 / 4 := by unfold T; nlinarith only [sq_nonneg (q - 1 / 2)]
  have hs : 0 < 1 - 4 * W := by linarith
  have hssq := sq_sqrt hs.le
  have hs0 := sqrt_pos.2 hs
  have hs1 : sqrt (1 - 4 * W) < 1 := by
    nlinarith only [hssq, hW, sq_nonneg (sqrt (1 - 4 * W) - 1)]
  have hw : w ∈ Ioo (0 : ℝ) (1 / 2) := by
    unfold w
    exact ⟨by linarith, by linarith⟩
  have eW : i6DerivW w = W := by unfold i6DerivW w; nlinarith only [hssq]
  have hv : 0 < (q - w) * (1 - q - w) := by
    change 0 < i6DerivV w q
    rw [i6_derivV_expand, eW]
    exact sub_pos.mpr hWT
  have hq : q ∈ Ioo w (1 - w) := by
    rcases (mul_pos_iff.mp hv) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith [hw.2]
  let r := i6ChartR w q h
  have hr : 0 < r := by
    have hw0 := hw.1
    have hw1 : 0 < 1 - w := by linarith [hw.2]
    have hw2 : 0 < h + 1 - w := by linarith
    have hh2 : 0 < h + 1 - q := by linarith
    unfold r i6ChartR i6DerivW i6DerivH
    positivity
  let z := r * h / (r + a)
  have hz0 : 0 < z := by unfold z; positivity
  have hz : z ∈ Ioo (0 : ℝ) h := by
    refine ⟨hz0, ?_⟩
    change r * h / (r + a) < h
    apply (div_lt_iff₀ (by positivity : 0 < r + a)).mpr
    nlinarith only [mul_pos hh ha]
  have ec : i6ChartC q = c := by
    unfold i6ChartC q
    field_simp
    ring
  have en : i6ChartN q h = n := by unfold i6ChartN h; rw [ec]; field_simp
  have em : i6ChartM w q h = m := by
    rw [i6_chartM_scale, eW]
    change J * W / (T - W) = m
    apply (div_eq_iff (sub_pos.mpr hWT).ne').mpr
    unfold W
    field_simp
    ring
  have ea : i6ChartA w q h z = a := by
    change r * (h - z) / z = a
    apply (div_eq_iff hz0.ne').mpr
    unfold z
    field_simp
    ring
  refine ⟨![q, h, w, z], ⟨hw, hq, hz⟩, ?_⟩
  funext i
  fin_cases i <;> simpa only [i6DerivChart, Matrix.cons_val_zero, Matrix.cons_val_succ]
    using (by first | exact ec | exact en | exact em | exact ea)

private theorem i6_chart_q_eq {q q' : ℝ}
    (hq : 0 < 1 - q) (hq' : 0 < 1 - q') (he : i6ChartC q = i6ChartC q') : q = q' := by
  unfold i6ChartC at he
  field_simp at he
  linear_combination he

private theorem i6_chart_w_eq {w w' q h : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hw' : w' ∈ Ioo (0 : ℝ) (1 / 2))
    (hq : q ∈ Ioo w (1 - w)) (hq' : q ∈ Ioo w' (1 - w')) (hh : 0 < h)
    (he : i6ChartM w q h = i6ChartM w' q h) : w = w' := by
  let J := q * (h + 1 - q) / h
  let T := q * (1 - q)
  have hq0 := hw.1.trans hq.1
  have hq1 : 0 < 1 - q := by linarith [hw.1, hq.2]
  have hJ : 0 < J := by
    have ht : 0 < h + 1 - q := by linarith
    unfold J
    positivity
  have hT : 0 < T := by unfold T; positivity
  have hv : 0 < T - i6DerivW w := by
    change 0 < q * (1 - q) - i6DerivW w
    rw [← i6_derivV_expand]
    exact mul_pos (sub_pos.mpr hq.1) (by linarith [hq.2])
  have hv' : 0 < T - i6DerivW w' := by
    change 0 < q * (1 - q) - i6DerivW w'
    rw [← i6_derivV_expand]
    exact mul_pos (sub_pos.mpr hq'.1) (by linarith [hq'.2])
  rw [i6_chartM_scale, i6_chartM_scale] at he
  change J * i6DerivW w / (T - i6DerivW w) =
    J * i6DerivW w' / (T - i6DerivW w') at he
  field_simp at he
  have hf : T * (i6DerivW w - i6DerivW w') = 0 := by linear_combination he
  exact i6W_strictMono.injOn hw hw'
    (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hT.ne'))

/-- The derivative chart is bijective onto the positive orthant. -/
theorem i6_derivChart_bijOn :
    BijOn i6DerivChart i6DerivDomain {p : Fin 4 → ℝ | ∀ i, 0 < p i} := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp i
    obtain ⟨hw, hq, hz⟩ := hp
    obtain ⟨ha, hc, hm, hn⟩ := i6_chart_params_pos hw hq hz
    fin_cases i <;> first | exact ha | exact hc | exact hm | exact hn
  · intro p hp p' hp' he
    obtain ⟨hw, hq, hz⟩ := hp
    obtain ⟨hw', hq', hz'⟩ := hp'
    have hq1 : 0 < 1 - p 0 := by linarith [hw.1, hq.2]
    have hq1' : 0 < 1 - p' 0 := by linarith [hw'.1, hq'.2]
    have eq := i6_chart_q_eq hq1 hq1' (congrFun he 0)
    have h0 := hz.1.trans hz.2
    have h0' := hz'.1.trans hz'.2
    have eh : p 1 = p' 1 := by
      have hc : 0 < i6ChartC (p 0) := (i6_chart_params_pos hw hq hz).2.1
      have h : i6ChartN (p 0) (p 1) = i6ChartN (p' 0) (p' 1) := congrFun he 1
      rw [← eq] at h
      unfold i6ChartN at h
      have h := (div_eq_div_iff h0.ne' h0'.ne').mp h
      exact (mul_left_cancel₀ hc.ne' h).symm
    have ew : p 2 = p' 2 := by
      have h : i6ChartM (p 2) (p 0) (p 1) = i6ChartM (p' 2) (p' 0) (p' 1) := congrFun he 2
      rw [← eq, ← eh] at h
      rw [← eq] at hq'
      exact i6_chart_w_eq hw hw' hq hq' h0 h
    have ez : p 3 = p' 3 := by
      let r := i6ChartR (p 2) (p 0) (p 1)
      have hr : 0 < r := by
        have h : 0 < i6ChartA (p 2) (p 0) (p 1) (p 3) := (i6_chart_params_pos hw hq hz).1
        rw [i6ChartA, div_pos_iff] at h
        exact pos_of_mul_pos_left (h.resolve_right (by
          intro h; exact hz.1.not_gt h.2)).1 (sub_pos.mpr hz.2).le
      have h : i6ChartA (p 2) (p 0) (p 1) (p 3) =
          i6ChartA (p' 2) (p' 0) (p' 1) (p' 3) := congrFun he 3
      rw [← eq, ← eh, ← ew] at h
      change r * (p 1 - p 3) / p 3 = r * (p 1 - p' 3) / p' 3 at h
      have hz0 := hz.1
      have hz0' := hz'.1
      field_simp at h
      have hh : p 1 * (p' 3 - p 3) = 0 := by linear_combination h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h0.ne')).symm
    funext i
    fin_cases i <;> first | exact eq | exact eh | exact ew | exact ez
  · intro p hp
    obtain ⟨p', hpd, h⟩ := i6_deriv_chart_witness (hp 0) (hp 1) (hp 2) (hp 3)
    refine ⟨p', hpd, h.trans ?_⟩
    funext i
    fin_cases i <;> rfl

end QED.ThreeLoopE
