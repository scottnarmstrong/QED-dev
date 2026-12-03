/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6TwoPhoton
public import QED.ThreeLoopE.SetEMastersI6LogRatio

/-!
# The remaining massive-parameter kernel for the constant period

Separate the two-photon kernel into five summands whose massive-parameter
integrals converge individually. The balanced logarithms stay in one summand
at the zero endpoint.
-/

public section

open MeasureTheory Set Real QED.ThreeLoopD QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The five integrable groups of the kernel at fixed positive (c,n). -/
@[expose] noncomputable def i6ValueAFiber (a c n : ℝ) : ℝ :=
  let t := c + n
  let C := t + c ^ 2
  let u := t / (t + 1)
  let v := C / t
  let w := C / (t + 1)
  let r := C / n
  let s := n / (t + 1)
  let L := log (v * (t + 1) / (c + 1) ^ 2)
  let V := i6BalancedLog u v a
  let R := log (a + 1) - log a + (log (a + w) - log (a + v))
  ((1 / a - 1 / (a + s)) * log (1 + a / v) + V / (a + s) -
    t / c * (V / a) + L * (1 / (a + r) - 1 / (a + s)) + R / (a + r)) / (n * t)

private theorem i6_balanced_logs_expand {a u v w : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hv : 0 < v) (hw : w = u * v) :
    i6BalancedLog u v a = log (a + u) + log (a + v) - log (a + 1) - log (a + w) := by
  have H (z : ℝ) (hz : 0 < z) : log (1 + a / z) = log (a + z) - log z := by
    rw [← log_div (by positivity) hz.ne']
    congr 1
    field_simp
    ring
  unfold i6BalancedLog
  rw [← hw, H u hu, H v hv, H w (hw ▸ mul_pos hu hv), show 1 + a = a + 1 by ring,
    hw, log_mul hu.ne' hv.ne', ← hw]
  ring

/-- The affine-log two-photon evaluation in a form integrable term by term. -/
theorem i6_twoPhotonZero_eq_aFiber {a c n : ℝ} (ha : 0 < a) (hc : 0 < c) (hn : 0 < n) :
    i6TwoPhotonZero a c n = i6ValueAFiber a c n := by
  let t := c + n
  let C := t + c ^ 2
  let W := a * t + C
  let u := t / (t + 1)
  let v := C / t
  let w := C / (t + 1)
  let r := C / n
  let s := n / (t + 1)
  let E := (c + 1) ^ 2
  let γ := a * (t + 1) + n
  let δ := a * t
  let L := log (v * (t + 1) / E)
  let V := i6BalancedLog u v a
  let R := log (a + 1) - log a + (log (a + w) - log (a + v))
  let J := log a - log (a + s)
  let B := log (a + u) - log a
  let α₂ := (a + 1) * (W + a)
  let β₂ := a * W
  let α₄ := a * (t + 1) + t
  have ht : 0 < t := by unfold t; positivity
  have hC : 0 < C := by unfold C; positivity
  have hW : 0 < W := by unfold W; positivity
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 < w := by unfold w; positivity
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have hE : 0 < E := by unfold E; positivity
  have hγ : 0 < γ := by unfold γ; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hau : 0 < a + u := by positivity
  have hav : 0 < a + v := by positivity
  have haw : 0 < a + w := by positivity
  have has : 0 < a + s := by positivity
  have hα₂ : 0 < α₂ := by unfold α₂; positivity
  have hβ₂ : 0 < β₂ := by unfold β₂; positivity
  have hα₄ : 0 < α₄ := by unfold α₄; positivity
  have hWv : W = t * (a + v) := by unfold W v; field_simp
  have hWw : W + a = (t + 1) * (a + w) := by unfold W w; field_simp; ring
  have hγs : γ = (t + 1) * (a + s) := by unfold γ s; field_simp
  have hα₄u : α₄ = (t + 1) * (a + u) := by unfold α₄ u; field_simp
  have hwuv : w = u * v := by unfold w u v; field_simp
  have hV : V = log (a + u) + log (a + v) - log (a + 1) - log (a + w) :=
    i6_balanced_logs_expand ha hu hv hwuv
  have hR : R = B - V := by rw [hV]; unfold R B; ring
  have hI : log t + log β₂ - log C - log δ = log (1 + a / v) := by
    unfold β₂ δ
    rw [log_mul ha.ne' hW.ne', log_mul ha.ne' ht.ne']
    have hh : W / C = 1 + a / v := by unfold W v; field_simp; ring
    calc
      _ = log W - log C := by ring
      _ = _ := by rw [← log_div hW.ne' hC.ne', hh]
  have hJ₁ : log ((t + 1) * δ / (t * γ)) = J := by
    have hh : (t + 1) * δ / (t * γ) = a / (a + s) := by rw [hγs]; unfold δ; field_simp
    rw [hh, log_div ha.ne' has.ne']
  have hJ₂ : log (α₂ * δ / (β₂ * γ)) = J - V + B := by
    have hh : α₂ * δ / (β₂ * γ) = ((a + 1) * (a + w)) / ((a + v) * (a + s)) := by
      rw [hγs]
      unfold α₂ β₂ δ
      rw [hWw, hWv]
      field_simp
    rw [hh, log_div (by positivity) (by positivity), log_mul (by positivity) haw.ne',
      log_mul hav.ne' has.ne', hV]
    unfold J B
    ring
  have hJ₃ : log (E * δ / (C * γ)) = J - L := by
    have hh : E * δ / (C * γ) = (a / (a + s)) / (v * (t + 1) / E) := by
      rw [hγs]
      unfold δ v
      field_simp
    rw [hh, log_div (by positivity) (by positivity), log_div ha.ne' has.ne']
  have hJ₄ : log (α₄ * δ / (δ * γ)) = J + B := by
    have hh : α₄ * δ / (δ * γ) = (a + u) / (a + s) := by rw [hα₄u, hγs]; field_simp
    rw [hh, log_div hau.ne' has.ne']
    unfold J B
    ring
  have hd₁ : (t + 1) * δ - t * γ = -(n * t) := by unfold δ γ; ring
  have hd₂ : α₂ * δ - β₂ * γ = a * c * (a * n + C) := by
    unfold α₂ β₂ δ γ W C t
    ring
  have hd₃ : E * δ - C * γ = -(n * (a * n + C)) := by unfold E δ C γ t; ring
  have hd₄ : α₄ * δ - δ * γ = a * t * c := by unfold α₄ δ γ t; ring
  have h0 : n * t / (γ * δ) = 1 / a - 1 / (a + s) := by
    rw [hγs]
    unfold δ
    field_simp
    unfold s
    field_simp
    ring
  have h1 : n * t * ((t + 1) / (γ * (-(n * t)))) = -1 / (a + s) := by
    rw [hγs]
    field_simp
  have h2 : n * t * (α₂ / (γ * (a * c * (a * n + C)))) =
      t / (c * a) + 1 / (a + r) - 1 / (a + s) := by
    have hnr : a * n + C = n * (a + r) := by unfold r; field_simp
    rw [hγs, hnr]
    field_simp
    unfold α₂ W r s C t
    field_simp
    ring
  have h3 : n * t * (E / (γ * (-(n * (a * n + C))))) = 1 / (a + r) - 1 / (a + s) := by
    have hnr : a * n + C = n * (a + r) := by unfold r; field_simp
    rw [hγs, hnr]
    field_simp
    unfold E r s C t
    field_simp
    ring
  have h4 : n * t * (α₄ / (γ * (a * t * c))) = t / (c * a) - 1 / (a + s) := by
    rw [hα₄u, hγs]
    field_simp
    unfold u s t
    field_simp
    ring
  apply (mul_left_cancel₀ (mul_pos hn ht).ne')
  calc
    _ = n * t / (γ * δ) * log (1 + a / v) +
        n * t * ((t + 1) / (γ * (-(n * t)))) * J +
        n * t * (α₂ / (γ * (a * c * (a * n + C)))) * (J - V + B) -
        n * t * (E / (γ * (-(n * (a * n + C))))) * (J - L) -
        n * t * (α₄ / (γ * (a * t * c))) * (J + B) := by
      change n * t * (i3VLI (t + 1) t γ δ + i3VLI α₂ β₂ γ δ -
        i3VLI E C γ δ - i3VLI α₄ δ γ δ) = _
      unfold i3VLI
      rw [hJ₁, hJ₂, hJ₃, hJ₄, hd₁, hd₂, hd₃, hd₄, ← hI]
      ring
    _ = _ := by
      rw [h0, h1, h2, h3, h4]
      change _ = n * t * (((1 / a - 1 / (a + s)) * log (1 + a / v) + V / (a + s) -
        t / c * (V / a) + L * (1 / (a + r) - 1 / (a + s)) + R / (a + r)) / (n * t))
      rw [hR]
      field_simp
      ring

private theorem i6_log_pair_integral {r t k l s : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hs : 0 < s) :
    IntegrableOn (fun a =>
      ((log (a + r) - log (a + t)) + (log (a + k) - log (a + l))) / (a + s)) (Ioi 0) ∧
      (∫ a in Ioi 0, ((log (a + r) - log (a + t)) + (log (a + k) - log (a + l))) / (a + s)) =
      (dilogI (1 - t / s) - dilogI (1 - r / s)) + (dilogI (1 - l / s) - dilogI (1 - k / s)) := by
  obtain ⟨hri, hrv⟩ := i6_log_ratio_integral hr ht hs
  obtain ⟨hki, hkv⟩ := i6_log_ratio_integral hk hl hs
  simp_rw [add_div]
  exact ⟨hri.add hki, by rw [integral_add hri hki, hrv, hkv]⟩

/-- The two-dimensional dilogarithmic kernel after the third parameter integration. -/
@[expose] noncomputable def i6ValueADilog (c n : ℝ) : ℝ :=
  let t := c + n
  let C := t + c ^ 2
  let u := t / (t + 1)
  let v := C / t
  let w := C / (t + 1)
  let r := C / n
  let s := n / (t + 1)
  let L := log (v * (t + 1) / (c + 1) ^ 2)
  (π ^ 2 / 6 - dilogI (1 - s / v) +
    ((dilogI (1 - 1 / s) - dilogI (1 - u / s)) +
      (dilogI (1 - w / s) - dilogI (1 - v / s))) -
    t / c * (-log u * log v) + L * (log s - log r) +
    ((dilogI 1 - dilogI (1 - 1 / r)) + (dilogI (1 - v / r) - dilogI (1 - w / r)))) / (n * t)

/-- Integration of the massive parameter at fixed positive \(c,n\). -/
theorem i6_integral_aFiber {c n : ℝ} (hc : 0 < c) (hn : 0 < n) :
    IntegrableOn (fun a => i6TwoPhotonZero a c n) (Ioi 0) ∧
      (∫ a in Ioi 0, i6TwoPhotonZero a c n) = i6ValueADilog c n := by
  let t := c + n
  let C := t + c ^ 2
  let u := t / (t + 1)
  let v := C / t
  let w := C / (t + 1)
  let r := C / n
  let s := n / (t + 1)
  let L := log (v * (t + 1) / (c + 1) ^ 2)
  have ht : 0 < t := by unfold t; positivity
  have hC : 0 < C := by unfold C; positivity
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 < w := by unfold w; positivity
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hv1 : 1 ≤ v := by
    apply (le_div_iff₀ ht).mpr
    unfold C
    linarith [sq_nonneg c]
  have hrs : s ≤ r := by
    have h1 : s ≤ 1 := (div_le_one (by positivity)).mpr (by unfold t; linarith)
    have h2 : 1 ≤ r := (le_div_iff₀ hn).mpr (by unfold C t; linarith [sq_nonneg c])
    exact h1.trans h2
  have hwuv : w = u * v := by unfold w u v; field_simp
  let F₁ (a : ℝ) := (1 / a - 1 / (a + s)) * log (1 + a / v)
  let F₂ (a : ℝ) :=
    ((log (a + u) - log (a + 1)) + (log (a + v) - log (a + w))) / (a + s)
  let F₃ (a : ℝ) := (t / c) * (i6BalancedLog u v a / a)
  let F₄ (a : ℝ) := L * (1 / (a + r) - 1 / (a + s))
  let F₅ (a : ℝ) :=
    ((log (a + 1) - log (a + 0)) + (log (a + w) - log (a + v))) / (a + r)
  have he (a : ℝ) (ha : a ∈ Ioi (0 : ℝ)) :
      i6TwoPhotonZero a c n = (F₁ a + F₂ a - F₃ a + F₄ a + F₅ a) / (n * t) := by
    rw [i6_twoPhotonZero_eq_aFiber ha hc hn]
    change (F₁ a + i6BalancedLog u v a / (a + s) - F₃ a + F₄ a +
      ((log (a + 1) - log a) + (log (a + w) - log (a + v))) / (a + r)) / (n * t) = _
    rw [i6_balanced_logs_expand ha hu hv hwuv]
    unfold F₂ F₅
    rw [add_zero]
    ring
  obtain ⟨h₁, hv₁⟩ := i6_log_reciprocal_diff_integral hs hv
  obtain ⟨h₂, hv₂⟩ := i6_log_pair_integral hu.le zero_le_one hv.le hw.le hs
  obtain ⟨h₃, hv₃⟩ := i6_balanced_log_integral hu hu1 hv1
  obtain ⟨h₄, hv₄⟩ := i6_reciprocal_diff_integral hs hrs
  obtain ⟨h₅, hv₅⟩ := i6_log_pair_integral zero_le_one le_rfl hw.le hv.le hr
  have i₁ : IntegrableOn F₁ (Ioi 0) := h₁
  have i₂ : IntegrableOn F₂ (Ioi 0) := h₂
  have i₃ : IntegrableOn F₃ (Ioi 0) := h₃.const_mul _
  have i₄ : IntegrableOn F₄ (Ioi 0) := h₄.const_mul _
  have i₅ : IntegrableOn F₅ (Ioi 0) := h₅
  refine ⟨(integrableOn_congr_fun he measurableSet_Ioi).mpr
    (((((i₁.add i₂).sub i₃).add i₄).add i₅).div_const (n * t)), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_div,
    integral_add (f := fun a => F₁ a + F₂ a - F₃ a + F₄ a)
      (((i₁.add i₂).sub i₃).add i₄) i₅,
    integral_add (f := fun a => F₁ a + F₂ a - F₃ a) ((i₁.add i₂).sub i₃) i₄,
    integral_sub (f := fun a => F₁ a + F₂ a) (i₁.add i₂) i₃, integral_add i₁ i₂]
  change ((∫ a in Ioi 0, F₁ a) + (∫ a in Ioi 0, F₂ a) - (∫ a in Ioi 0, F₃ a) +
    (∫ a in Ioi 0, F₄ a) + (∫ a in Ioi 0, F₅ a)) / (n * t) = _
  unfold F₁ F₂ F₃ F₄ F₅
  rw [integral_const_mul, integral_const_mul, hv₁, hv₂, hv₃, hv₄, hv₅]
  simp only [zero_div, sub_zero, i6ValueADilog]
  rfl

end QED.ThreeLoopE
