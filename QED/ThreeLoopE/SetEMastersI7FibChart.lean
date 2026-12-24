/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibIntegrable
public import QED.ThreeLoopE.SetEMastersI7D1Final

/-!
# The I7 fiber as three successive integrals over the half-line

With `b = s / (1 + s)` the variables `V` and `σ` become `V = (a / b) z / (1 + z)` and
`σ = m g / (1 + g)`, where `m = (b + (a + b) z) / (a b)` is the upper end. All three integrations
then run over `(0, ∞)`. If each of them is evaluated in closed form, the fiber follows.
-/

public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

/-- The map of the half-line onto the interval `(0, m)`. -/
@[expose] noncomputable def i7FibMap (m t : ℝ) : ℝ := m * (t / (1 + t))

private theorem i7Fib_map_mem {m t : ℝ} (hm : 0 < m) (ht : 0 < t) : i7FibMap m t ∈ Ioo 0 m := by
  unfold i7FibMap
  refine ⟨by positivity, ?_⟩
  exact mul_lt_of_lt_one_right hm ((div_lt_one (by positivity)).2 (by linarith))

private theorem i7Fib_map_inv {m x : ℝ} (hm : 0 < m) (hx : x ∈ Ioo 0 m) :
    0 < x / (m - x) ∧ i7FibMap m (x / (m - x)) = x := by
  have hd : 0 < m - x := sub_pos.2 hx.2
  refine ⟨div_pos hx.1 hd, ?_⟩
  have h1 : 1 + x / (m - x) = m / (m - x) := by field_simp; ring
  unfold i7FibMap
  rw [h1]
  field_simp

private theorem i7Fib_map_image {m : ℝ} (hm : 0 < m) : i7FibMap m '' Ioi 0 = Ioo 0 m := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact i7Fib_map_mem hm ht
  · exact fun hx => ⟨x / (m - x), i7Fib_map_inv hm hx⟩

private theorem i7Fib_map_deriv {m t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt (i7FibMap m) (m / (1 + t) ^ 2) (Ioi 0) t := by
  have h : 1 + t ≠ 0 := by have : 0 < t := ht; positivity
  refine (((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) h).const_mul
    m).hasDerivWithinAt.congr_deriv ?_
  field_simp
  ring

private theorem i7Fib_map_inj {m : ℝ} (hm : 0 < m) : InjOn (i7FibMap m) (Ioi 0) := by
  intro x hx y hy h
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have h1 := mul_left_cancel₀ hm.ne' h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h1
  linarith

/-- Change of variables from `(0, m)` to the half-line. -/
theorem i7Fib_integral_map {m : ℝ} (hm : 0 < m) (f : ℝ → ℝ) :
    ∫ x in Ioo 0 m, f x = ∫ t in Ioi (0 : ℝ), m / (1 + t) ^ 2 * f (i7FibMap m t) := by
  rw [← i7Fib_map_image hm, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun _ => i7Fib_map_deriv) (i7Fib_map_inj hm)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [abs_of_nonneg (by positivity), smul_eq_mul]

/-- Integrability under the change of variables from `(0, m)` to the half-line. -/
theorem i7Fib_integrableOn_map {m : ℝ} (hm : 0 < m) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 m)) :
    IntegrableOn (fun t => m / (1 + t) ^ 2 * f (i7FibMap m t)) (Ioi 0) := by
  rw [← i7Fib_map_image hm, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun _ => i7Fib_map_deriv) (i7Fib_map_inj hm)] at hf
  refine hf.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_nonneg (by positivity), smul_eq_mul]

/-- Statements at almost every point of `(0, m)` hold at almost every point of the half-line. -/
theorem i7Fib_ae_map {m : ℝ} (hm : 0 < m) {p : ℝ → Prop}
    (h : ∀ᵐ x ∂volume.restrict (Ioo 0 m), p x) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), p (i7FibMap m t) := by
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (f := fun x => x / (m - x)) (s := {x | ¬(x ∈ Ioo 0 m → p x)}) ?_ h)
  · intro t ht
    simp only [mem_ofPred_eq, Classical.not_imp] at ht
    have ht0 : 0 < t := ht.1
    refine ⟨i7FibMap m t, ?_, ?_⟩
    · simp only [mem_ofPred_eq, Classical.not_imp]
      exact ⟨i7Fib_map_mem hm ht.1, ht.2⟩
    · have h1 : m - m * (t / (1 + t)) = m / (1 + t) := by field_simp; ring
      dsimp only [i7FibMap]
      rw [h1]
      field_simp
  · intro x hx
    simp only [mem_ofPred_eq, Classical.not_imp] at hx
    have hd : m - x ≠ 0 := (sub_pos.2 hx.1.2).ne'
    exact (by fun_prop (disch := assumption) : DifferentiableAt ℝ (fun x => x / (m - x))
      x).differentiableWithinAt

/-! ### The chart -/

/-- The outer parameter `b` as a function of `s`. -/
@[expose] noncomputable def i7FibB (s : ℝ) : ℝ := s / (1 + s)

/-- The variable `V` as a function of `z`. -/
@[expose] noncomputable def i7FibV (s a z : ℝ) : ℝ := i7FibMap (a / i7FibB s) z

/-- The upper end of the innermost integral. -/
@[expose] noncomputable def i7FibTop (s a z : ℝ) : ℝ :=
  (i7FibB s + (a + i7FibB s) * z) / (a * i7FibB s)

/-- The density of the innermost integral over the half-line. -/
@[expose] noncomputable def i7FibDensity (s a z g : ℝ) : ℝ :=
  i7FibTop s a z / (1 + g) ^ 2 *
    i7d1LinDensity (i7FibB s) a (i7FibV s a z) (i7FibMap (i7FibTop s a z) g)

/-- The Jacobian of the substitution for `V`. -/
@[expose] noncomputable def i7FibJac (s a z : ℝ) : ℝ := a / i7FibB s / (1 + z) ^ 2

theorem i7FibB_mem {s : ℝ} (hs : 0 < s) : i7FibB s ∈ Ioo (0 : ℝ) 1 :=
  ⟨by unfold i7FibB; positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem i7FibTop_pos {s a z : ℝ} (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    0 < i7FibTop s a z := by
  have := (i7FibB_mem hs).1
  unfold i7FibTop
  positivity

theorem i7FibB_div {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    0 < b / (1 - b) ∧ i7FibB (b / (1 - b)) = b := by
  have hd : 0 < 1 - b := sub_pos.2 hb.2
  refine ⟨div_pos hb.1 hd, ?_⟩
  have h1 : 1 + b / (1 - b) = 1 / (1 - b) := by field_simp; ring
  rw [i7FibB, h1]
  field_simp

private theorem i7FibTop_eq {s a z : ℝ} (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    (1 + i7FibV s a z) / (a - i7FibB s * i7FibV s a z) = i7FibTop s a z := by
  have hb := (i7FibB_mem hs).1
  have hd : a - i7FibB s * i7FibV s a z = a / (1 + z) := by
    unfold i7FibV i7FibMap
    field_simp
    ring
  rw [hd]
  unfold i7FibV i7FibMap i7FibTop
  field_simp
  ring

/-- **The fiber from three evaluations.** Closed forms of the three successive integrals over the
half-line give the fiber at almost every `b`. Each evaluation may assume convergence. -/
theorem i7Fib_fiber_of_steps {W₂ : ℝ → ℝ → ℝ → ℝ} {W₃ : ℝ → ℝ → ℝ} {W₄ : ℝ → ℝ}
    (h₂ : ∀ s a z, 0 < s → 0 < a → 0 < z → IntegrableOn (i7FibDensity s a z) (Ioi 0) →
      ∫ g in Ioi (0 : ℝ), i7FibDensity s a z g = W₂ s a z)
    (h₃ : ∀ s a, 0 < s → 0 < a → IntegrableOn (fun z => i7FibJac s a z * W₂ s a z) (Ioi 0) →
      ∫ z in Ioi (0 : ℝ), i7FibJac s a z * W₂ s a z = W₃ s a)
    (h₄ : ∀ s, 0 < s → IntegrableOn (W₃ s) (Ioi 0) → ∫ a in Ioi (0 : ℝ), W₃ s a = W₄ s) :
    ∀ᵐ b ∂volume.restrict (Ioo (0 : ℝ) 1), (∫ a in Ioi (0 : ℝ), ∫ V in Ioo 0 (a / b),
      ∫ σ in Ioo 0 ((1 + V) / (a - b * V)), i7d1LinDensity b a V σ) = W₄ (b / (1 - b)) := by
  filter_upwards [i7Fib_linear_integrable, ae_restrict_mem measurableSet_Ioo] with b hb hm
  obtain ⟨hs, hB⟩ := i7FibB_div hm
  generalize b / (1 - b) = s at hs hB
  subst hB
  have hb0 := hm.1
  have key : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)), i7FibLin₂ (i7FibB s) a = W₃ s a := by
    filter_upwards [hb.2, ae_restrict_mem measurableSet_Ioi] with a ha ha0
    have ha0 : 0 < a := ha0
    have hab : 0 < a / i7FibB s := div_pos ha0 hb0
    have e : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)),
        a / i7FibB s / (1 + z) ^ 2 * i7FibLin₁ (i7FibB s) a (i7FibMap (a / i7FibB s) z) =
          i7FibJac s a z * W₂ s a z := by
      filter_upwards [i7Fib_ae_map hab ha.2, ae_restrict_mem measurableSet_Ioi] with z hz hz0
      have hz0 : 0 < z := hz0
      have ht := i7FibTop_pos hs ha0 hz0
      rw [show i7FibMap (a / i7FibB s) z = i7FibV s a z from rfl] at hz ⊢
      rw [i7FibTop_eq hs ha0 hz0] at hz
      rw [i7FibLin₁, i7FibTop_eq hs ha0 hz0, i7Fib_integral_map ht]
      exact congrArg _ (h₂ s a z hs ha0 hz0 (i7Fib_integrableOn_map ht hz))
    rw [i7FibLin₂, i7Fib_integral_map hab, integral_congr_ae e]
    exact h₃ s a hs ha0 ((i7Fib_integrableOn_map hab ha.1).congr e)
  exact (integral_congr_ae key).trans (h₄ s hs (hb.1.congr key))

/-- **Conditional.** The linear coefficient of the dotted master from the three evaluations and
the comparison of the last one with the explicit fiber. -/
theorem i7Fib_deriv_of_steps {W₂ : ℝ → ℝ → ℝ → ℝ} {W₃ : ℝ → ℝ → ℝ} {W₄ : ℝ → ℝ}
    (h₂ : ∀ s a z, 0 < s → 0 < a → 0 < z → IntegrableOn (i7FibDensity s a z) (Ioi 0) →
      ∫ g in Ioi (0 : ℝ), i7FibDensity s a z g = W₂ s a z)
    (h₃ : ∀ s a, 0 < s → 0 < a → IntegrableOn (fun z => i7FibJac s a z * W₂ s a z) (Ioi 0) →
      ∫ z in Ioi (0 : ℝ), i7FibJac s a z * W₂ s a z = W₃ s a)
    (h₄ : ∀ s, 0 < s → IntegrableOn (W₃ s) (Ioi 0) → ∫ a in Ioi (0 : ℝ), W₃ s a = W₄ s)
    (hlow : ∀ s ∈ Ioo (0 : ℝ) 1, W₄ s = i7d1Odds i7d1LowA i7d1LowB s)
    (hhigh : ∀ s ∈ Ioo (0 : ℝ) 1, W₄ s⁻¹ = i7d1Odds i7d1HighA i7d1HighB s) :
    deriv setEI7F 0 = setEI7F1 := by
  refine i7d1_deriv_setEI7F_zero_of_linear ?_
  have hne : ∀ᵐ b ∂volume.restrict (Ioo (0 : ℝ) 1), b ≠ 1 / 2 :=
    ae_restrict_of_ae (Measure.ae_ne volume (1 / 2))
  filter_upwards [i7Fib_fiber_of_steps h₂ h₃ h₄, ae_restrict_mem measurableSet_Ioo, hne]
    with b h hb hb2
  rw [h, i7d1Fiber]
  have hc : 0 < 1 - b := sub_pos.2 hb.2
  split_ifs with hlt
  · exact hlow _ ⟨div_pos hb.1 hc, (div_lt_one hc).2 (by linarith)⟩
  · have hgt : 1 / 2 < b := lt_of_le_of_ne (not_lt.1 hlt) hb2.symm
    rw [← hhigh _ ⟨div_pos hc hb.1, (div_lt_one hb.1).2 (by linarith)⟩, inv_div]

end QED.ThreeLoopE
