/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyForm
public import QED.FourLoop.SetOneD.CopyLog

/-!
# The integral over the photon parameters of a copy

`copyIntegral` proves `CopyIntegral`: under the bounds `Remainders` at electron mass one, the
integral of `copyDensity x` over the photon parameters converges absolutely, and it is a polynomial
of degree two in `log x`. In the units of the copy the singular parts of the mass counterterms of
the electron are `exp (-a / x) / a` instead of `exp (-a) / a`. The differences are integrable, and
their integrals are the powers of `log x` (`copyDensity_eq`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Pointwise
open QED.FourLoop.Nested (quadrant)

namespace QED.FourLoop.QuenchedLoop.Copies

noncomputable section

/-! ### Products and scaling -/

theorem quadrant_mul {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun t : ℝ × ℝ => f t.1 * g t.2) quadrant ∧
    ∫ t in quadrant, f t.1 * g t.2 = (∫ a in Ioi (0 : ℝ), f a) * ∫ a in Ioi (0 : ℝ), g a := by
  rw [IntegrableOn, quadrant_measure]
  exact ⟨Integrable.mul_prod hf hg, integral_prod_mul f g⟩

theorem scale_one {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun a => f (a / x) / x) (Ioi 0) ∧
    ∫ a in Ioi (0 : ℝ), f (a / x) / x = ∫ a in Ioi (0 : ℝ), f a := by
  have hx' : 0 < x⁻¹ := inv_pos.mpr hx
  simp only [div_eq_mul_inv _ x, mul_comm _ x⁻¹]
  constructor
  · refine Integrable.const_mul ?_ _
    have := (integrableOn_Ioi_comp_mul_left_iff f 0 hx').mpr (by rwa [mul_zero])
    exact this
  · rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 hx', mul_zero, smul_eq_mul, inv_inv,
      ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]

theorem quadrant_smul {c : ℝ} (hc : 0 < c) : c • quadrant = quadrant := by
  ext p
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp [quadrant, mem_prod, hc]

/-- Scaling of both variables. -/
theorem scale_two {F : ℝ × ℝ → ℝ} (hF : IntegrableOn F quadrant) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ × ℝ => c ^ 2 * F (c * t.1, c * t.2)) quadrant ∧
    ∫ t in quadrant, c ^ 2 * F (c * t.1, c * t.2) = ∫ t in quadrant, F t := by
  have e (t : ℝ × ℝ) : (c * t.1, c * t.2) = c • t := rfl
  simp only [e]
  constructor
  · refine Integrable.const_mul ?_ _
    have h : Integrable (fun t => quadrant.indicator F (c • t)) (volume : Measure (ℝ × ℝ)) :=
      (integrable_comp_smul_iff volume _ hc.ne').mpr
        ((integrable_indicator_iff quadrant_measurable).mpr hF)
    refine (integrable_indicator_iff quadrant_measurable).mp (h.congr (ae_of_all _ fun t => ?_))
    have hm : c • t ∈ quadrant ↔ t ∈ quadrant := by
      conv_lhs => rw [← quadrant_smul hc]
      exact smul_mem_smul_set_iff₀ hc.ne' _ _
    by_cases ht : t ∈ quadrant
    · simp only [indicator_of_mem ht, indicator_of_mem (hm.mpr ht)]
    · simp only [indicator_of_notMem ht, indicator_of_notMem fun h => ht (hm.mp h)]
  · rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume F quadrant hc,
      quadrant_smul hc]
    simp only [Module.finrank_prod, Module.finrank_self, smul_eq_mul]
    field_simp

/-! ### The density of a copy -/

variable {φ : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {x s : ℝ}

/-- The change of the singular part of the first mass counterterm in the units of the copy. -/
def singularDiff (x a : ℝ) : ℝ :=
  3 / 4 * ((Real.exp (-(1 / x * a)) - Real.exp (-(1 * a))) / a)

theorem singularDiff_integral (hx : 0 < x) : IntegrableOn (singularDiff x) (Ioi 0) ∧
    ∫ a in Ioi (0 : ℝ), singularDiff x a = 3 / 4 * Real.log x := by
  obtain ⟨h1, h2, -⟩ := frullani (one_div_pos.mpr hx) one_pos
  refine ⟨h1.const_mul _, ?_⟩
  simp only [singularDiff]
  rw [integral_const_mul, h2, one_div_one_div]

/-- The first mass counterterm of the electron in the units of the copy, without the singular part
in the units of the electron, with the opposite sign. -/
def shiftDiff (x a : ℝ) : ℝ := singularDiff x a + restShift (a / x) / x

theorem shift_eq (hx : 0 < x) {a : ℝ} (ha : 0 < a) :
    shift x a = -(singular a + shiftDiff x a) := by
  have e : -(1 / x * a) = -(a / x) := by ring
  simp only [shift, shiftDiff, singularDiff, restShift, singular, e, one_mul]
  field_simp
  ring

/-- The part of the second mass counterterm in the units of the copy that remains. -/
def shiftTwoDiff (φ : ℝ → ℝ) (x : ℝ) (t : ℝ × ℝ) : ℝ :=
  (x⁻¹) ^ 2 * restShiftTwo φ (x⁻¹ * t.1, x⁻¹ * t.2) +
    (φ (t.1 / t.2) - 9 / 32) *
      ((Real.exp (-(t.1 + t.2) / x) - Real.exp (-(t.1 + t.2))) / (t.1 * t.2)) +
    1 / 2 * (singularDiff x t.1 * singularDiff x t.2) +
    1 / 2 * (restShift (t.1 / x) / x * singularDiff x t.2 +
      singularDiff x t.1 * (restShift (t.2 / x) / x))

theorem shiftTwo_eq (hx : 0 < x) {t : ℝ × ℝ} (ht : t ∈ quadrant) :
    shiftTwo x t = shiftTwoDiff φ x t + singularTwo φ t +
      (shiftDiff x t.1 * singular t.2 + shiftDiff x t.2 * singular t.1) / 2 := by
  obtain ⟨a, b⟩ := t
  have ha : (0 : ℝ) < a := ht.1
  have hb : (0 : ℝ) < b := ht.2
  have e0 : x⁻¹ * a / (x⁻¹ * b) = a / b := by field_simp
  have e1 : Real.exp (-(a + b) / x) = Real.exp (-(a / x)) * Real.exp (-(b / x)) := by
    rw [← Real.exp_add]
    ring_nf
  have e2 : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
    rw [← Real.exp_add]
    ring_nf
  have e3 (c : ℝ) : x⁻¹ * c = c / x := by ring
  have e4 (c : ℝ) : 1 / x * c = c / x := by ring
  have e5 : a / x / (b / x) = a / b := by field_simp
  have e6 : Real.exp (-(a / x + b / x)) = Real.exp (-(a / x)) * Real.exp (-(b / x)) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [shiftTwo, shiftTwoDiff, restShiftTwo, singularTwo, shiftDiff, singularDiff,
    singular, e3, e4, e5, e6, e1, e2, one_mul]
  generalize Real.exp (-(a / x)) = p
  generalize Real.exp (-(b / x)) = q
  generalize Real.exp (-a) = p'
  generalize Real.exp (-b) = q'
  generalize φ (a / b) = f
  generalize restShift (a / x) = u
  generalize restShift (b / x) = v
  generalize massTwo (a / x) (b / x) = m
  generalize massTwo (b / x) (a / x) = m'
  field_simp
  ring

/-- **The density of a copy in integrable parts.** -/
theorem copyDensity_eq (φ : ℝ → ℝ) (hx : 0 < x) {t : ℝ × ℝ} (ht : t ∈ quadrant) (s : ℝ) :
    copyDensity x t s = restTwo φ t s -
      1 / 2 * (shiftDiff x t.1 * restOne t.2 s + restOne t.1 s * shiftDiff x t.2) +
      nonePart 2 s * (shiftDiff x t.1 * shiftDiff x t.2) +
      nonePart 1 s * shiftTwoDiff φ x t := by
  rw [copyDensity, shift_eq hx ht.1, shift_eq hx ht.2, shiftTwo_eq (φ := φ) hx ht]
  simp only [restTwo, restOne]
  ring

/-! ### The integrals -/

theorem Rooted.integrable {T : Type} [MeasurableSpace T] {μ : Measure T} {U : T → ℝ → ℝ}
    {h : T → ℝ} (H : Rooted μ U h) (hs : 0 < s) : Integrable (fun t => U t s) μ :=
  (H.major.const_mul √s).mono' (H.meas s hs) (H.bound.mono fun _ ht => (ht s hs).2.1)

theorem shiftDiff_integral (h : Remainders φ G g) (hx : 0 < x) :
    IntegrableOn (shiftDiff x) (Ioi 0) ∧
    ∫ a in Ioi (0 : ℝ), shiftDiff x a =
      3 / 4 * Real.log x + ∫ a in Ioi (0 : ℝ), restShift a := by
  obtain ⟨h1, h2⟩ := singularDiff_integral hx
  obtain ⟨h3, h4⟩ := scale_one h.first hx
  exact ⟨h1.add h3, by rw [← h2, ← h4]; exact integral_add h1 h3⟩

theorem shiftTwoDiff_integral (h : Remainders φ G g) (hx : 0 < x) :
    IntegrableOn (shiftTwoDiff φ x) quadrant ∧
    ∫ t in quadrant, shiftTwoDiff φ x t = (∫ t in quadrant, restShiftTwo φ t) +
      Real.log x * (∫ r in Ioi (0 : ℝ), (φ r - 9 / 32) / r) + 9 / 32 * Real.log x ^ 2 +
      3 / 4 * Real.log x * ∫ a in Ioi (0 : ℝ), restShift a := by
  obtain ⟨h1, h2⟩ := singularDiff_integral hx
  obtain ⟨h3, h4⟩ := scale_one h.first hx
  obtain ⟨i1, v1⟩ := scale_two h.second (inv_pos.mpr hx)
  obtain ⟨i2, v2⟩ := ratio_log (ψ := fun r => φ r - 9 / 32) h.edge hx
  obtain ⟨i3, v3⟩ := quadrant_mul h1 h1
  obtain ⟨i4, v4⟩ := quadrant_mul h3 h1
  obtain ⟨i5, v5⟩ := quadrant_mul h1 h3
  have j1 := Integrable.add i1 i2
  have j2 := Integrable.add j1 (Integrable.const_mul i3 (1 / 2))
  have i45 := Integrable.add i4 i5
  refine ⟨Integrable.add j2 (Integrable.const_mul i45 (1 / 2)), ?_⟩
  refine (integral_add j2 (Integrable.const_mul i45 (1 / 2))).trans ?_
  have w1 := integral_add j1 (Integrable.const_mul i3 (1 / 2))
  have w2 := integral_add i1 i2
  have w3 := integral_add i4 i5
  simp only [Pi.add_apply] at w1 w2 w3 ⊢
  rw [w1, w2, integral_const_mul (1 / 2 : ℝ), integral_const_mul (1 / 2 : ℝ), w3,
    v1, v2, v3, v4, v5, h2, h4]
  ring

/-- The integral of the density of a copy. -/
theorem copy_value (h : Remainders φ G g) (hx : 0 < x) (hs : 0 < s) :
    IntegrableOn (fun t => copyDensity x t s) quadrant ∧
    ∫ t in quadrant, copyDensity x t s = (∫ t in quadrant, restTwo φ t s) -
      (3 / 4 * Real.log x + ∫ a in Ioi (0 : ℝ), restShift a) *
        (∫ a in Ioi (0 : ℝ), restOne a s) +
      nonePart 2 s * (3 / 4 * Real.log x + ∫ a in Ioi (0 : ℝ), restShift a) ^ 2 +
      nonePart 1 s * ((∫ t in quadrant, restShiftTwo φ t) +
        Real.log x * (∫ r in Ioi (0 : ℝ), (φ r - 9 / 32) / r) + 9 / 32 * Real.log x ^ 2 +
        3 / 4 * Real.log x * ∫ a in Ioi (0 : ℝ), restShift a) := by
  obtain ⟨d1, d2⟩ := shiftDiff_integral h hx
  obtain ⟨m1, m2⟩ := shiftTwoDiff_integral h hx
  have r1 : IntegrableOn (fun t => restTwo φ t s) quadrant := h.two.integrable hs
  have r2 : IntegrableOn (fun a => restOne a s) (Ioi 0) := h.one.integrable hs
  obtain ⟨i1, v1⟩ := quadrant_mul d1 r2
  obtain ⟨i2, v2⟩ := quadrant_mul r2 d1
  obtain ⟨i3, v3⟩ := quadrant_mul d1 d1
  have i12 := Integrable.add i1 i2
  have j1 := Integrable.sub r1 (Integrable.const_mul i12 (1 / 2))
  have j2 := Integrable.add j1 (Integrable.const_mul i3 (nonePart 2 s))
  have j3 := Integrable.add j2 (Integrable.const_mul m1 (nonePart 1 s))
  have e : ∀ t ∈ quadrant, copyDensity x t s = _ := fun t ht => copyDensity_eq φ hx ht s
  constructor
  · rw [integrableOn_congr_fun e quadrant_measurable]
    exact j3
  · rw [setIntegral_congr_fun quadrant_measurable e]
    have w1 := integral_add j2 (Integrable.const_mul m1 (nonePart 1 s))
    have w2 := integral_add j1 (Integrable.const_mul i3 (nonePart 2 s))
    have w3 := integral_sub r1 (Integrable.const_mul i12 (1 / 2))
    have w4 := integral_add i1 i2
    simp only [Pi.add_apply, Pi.sub_apply] at w1 w2 w3 w4 ⊢
    rw [w1, w2, w3, integral_const_mul, integral_const_mul, integral_const_mul, w4, v1, v2, v3,
      d2, m2]
    ring

/-- **The integral over the photon parameters of a copy** is a polynomial of degree two in
`log x`. -/
theorem copyIntegral : CopyIntegral := by
  intro φ G g h x hx s hs
  obtain ⟨h1, h2⟩ := copy_value h hx hs
  have h3 := (copy_value h one_pos hs).2
  rw [Real.log_one] at h3
  refine ⟨h1, ?_⟩
  simp only [parts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h2, h3]
  ring

end

end QED.FourLoop.QuenchedLoop.Copies
end
