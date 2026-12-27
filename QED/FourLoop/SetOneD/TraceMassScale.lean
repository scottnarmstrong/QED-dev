/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceMassForm
public import QED.FourLoop.SetOneD.ValueUnits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Scaling of the words to electron mass one

`wordScaling` proves `WordScaling`: the integral of a word at electron mass `M` in terms of the
integral at mass one, for any number of photons and mass insertions.
-/

@[expose] public section

open MeasureTheory QED.WickModel QED.OrderNine QED.PowerCounting

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable {n : ℕ}

/-- The trace of any word in units of a mass `m`. -/
theorem trace_units (a : Fin 4) {m : ℝ} (hm : m ≠ 0) (l : List (Letter n)) (M : ℝ) (x k : Vec)
    (q : Fin n → Vec) : wordTraceAt a (m * M) (m • x) (m • k) (m • q) l =
      ((m : ℂ)⁻¹) ^ (l.length + 1) * wordTraceAt a M x k q l := by
  rw [wordTraceAt, wordTraceAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Euclid.product_scale a hm, Euclid.lineAfter_smul, Euclid.line_scale hm]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The trace of a word at mass `M` by the one at mass one. -/
theorem trace_one (a : Fin 4) {M : ℝ} (hM : M ≠ 0) (l : List (Letter n)) (x : Vec)
    (q : Fin n → Vec) (κ : ℝ) : wordTraceAt a M (M • x) ![0, κ, 0, 0] (M • q) l =
      ((M : ℂ)⁻¹) ^ (l.length + 1) * wordTraceAt a 1 x ![0, κ / M, 0, 0] q l := by
  have hk : (![0, κ, 0, 0] : Vec) = M • ![0, κ / M, 0, 0] := by
    funext i
    fin_cases i <;> simp [mul_div_cancel₀, hM]
  have h := trace_units a hM l 1 x ![0, κ / M, 0, 0] q
  rwa [mul_one, ← hk] at h

/-- **Scaling to electron mass one** for any word. -/
theorem wordScaling : WordScaling := by
  intro n a l t M κ hM
  have hM0 : M ≠ 0 := hM.ne'
  have hc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM0
  let F : Vec × (Fin n → Vec) → ℂ := fun z =>
    (Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) : ℂ) * wordTraceAt a M z.1 ![0, κ, 0, 0] z.2 l
  have : (volume : Measure Vec).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (Fin n → Vec)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (Vec × (Fin n → Vec))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h := Measure.integral_comp_smul (volume : Measure (Vec × (Fin n → Vec))) F M
  have hr : Module.finrank ℝ (Vec × (Fin n → Vec)) = 4 * (n + 1) := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
    ring
  have hF (z : Vec × (Fin n → Vec)) : F (M • z) = ((M : ℂ)⁻¹) ^ (l.length + 1) *
      ((Real.exp (-∑ i, M ^ 2 * t i * ∑ j, z.2 i j ^ 2) : ℂ) *
        wordTraceAt a 1 z.1 ![0, κ / M, 0, 0] z.2 l) := by
    have h2 : ∑ i, t i * ∑ j, (M • z).2 i j ^ 2 = ∑ i, M ^ 2 * t i * ∑ j, z.2 i j ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [F]
    rw [h2, Prod.smul_fst, Prod.smul_snd, trace_one a hM0]
    ring
  simp only [hF] at h
  rw [integral_const_mul, hr, abs_of_pos (by positivity), Complex.real_smul] at h
  change ∫ z, F z = _
  rw [mul_assoc, h, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ (pow_ne_zero _ hc), one_mul]

end

end QED.FourLoop.QuenchedLoop.Electron
end
