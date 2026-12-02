/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1Om
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Set (e), master I₄: rays from the vertex `b = 1`

The map `(θ, σ) ↦ (a, b) = (σ (1 - θ), 1 - σ)` sends the open unit square bijectively onto the
triangle `QED.ThreeLoopE.i4STri` (`a, b > 0`, `a + b < 1`), with Jacobian `σ`; then
`c = 1 - a - b = σ θ`. Along each ray (fixed `θ`) every letter of the weight-two function
`Ω = QED.ThreeLoopE.i4OOm` is linear in `σ`. For `g` integrable on the triangle,

  `∫_{i4STri} g = ∫₀¹ dθ ∫₀¹ dσ σ g(σ (1 - θ), 1 - σ)`,

with the inner and outer integrands integrable (`QED.ThreeLoopE.i4R_integral_iter`). Applied to
`QED.ThreeLoopE.i4P1_Om`:

  `P'(0) = ∫₀¹ dθ ∫₀¹ dσ σ Ω(σ (1 - θ), σ θ)` (`QED.ThreeLoopE.i4P1_Ray`).

## Main definitions

* `QED.ThreeLoopE.i4RMap`, `QED.ThreeLoopE.i4RSq`.

## Main results

* `QED.ThreeLoopE.i4R_integral`, `QED.ThreeLoopE.i4R_integral_iter`, `QED.ThreeLoopE.i4P1_Ray`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace QED.ThreeLoopE

/-- `(θ, σ) ↦ (σ (1 - θ), 1 - σ)`. -/
noncomputable def i4RMap (z : ℝ × ℝ) : ℝ × ℝ := (z.2 * (1 - z.1), 1 - z.2)

/-- The open unit square. -/
def i4RSq : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

/-- The derivative of `i4RMap`. -/
noncomputable def i4RDeriv (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((1 - z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ - z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (-ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem hasFDerivAt_i4RMap (z : ℝ × ℝ) : HasFDerivAt i4RMap (i4RDeriv z) z := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := z) (E := ℝ) (F := ℝ)
  have hw := hasFDerivAt_snd (𝕜 := ℝ) (p := z) (E := ℝ) (F := ℝ)
  have h := (hw.mul ((hasFDerivAt_const (1 : ℝ) z).sub hx)).prodMk
    ((hasFDerivAt_const (1 : ℝ) z).sub hw)
  convert h using 1
  · funext v; simp [i4RMap]
  · ext <;> simp [i4RDeriv]

theorem det_i4RDeriv (z : ℝ × ℝ) : (i4RDeriv z).det = z.2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, i4RDeriv]

theorem injOn_i4RMap : InjOn i4RMap i4RSq := by
  intro z hz w _ h
  simp only [i4RMap, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e2 : z.2 = w.2 := by linarith
  rw [e2] at h1
  have := mul_left_cancel₀ (show w.2 ≠ 0 by rw [← e2]; exact hz.2.1.ne') h1
  exact Prod.ext (by linarith) e2

theorem image_i4RMap : i4RMap '' i4RSq = i4STri := by
  ext q
  constructor
  · rintro ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    refine ⟨mul_pos h3 (by linarith), by simp only [i4RMap]; linarith, ?_⟩
    simp only [i4RMap]
    nlinarith
  · rintro ⟨h1, h2, h3⟩
    have hb : 0 < 1 - q.2 := by linarith
    refine ⟨(1 - q.1 / (1 - q.2), 1 - q.2), ⟨⟨?_, ?_⟩, by linarith, by linarith⟩, ?_⟩
    · rw [sub_pos, div_lt_one hb]; linarith
    · have : 0 < q.1 / (1 - q.2) := div_pos h1 hb
      linarith
    · simp only [i4RMap]
      rw [sub_sub_cancel, mul_div_cancel₀ _ hb.ne', sub_sub_cancel]

theorem measurableSet_i4RSq : MeasurableSet i4RSq := measurableSet_Ioo.prod measurableSet_Ioo

/-- **The ray substitution.** -/
theorem i4R_integral {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g i4STri) :
    IntegrableOn (fun z : ℝ × ℝ => z.2 * g (i4RMap z)) i4RSq ∧
      ∫ q in i4STri, g q = ∫ z in i4RSq, z.2 * g (i4RMap z) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hd : ∀ z ∈ i4RSq, HasFDerivWithinAt i4RMap (i4RDeriv z) i4RSq z :=
    fun z _ => (hasFDerivAt_i4RMap z).hasFDerivWithinAt
  have hpt : ∀ z ∈ i4RSq, |(i4RDeriv z).det| • g (i4RMap z) = z.2 * g (i4RMap z) := by
    intro z hz
    rw [det_i4RDeriv, abs_of_pos hz.2.1, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [← image_i4RMap, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_i4RSq hd injOn_i4RMap] at hg
    exact hg.congr_fun hpt measurableSet_i4RSq
  · rw [← image_i4RMap, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_i4RSq
      hd injOn_i4RMap]
    exact setIntegral_congr_fun measurableSet_i4RSq hpt

/-- **The ray substitution, iterated**: `θ` outside, `σ` inside. -/
theorem i4R_integral_iter {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g i4STri) :
    (∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        IntegrableOn (fun σ => σ * g (σ * (1 - θ), 1 - σ)) (Ioo 0 1)) ∧
      IntegrableOn (fun θ => ∫ σ in Ioo (0 : ℝ) 1, σ * g (σ * (1 - θ), 1 - σ)) (Ioo 0 1) ∧
      ∫ q in i4STri, g q =
        ∫ θ in Ioo (0 : ℝ) 1, ∫ σ in Ioo (0 : ℝ) 1, σ * g (σ * (1 - θ), 1 - σ) := by
  obtain ⟨hI, hE⟩ := i4R_integral hg
  rw [IntegrableOn, i4RSq, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
  refine ⟨hI.prod_right_ae, hI.integral_prod_left, ?_⟩
  rw [hE, i4RSq, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hI]
  rfl

/-- **`P'(0)` along the rays**: `P'(0) = ∫₀¹ dθ ∫₀¹ dσ σ Ω(σ (1 - θ), σ θ)`. -/
theorem i4P1_Ray :
    (∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        IntegrableOn (fun σ => σ * i4OOm (σ * (1 - θ)) (σ * θ)) (Ioo 0 1)) ∧
      IntegrableOn (fun θ => ∫ σ in Ioo (0 : ℝ) 1, σ * i4OOm (σ * (1 - θ)) (σ * θ)) (Ioo 0 1) ∧
      iteratedDeriv 1 i4PInt 0 =
        ((∫ θ in Ioo (0 : ℝ) 1, ∫ σ in Ioo (0 : ℝ) 1, σ * i4OOm (σ * (1 - θ)) (σ * θ) : ℝ) :
          ℂ) := by
  obtain ⟨hI, hE⟩ := i4P1_Om
  obtain ⟨h1, h2, h3⟩ := i4R_integral_iter hI
  have e : ∀ θ σ : ℝ, i4OOm (σ * (1 - θ)) (1 - σ * (1 - θ) - (1 - σ)) =
      i4OOm (σ * (1 - θ)) (σ * θ) := fun θ σ => by ring_nf
  simp only [e] at h1 h2 h3
  exact ⟨h1, h2, by rw [hE, h3]⟩

end QED.ThreeLoopE

end
