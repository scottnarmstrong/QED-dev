/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# An additional Gaussian loop in a contour value

`ContourValue.gauss`: a contour value with `L` loops, multiplied by `exp (-k²)` in one more loop
momentum `k`, is the contour value with `L + 1` loops of the product. The additional integral is
`I π²`, for every energy shift. With it the one- and two-loop factors of the counterterm density are
treated with the lines of the three-loop families.
-/

public section

open Complex MeasureTheory Filter Topology
open QED.Algebra.DiracTrace (dotV)
open QED.ChainProof.SetECtNumLink

namespace QED.ChainProof.SetECtProj

/-- The exponent of the additional loop on the contour. -/
private theorem fl_exponent (b : ℝ) (k : Fin 4 → ℝ) (z : Fin 4 → ℂ)
    (hz : z = Fin.cons (I * k 0 + b) fun j : Fin 3 => (k j.succ : ℂ)) :
    -dotV z z = (-1 : ℂ) * ∑ i, (k i : ℂ) ^ 2 +
      ∑ i, (![2 * I * b, 0, 0, 0] : Fin 4 → ℂ) i * k i + b ^ 2 := by
  subst hz
  rw [ProjLines.dotV_self]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  linear_combination (k 0 : ℂ) ^ 2 * I_sq

/-- **The Gaussian integral of one loop on the shifted contour.** -/
theorem integral_exp_shift (b : ℝ) :
    (Integrable fun k : Fin 4 → ℝ => exp (-dotV (Fin.cons (I * k 0 + b)
        (fun j : Fin 3 => (k j.succ : ℂ)) : Fin 4 → ℂ)
          (Fin.cons (I * k 0 + b) fun j : Fin 3 => (k j.succ : ℂ)))) ∧
      ∫ k : Fin 4 → ℝ, exp (-dotV (Fin.cons (I * k 0 + b)
        (fun j : Fin 3 => (k j.succ : ℂ)) : Fin 4 → ℂ)
          (Fin.cons (I * k 0 + b) fun j : Fin 3 => (k j.succ : ℂ))) = (Real.pi : ℂ) ^ 2 := by
  have h1 : 0 < (1 : ℂ).re := by simp
  simp only [fl_exponent b _ _ rfl, exp_add _ ((b : ℂ) ^ 2)]
  refine ⟨(GaussianFourier.integrable_cexp_neg_mul_sum_add h1 _).mul_const _, ?_⟩
  rw [integral_mul_const, GaussianFourier.integral_cexp_neg_mul_sum_add h1, mul_assoc, ← exp_add]
  have e : (∑ i, (![2 * I * b, 0, 0, 0] : Fin 4 → ℂ) i ^ 2) / (4 * 1) + (b : ℂ) ^ 2 = 0 := by
    simp [Fin.sum_univ_succ]
    linear_combination (b : ℂ) ^ 2 * I_sq
  rw [e, exp_zero, mul_one, div_one, Fintype.card_fin,
    show ((4 : ℕ) : ℂ) / 2 = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]

variable {L : ℕ}

private theorem fl_shiftPt_castSucc (a : ℂ) (β : Fin L → ℝ) (b : ℝ)
    (ℓ : Fin (L + 1) → Fin 4 → ℝ) (s : Fin L) :
    shiftPt a (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ s.castSucc =
      shiftPt a β (fun s => ℓ s.castSucc) s := by
  simp [shiftPt]

/-- **An additional Gaussian loop.** -/
theorem ContourValue.gauss {β : Fin L → ℝ} {R : (Fin L → Fin 4 → ℝ) → ℂ} {v : ℂ}
    (h : ContourValue β R v) (b : ℝ) :
    ContourValue (Fin.snoc β b : Fin (L + 1) → ℝ) (fun ℓ => R (fun s => ℓ s.castSucc) *
      exp (-dotV (cx (ℓ (Fin.last L))) (cx (ℓ (Fin.last L))))) (v * (I * (Real.pi : ℂ) ^ 2)) := by
  obtain ⟨F, hF, hFR, hint, rfl⟩ := h
  have hd : ∀ w : Fin (L + 1) → Fin 4 → ℂ, AnalyticAt ℂ (fun w : Fin (L + 1) → Fin 4 → ℂ =>
      dotV (w (Fin.last L)) (w (Fin.last L))) w := fun w => by
    have hc : ∀ μ, AnalyticAt ℂ (fun w : Fin (L + 1) → Fin 4 → ℂ => w (Fin.last L) μ) w := fun μ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) μ).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (L + 1) => Fin 4 → ℂ)
          (Fin.last L))).analyticAt w
    simp only [ProjLines.dotV_self]
    exact ((hc 0).pow 2).neg.add (Finset.analyticAt_fun_sum _ fun j _ => (hc j.succ).pow 2)
  have hr : ∀ w : Fin (L + 1) → Fin 4 → ℂ, AnalyticAt ℂ
      (fun (w : Fin (L + 1) → Fin 4 → ℂ) (s : Fin L) => w s.castSucc) w := fun w =>
    (ContinuousLinearMap.pi fun s : Fin L =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (L + 1) => Fin 4 → ℂ)
        s.castSucc).analyticAt w
  have hs : ∀ (a : ℂ) ℓ, (fun s : Fin L => shiftPt a (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ
      s.castSucc) = shiftPt a β fun s => ℓ s.castSucc := fun a ℓ =>
    funext fun s => fl_shiftPt_castSucc a β b ℓ s
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => Fin 4 → ℝ) (Fin.last L)
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  obtain ⟨g1, g2⟩ := integral_exp_shift b
  have hp := g1.mul_prod hint
  have hfun : (fun ℓ : Fin (L + 1) → Fin 4 → ℝ =>
      F (fun s => shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ s.castSucc) *
        exp (-dotV (shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ (Fin.last L))
          (shiftPt I (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ (Fin.last L)))) =
      (fun z : (Fin 4 → ℝ) × (Fin L → Fin 4 → ℝ) => exp (-dotV (Fin.cons (I * z.1 0 + b)
        (fun j : Fin 3 => (z.1 j.succ : ℂ)) : Fin 4 → ℂ)
          (Fin.cons (I * z.1 0 + b) fun j : Fin 3 => (z.1 j.succ : ℂ))) *
            F (shiftPt I β z.2)) ∘ e := by
    funext ℓ
    rw [hs, mul_comm]
    simp [e, shiftPt, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    rfl
  refine ⟨fun w => F (fun s => w s.castSucc) * exp (-dotV (w (Fin.last L)) (w (Fin.last L))),
    fun ℓ => ?_, fun ℓ hℓ => ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hA⟩ := hF fun s => ℓ s.castSucc
    refine ⟨δ, hδ, fun a ha => .mul ?_ (hd _).neg.cexp⟩
    have h1 := hA a ha
    rw [← hs] at h1
    exact h1.comp (f := fun (w : Fin (L + 1) → Fin 4 → ℂ) (s : Fin L) => w s.castSucc) (hr _)
  · filter_upwards [hFR (fun s => ℓ s.castSucc) fun s => hℓ _] with a ha
    have h1 : realPt a β (fun s => ℓ s.castSucc) =
        fun s => realPt a (Fin.snoc β b : Fin (L + 1) → ℝ) ℓ s.castSucc := by
      funext s
      simp [realPt]
    rw [hs, ha, h1, shiftPt_ofReal]
    rfl
  · rw [hfun]
    exact (he.integrable_comp_emb e.measurableEmbedding).2 hp
  · rw [hfun]
    have h3 := he.integral_comp e.measurableEmbedding
      (fun z : (Fin 4 → ℝ) × (Fin L → Fin 4 → ℝ) => exp (-dotV (Fin.cons (I * z.1 0 + b)
        (fun j : Fin 3 => (z.1 j.succ : ℂ)) : Fin 4 → ℂ)
          (Fin.cons (I * z.1 0 + b) fun j : Fin 3 => (z.1 j.succ : ℂ))) * F (shiftPt I β z.2))
    simp only [Function.comp_def]
    rw [h3, Measure.volume_eq_prod, integral_prod_mul (fun k : Fin 4 → ℝ => exp (-dotV
      (Fin.cons (I * k 0 + b) (fun j : Fin 3 => (k j.succ : ℂ)) : Fin 4 → ℂ)
        (Fin.cons (I * k 0 + b) fun j : Fin 3 => (k j.succ : ℂ)))) fun k => F (shiftPt I β k),
      g2, pow_succ]
    ring

end QED.ChainProof.SetECtProj

end
