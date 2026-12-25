/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRedStatements
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Evaluation of the contracted integrand: continuity and the direction average

* `continuous_startEval`, `startEval_ofReal`: general facts on `startEval`;
* `dirAvg_startEval`: the direction average of an evaluated polynomial over the two electron
  denominators replaces the powers of the axis components by `startMoment`;
* `feynTri`, `integral_feynTri`: the Feynman triangle and its iterated integral.
-/

@[expose] public section

open MeasureTheory Set Complex
open QED.ChainProof.SetDModel (DomPoly domDigit)

namespace QED.TotalProof.Lbl

/-! ### General facts -/

theorem startEval_nil {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (v : Fin 6 → R) :
    startEval M v [] = 0 := rfl

theorem startEval_cons {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (v : Fin 6 → R) (s : ℕ × ℤ)
    (p : DomPoly) : startEval M v (s :: p) = startTerm M v s + startEval M v p := by
  simp [startEval]

theorem continuous_startEval {X R : Type*} [TopologicalSpace X] [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {M : X → ℕ → ℕ → R} {v : X → Fin 6 → R}
    (hM : ∀ i j, Continuous fun x => M x i j) (hv : ∀ k, Continuous fun x => v x k) :
    ∀ p : DomPoly, Continuous fun x => startEval (M x) (v x) p
  | [] => by simpa only [startEval_nil] using continuous_const
  | s :: p => by
    simp only [startEval_cons]
    refine Continuous.add ?_ (continuous_startEval hM hv p)
    exact (continuous_const.mul (hM _ _)).mul (continuous_finsetProd _ fun k _ => (hv k).pow _)

theorem startEval_ofReal (M : ℕ → ℕ → ℝ) (v : Fin 6 → ℝ) : ∀ p : DomPoly,
    startEval (fun i j => (M i j : ℂ)) (fun k => (v k : ℂ)) p = ((startEval M v p : ℝ) : ℂ)
  | [] => by simp [startEval_nil]
  | s :: p => by
    simp only [startEval_cons, startEval_ofReal M v p, startTerm]
    push_cast
    rfl

/-- All terms have degree at most two in the first two variables. -/
def startDeg (p : DomPoly) : Bool := p.all fun s => Nat.ble (domDigit 0 s.1 + domDigit 1 s.1) 2

theorem startDeg_poly₀ : startDeg startPoly₀ = true := by decide +kernel

theorem startDeg_poly₁ : startDeg startPoly₁ = true := by decide +kernel

theorem startDeg_poly₂ : startDeg startPoly₂ = true := by decide +kernel

/-! ### The direction average -/

variable {Q₁ Q₂ t m : ℝ}

/-- The powers of the axis components at the reference pair. -/
noncomputable def refPow (Q₁ Q₂ t m : ℝ) (d : ℝ × ℝ) (i j : ℕ) : ℂ :=
  (I * m * axisU Q₁ d) ^ i * (-(I * m * axisV Q₂ t d)) ^ j

theorem continuous_refPow (Q₁ Q₂ t m : ℝ) (i j : ℕ) :
    Continuous fun d => refPow Q₁ Q₂ t m d i j := by
  unfold refPow; fun_prop

theorem dirAvg_refPow (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t ∈ Ioo (-1 : ℝ) 1) (hm : 0 < m)
    {i j : ℕ} (hij : i + j ≤ 2) :
    dirAvg (fun d => refPow Q₁ Q₂ t m d i j / (den₁ Q₁ m d * den₂ Q₂ t m d)) =
      (startMoment Q₁ Q₂ t m i j : ℂ) := by
  have key (c : ℂ) (f : ℝ × ℝ → ℂ) (r : ℝ)
      (h : c * dirAvg (fun d => f d / (den₁ Q₁ m d * den₂ Q₂ t m d)) = (r : ℂ))
      (hf : ∀ d, refPow Q₁ Q₂ t m d i j = c * f d) :
      dirAvg (fun d => refPow Q₁ Q₂ t m d i j / (den₁ Q₁ m d * den₂ Q₂ t m d)) = (r : ℂ) := by
    simp only [hf, mul_div_assoc]
    rw [dirAvg_const_mul, h]
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> try omega
  · refine key 1 (fun _ => 1) _ ?_ fun d => by simp [refPow]
    rw [dirAvg_inv_den_mul h1 h2 ht hm, one_mul]; rfl
  · refine key (-(I * m)) (fun d => axisV Q₂ t d) _ ?_ fun d => by simp [refPow]
    rw [neg_mul, dirAvg_axisV_div_den_mul h1 h2 ht hm, startMoment, ← ofReal_neg]
    congr 1
    ring
  · refine key (-(m : ℂ) ^ 2) (fun d => (axisV Q₂ t d : ℂ) ^ 2) _
      (dirAvg_axisV_sq_div_den_mul h1 h2 ht hm) fun d => ?_
    rw [refPow]
    linear_combination ((m : ℂ) ^ 2 * axisV Q₂ t d ^ 2) * I_sq
  · refine key (I * m) (fun d => axisU Q₁ d) _ (dirAvg_axisU_div_den_mul h1 h2 ht hm)
      fun d => by simp [refPow]
  · refine key ((m : ℂ) ^ 2) (fun d => (axisU Q₁ d : ℂ) * axisV Q₂ t d) _ ?_ fun d => ?_
    · have h := dirAvg_axisU_mul_axisV_div_den_mul h1 h2 ht hm
      rw [startMoment]
      push_cast at h ⊢
      linear_combination h / 4
    · rw [refPow]
      linear_combination (-(m : ℂ) ^ 2 * axisU Q₁ d * axisV Q₂ t d) * I_sq
  · refine key (-(m : ℂ) ^ 2) (fun d => (axisU Q₁ d : ℂ) ^ 2) _
      (dirAvg_axisU_sq_div_den_mul h1 h2 ht hm) fun d => ?_
    rw [refPow]
    linear_combination ((m : ℂ) ^ 2 * axisU Q₁ d ^ 2) * I_sq

/-- The direction average of an evaluated polynomial over the electron denominators. -/
theorem dirAvg_startEval (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t ∈ Ioo (-1 : ℝ) 1) (hm : 0 < m)
    (v : Fin 6 → ℝ) : ∀ p : DomPoly, startDeg p = true →
      dirAvg (fun d => startEval (refPow Q₁ Q₂ t m d) (fun k => (v k : ℂ)) p /
        (den₁ Q₁ m d * den₂ Q₂ t m d)) =
          ((startEval (startMoment Q₁ Q₂ t m) v p : ℝ) : ℂ)
  | [], _ => by simp [startEval_nil, dirAvg]
  | s :: p, h => by
    rw [startDeg, List.all_cons, Bool.and_eq_true] at h
    have hs := Nat.le_of_ble_eq_true h.1
    have hne (d : ℝ × ℝ) : den₁ Q₁ m d * den₂ Q₂ t m d ≠ 0 :=
      mul_ne_zero (den₁_ne_zero h1 m d) (den₂_ne_zero h2 t m d)
    have hc {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
        Continuous fun d => f d / (den₁ Q₁ m d * den₂ Q₂ t m d) := hf.div (by fun_prop) hne
    have e (d : ℝ × ℝ) : startEval (refPow Q₁ Q₂ t m d) (fun k => (v k : ℂ)) (s :: p) /
        (den₁ Q₁ m d * den₂ Q₂ t m d) =
          ((s.2 : ℂ) * ∏ k : Fin 6, (v k : ℂ) ^ domDigit (k + 2) s.1) *
            (refPow Q₁ Q₂ t m d (domDigit 0 s.1) (domDigit 1 s.1) /
              (den₁ Q₁ m d * den₂ Q₂ t m d)) +
          startEval (refPow Q₁ Q₂ t m d) (fun k => (v k : ℂ)) p /
            (den₁ Q₁ m d * den₂ Q₂ t m d) := by
      rw [startEval_cons, startTerm]
      ring
    have c1 := hc (continuous_refPow Q₁ Q₂ t m (domDigit 0 s.1) (domDigit 1 s.1))
    have c2 := hc (continuous_startEval (M := refPow Q₁ Q₂ t m) (v := fun _ k => (v k : ℂ))
      (continuous_refPow Q₁ Q₂ t m) (fun _ => continuous_const) p)
    simp only [e]
    rw [dirAvg_add (by fun_prop) c2, dirAvg_const_mul, dirAvg_refPow h1 h2 ht hm hs,
      dirAvg_startEval h1 h2 ht hm v p h.2, startEval_cons, startTerm]
    push_cast
    ring

/-- The direction average of the three polynomials over the powers of the Feynman denominator. -/
theorem dirAvg_startSum (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t ∈ Ioo (-1 : ℝ) 1) (hm : 0 < m)
    (v : Fin 6 → ℝ) (D : ℝ) :
    dirAvg (fun d => startSum (refPow Q₁ Q₂ t m d) (fun k => (v k : ℂ)) (D : ℂ) /
      (den₁ Q₁ m d * den₂ Q₂ t m d)) =
        ((startSum (startMoment Q₁ Q₂ t m) v D : ℝ) : ℂ) := by
  have hne (d : ℝ × ℝ) : den₁ Q₁ m d * den₂ Q₂ t m d ≠ 0 :=
    mul_ne_zero (den₁_ne_zero h1 m d) (den₂_ne_zero h2 t m d)
  have hc (p : DomPoly) : Continuous fun d =>
      startEval (refPow Q₁ Q₂ t m d) (fun k => (v k : ℂ)) p / (den₁ Q₁ m d * den₂ Q₂ t m d) :=
    (continuous_startEval (M := refPow Q₁ Q₂ t m) (v := fun _ k => (v k : ℂ))
      (continuous_refPow Q₁ Q₂ t m) (fun _ => continuous_const) p).div (by fun_prop) hne
  have e (d : ℝ × ℝ) : startSum (refPow Q₁ Q₂ t m d) (fun k => (v k : ℂ)) (D : ℂ) /
      (den₁ Q₁ m d * den₂ Q₂ t m d) =
        ((D : ℂ) ^ 3)⁻¹ * (startEval (refPow Q₁ Q₂ t m d) (fun k => (v k : ℂ)) startPoly₀ /
          (den₁ Q₁ m d * den₂ Q₂ t m d)) +
        ((D : ℂ) ^ 2)⁻¹ * (startEval (refPow Q₁ Q₂ t m d) (fun k => (v k : ℂ)) startPoly₁ /
          (den₁ Q₁ m d * den₂ Q₂ t m d)) +
        (D : ℂ)⁻¹ * (startEval (refPow Q₁ Q₂ t m d) (fun k => (v k : ℂ)) startPoly₂ /
          (den₁ Q₁ m d * den₂ Q₂ t m d)) := by
    rw [startSum]
    ring
  have c0 := hc startPoly₀
  have c1 := hc startPoly₁
  have c2 := hc startPoly₂
  simp only [e]
  rw [dirAvg_add (by fun_prop) (by fun_prop), dirAvg_add (by fun_prop) (by fun_prop),
    dirAvg_const_mul, dirAvg_const_mul, dirAvg_const_mul,
    dirAvg_startEval h1 h2 ht hm v _ startDeg_poly₀,
    dirAvg_startEval h1 h2 ht hm v _ startDeg_poly₁,
    dirAvg_startEval h1 h2 ht hm v _ startDeg_poly₂, startSum]
  push_cast
  ring

/-! ### The Feynman triangle -/

/-- The closed Feynman triangle. -/
def feynTri : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem isCompact_feynTri : IsCompact feynTri := by
  have h : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  refine h.of_isClosed_subset ?_ fun p hp =>
    ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem measurableSet_feynTri : MeasurableSet feynTri := isCompact_feynTri.measurableSet

/-- The iterated integral over the triangle. -/
theorem integral_feynTri {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    (hf : ContinuousOn f feynTri) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f (x, y) = ∫ p in feynTri, f p := by
  have hI : Integrable (feynTri.indicator f) (volume : Measure (ℝ × ℝ)) :=
    (hf.integrableOn_compact isCompact_feynTri).integrable_indicator measurableSet_feynTri
  have h1 (x : ℝ) : ∫ y, feynTri.indicator f (x, y) =
      (Icc (0 : ℝ) 1).indicator (fun x => ∫ y in (0 : ℝ)..(1 - x), f (x, y)) x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, intervalIntegral.integral_of_le (by linarith [hx.2]),
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have : (x, y) ∈ feynTri ↔ y ∈ Icc 0 (1 - x) :=
        ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩
      by_cases h : (x, y) ∈ feynTri
      · simp only [indicator_of_mem h, indicator_of_mem (this.1 h)]
      · simp only [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.2 h'))]
    · rw [indicator_of_notMem hx]
      have (y : ℝ) : feynTri.indicator f (x, y) = 0 :=
        indicator_of_notMem (fun h => hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩) _
      simp [this]
  rw [← integral_indicator measurableSet_feynTri, Measure.volume_eq_prod, integral_prod _ hI]
  simp only [h1]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

theorem one_le_denA {s₁ s₂ s₃ : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃) {p : ℝ × ℝ}
    (hp : p ∈ feynTri) : 1 ≤ denA s₁ s₂ s₃ p.1 p.2 := by
  have hz : 0 ≤ 1 - p.1 - p.2 := by linarith [hp.2.2]
  have a := mul_nonneg h1 (mul_nonneg hp.1 hp.2.1)
  have b := mul_nonneg h2 (mul_nonneg hp.1 hz)
  have c := mul_nonneg h3 (mul_nonneg hp.2.1 hz)
  unfold denA
  linarith

end QED.TotalProof.Lbl

end
