/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclidParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix

/-!
# The closed loop as a sum of Feynman integrals

The orders and slots of the closed loop may be summed before or after the integral over the two
Feynman parameters, because every term is continuous on the closed triangle.
-/

public section

open MeasureTheory Set Matrix Complex
open QED.ThreeLoopD.SetDTrace

namespace QED.TotalProof.Lbl

/-- The integral over the triangle of Feynman parameters. -/
private noncomputable def triInt (f : ℝ → ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f x y

/-- Functions which agree on the triangle with a continuous function. -/
private def TriCont (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ F : ℝ × ℝ → ℂ, Continuous F ∧ ∀ x y : ℝ, 0 ≤ y → 0 ≤ x → x + y ≤ 1 → f x y = F (x, y)

private theorem tri_congr {f h : ℝ → ℝ → ℂ}
    (hf : ∀ x y : ℝ, 0 ≤ y → 0 ≤ x → x + y ≤ 1 → f x y = h x y) : triInt f = triInt h := by
  refine intervalIntegral.integral_congr fun x hx => intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [uIcc_of_le (sub_nonneg.mpr hx.2)] at hy
  exact hf x y hy.1 hx.1 (by linarith [hy.2])

private theorem continuous_inner {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    Continuous fun x : ℝ => ∫ y in (0 : ℝ)..(1 - x), F (x, y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x y => F (x, y)) hF (continuous_const.sub continuous_id)

private theorem tri_add {f h : ℝ → ℝ → ℂ} (hf : TriCont f) (hh : TriCont h) :
    TriCont (fun x y => f x y + h x y) ∧
      triInt (fun x y => f x y + h x y) = triInt f + triInt h := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨H, hH, hH'⟩ := hh
  refine ⟨⟨fun q => F q + H q, hF.add hH, fun x y h1 h2 h3 => by
    change f x y + h x y = _
    rw [hF' x y h1 h2 h3, hH' x y h1 h2 h3]⟩, ?_⟩
  rw [tri_congr hF', tri_congr hH', tri_congr (h := fun x y => F (x, y) + H (x, y))
    fun x y h1 h2 h3 => by rw [hF' x y h1 h2 h3, hH' x y h1 h2 h3]]
  unfold triInt
  rw [← intervalIntegral.integral_add ((continuous_inner hF).intervalIntegrable _ _)
    ((continuous_inner hH).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact intervalIntegral.integral_add ((hF.comp (by fun_prop)).intervalIntegrable _ _)
    ((hH.comp (by fun_prop)).intervalIntegrable _ _)

private theorem tri_mul (c : ℂ) {f : ℝ → ℝ → ℂ} (hf : TriCont f) :
    TriCont (fun x y => c * f x y) ∧ triInt (fun x y => c * f x y) = c * triInt f := by
  obtain ⟨F, hF, hF'⟩ := hf
  refine ⟨⟨fun q => c * F q, continuous_const.mul hF, fun x y h1 h2 h3 => by
    change c * f x y = _
    rw [hF' x y h1 h2 h3]⟩, ?_⟩
  simp only [triInt, intervalIntegral.integral_const_mul]

private theorem tri_zero : TriCont (fun _ _ => 0) ∧ triInt (fun _ _ => 0) = 0 :=
  ⟨⟨fun _ => 0, continuous_const, fun _ _ _ _ _ => rfl⟩, by simp [triInt]⟩

private theorem tri_list {ι : Type*} (l : List ι) (f : ι → ℝ → ℝ → ℂ) (hf : ∀ i, TriCont (f i)) :
    TriCont (fun x y => (l.map fun i => f i x y).sum) ∧
      triInt (fun x y => (l.map fun i => f i x y).sum) = (l.map fun i => triInt (f i)).sum := by
  induction l with
  | nil => simpa using tri_zero
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := tri_add (hf i) ih.1
    exact ⟨h.1, by rw [h.2, ih.2]⟩

private theorem tri_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℂ) (hf : ∀ i, TriCont (f i)) :
    TriCont (fun x y => ∑ i ∈ s, f i x y) ∧
      triInt (fun x y => ∑ i ∈ s, f i x y) = ∑ i ∈ s, triInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tri_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h := tri_add (hf i) ih.1
    exact ⟨h.1, by rw [h.2, ih.2]⟩

/-! ### Continuity of a term -/

private theorem continuous_loopWord {X : Type*} [TopologicalSpace X]
    (H : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) {S : X → Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hS : Continuous S) : Continuous fun q => loopWord H (S q) := by
  have h (i : Fin 5) : Continuous fun q => S q i := (continuous_apply i).comp hS
  unfold loopWord
  exact (((((((((continuous_const.matrix_mul (h 0)).matrix_mul continuous_const).matrix_mul
    (h 1)).matrix_mul continuous_const).matrix_mul (h 2)).matrix_mul continuous_const).matrix_mul
    (h 3)).matrix_mul continuous_const).matrix_mul (h 4)).matrix_trace

private theorem loopDen_ge (k₁ k₃ : Fin 4 → ℝ) {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hxy : x + y ≤ 1) : 1 ≤ loopDen k₁ k₃ x y := by
  have h (k : Fin 4 → ℝ) : 0 ≤ sqE k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0 : 0 ≤ 1 - x - y := by linarith
  have h1 := mul_nonneg (mul_nonneg hx hy) (h (k₃ - k₁))
  have h2 := mul_nonneg (mul_nonneg hx h0) (h k₁)
  have h3 := mul_nonneg (mul_nonneg hy h0) (h k₃)
  unfold loopDen denA
  nlinarith [h1, h2, h3]

private theorem triCont_loopTerm (σ : Fin 6) (j : Fin 4) (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : TriCont fun x y => loopTerm σ j k₁ k₃ x y a u ρ := by
  let H := loopVertex σ j a u ρ
  let S (q : ℝ × ℝ) (i : Fin 5) := loopNumerator k₁ k₃ q.1 q.2 (loopLine σ j i)
  let D (q : ℝ × ℝ) : ℂ := ((max 1 (loopDen k₁ k₃ q.1 q.2) : ℝ) : ℂ)
  have hD : Continuous D := by
    refine continuous_ofReal.comp (continuous_const.max ?_)
    unfold loopDen denA
    fun_prop
  have hD0 (q) : D q ≠ 0 :=
    ofReal_ne_zero.mpr (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  have hS : Continuous S := by
    refine continuous_pi fun i => ?_
    refine continuous_const.sub ?_
    unfold slashE castE
    refine continuous_finsetSum _ fun μ _ => ?_
    refine Continuous.smul (continuous_ofReal.comp ?_) continuous_const
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hu {T : ℝ × ℝ → Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hT : Continuous T) (i : Fin 5)
      (B : Matrix (Fin 4) (Fin 4) ℂ) : Continuous fun q => Function.update (T q) i B :=
    hT.update i continuous_const
  have h0 : Continuous fun q => loopNum₀ H (S q) := continuous_loopWord H hS
  have h2 : Continuous fun q => loopNum₂ H (S q) := by
    unfold loopNum₂
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun ν _ => continuous_loopWord H (hu (hu hS _ _) _ _)
  have h4 : Continuous fun q => loopNum₄ H (S q) := by
    unfold loopNum₄
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun h _ => continuous_finsetSum _ fun l _ => ?_
    split_ifs
    · exact continuous_finsetSum _ fun ν _ => continuous_finsetSum _ fun τ _ =>
        continuous_loopWord H (hu (hu (hu (hu hS _ _) _ _) _ _) _ _)
    · exact continuous_const
  have hw : Continuous fun q : ℝ × ℝ => (loopWeight σ j q.1 q.2 : ℂ) := by
    refine continuous_ofReal.comp ?_
    unfold loopWeight
    refine continuous_finsetProd _ fun i _ => Continuous.div_const (Continuous.pow ?_ _) _
    fin_cases i <;> simp <;> fun_prop
  refine ⟨fun q => (loopWeight σ j q.1 q.2 : ℂ) * (2 * loopNum₀ H (S q) / D q ^ 3 +
    loopNum₂ H (S q) / (2 * D q ^ 2) + loopNum₄ H (S q) / (4 * D q)), ?_, fun x y h1 h2 h3 => ?_⟩
  · refine hw.mul (((Continuous.div (continuous_const.mul h0) (hD.pow 3)
      fun q => pow_ne_zero _ (hD0 q)).add (Continuous.div h2 (continuous_const.mul (hD.pow 2))
      fun q => mul_ne_zero two_ne_zero (pow_ne_zero _ (hD0 q)))).add
      (Continuous.div h4 (continuous_const.mul hD)
      fun q => mul_ne_zero (by norm_num) (hD0 q)))
  · simp only [loopTerm, D, max_eq_right (loopDen_ge k₁ k₃ h1 h2 h3)]
    rfl

/-- The sum over the orders and slots of the integrated terms is the closed loop. -/
theorem lbl_loopTensor_eq (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    loopTensor k₁ k₃ a u ρ = ∑ σ : Fin 6, sdTraceRouteSign σ *
      ((sdTraceActiveSlots σ).map fun j =>
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), loopTerm σ j k₁ k₃ x y a u ρ).sum := by
  have h (σ : Fin 6) := tri_list (sdTraceActiveSlots σ)
    (fun j x y => loopTerm σ j k₁ k₃ x y a u ρ) fun j => triCont_loopTerm σ j k₁ k₃ a u ρ
  have h' (σ : Fin 6) := tri_mul (sdTraceRouteSign σ) (h σ).1
  refine (tri_sum Finset.univ _ fun σ => (h' σ).1).2.trans (Finset.sum_congr rfl fun σ _ => ?_)
  rw [(h' σ).2, (h σ).2]
  rfl

end QED.TotalProof.Lbl

end
