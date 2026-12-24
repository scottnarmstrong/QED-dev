/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jLiftOps
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Insertions are polynomial in the dimension

After `n` insertions the Gaussian integral is multiplied by a polynomial in `d` of degree at most
`n`, whose coefficients are smooth functions of the parameters where `U > 0`.
-/

public section

open scoped ContDiff

namespace QED.ThreeLoopE.SetEF3j

/-- The parameters with positive `U`. -/
@[expose] def jDom : Set (Fin 9 → ℝ) := {β | 0 < jU9 β}

theorem contDiff_jq (a b : Fin 3) : ContDiff ℝ ∞ (jq a b) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) i).mul contDiff_const

theorem contDiff_jb (a : Fin 3) : ContDiff ℝ ∞ (jb a) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) i).mul contDiff_const

theorem contDiff_jAdj (i : Fin 6) : ContDiff ℝ ∞ fun β => jAdj (fun a b => jq a b β) i := by
  have h := contDiff_jq
  fin_cases i
  · exact ((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 1 2))
  · exact ((h 0 2).mul (h 1 2)).sub ((h 0 1).mul (h 2 2))
  · exact ((h 0 1).mul (h 1 2)).sub ((h 0 2).mul (h 1 1))
  · exact ((h 0 0).mul (h 2 2)).sub ((h 0 2).mul (h 0 2))
  · exact ((h 0 1).mul (h 0 2)).sub ((h 0 0).mul (h 1 2))
  · exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 0 1))

theorem contDiff_jU9 : ContDiff ℝ ∞ jU9 := by
  have h := contDiff_jq; have h' := contDiff_jAdj
  have e : jU9 = fun β => jDet fun a b => jq a b β := funext jU9_eq
  rw [e]
  exact (((h 0 0).mul (h' 0)).add ((h 0 1).mul (h' 1))).add ((h 0 2).mul (h' 2))

theorem isOpen_jDom : IsOpen jDom := isOpen_lt continuous_const contDiff_jU9.continuous

theorem contDiffOn_jState (s : Fin 9) : ContDiffOn ℝ ∞ (fun β => jState β s) jDom := by
  have hA := contDiff_jAdj
  have hb := contDiff_jb
  have hU : ContDiffOn ℝ ∞ (fun β => jDet fun a b => jq a b β) jDom := by
    have e : jU9 = fun β => jDet fun a b => jq a b β := funext jU9_eq
    rw [← e]; exact contDiff_jU9.contDiffOn
  have h0 : ∀ β ∈ jDom, (jDet fun a b => jq a b β) ≠ 0 := fun β hβ => by
    rw [← jU9_eq]; exact ne_of_gt hβ
  have hN : ∀ i j k : Fin 6, ContDiff ℝ ∞ fun β =>
      jAdj (fun a b => jq a b β) i * jb 0 β + jAdj (fun a b => jq a b β) j * jb 1 β +
        jAdj (fun a b => jq a b β) k * jb 2 β := fun i j k =>
    (((hA i).mul (hb 0)).add ((hA j).mul (hb 1))).add ((hA k).mul (hb 2))
  have h1 : ∀ i j k : Fin 6, ContDiffOn ℝ ∞ (fun β => 1 -
      (jAdj (fun a b => jq a b β) i * jb 0 β + jAdj (fun a b => jq a b β) j * jb 1 β +
        jAdj (fun a b => jq a b β) k * jb 2 β) / jDet fun a b => jq a b β) jDom := fun i j k =>
    contDiffOn_const.sub ((hN i j k).contDiffOn.div hU h0)
  have h2 : ∀ i : Fin 6, ContDiffOn ℝ ∞ (fun β => jAdj (fun a b => jq a b β) i /
      (2 * jDet fun a b => jq a b β)) jDom := fun i =>
    (hA i).contDiffOn.div (contDiffOn_const.mul hU) fun β hβ => mul_ne_zero two_ne_zero (h0 β hβ)
  fin_cases s
  exacts [h1 0 1 2, h1 1 3 4, h1 2 4 5, h2 0, h2 1, h2 2, h2 3, h2 4, h2 5]

/-- `f d` is `G d` times a polynomial in `d` of degree at most `n` with smooth coefficients. -/
@[expose] def JPolyD (n : ℕ) (f : ℂ → (Fin 9 → ℝ) → ℂ) : Prop :=
  ∃ h : ℕ → (Fin 9 → ℝ) → ℂ, (∀ j, ContDiffOn ℝ ∞ (h j) jDom) ∧ (∀ j, n < j → h j = 0) ∧
    ∀ d, ∀ β ∈ jDom, f d β = jGauss d β * ∑ j ∈ Finset.range (n + 1), d ^ j * h j β

theorem jPolyD_gauss : JPolyD 0 jGauss := by
  refine ⟨fun j => if j = 0 then 1 else 0, fun j => ?_, fun j hj => ?_, fun d β _ => ?_⟩
  · dsimp only
    split_ifs
    exacts [contDiffOn_const, contDiffOn_const]
  · simp [Nat.pos_iff_ne_zero.1 hj]
  · simp

/-- The line derivative of a smooth function. -/
theorem hasDerivAt_line {h : (Fin 9 → ℝ) → ℂ} (hh : ContDiffOn ℝ ∞ h jDom) (i : Fin 9)
    {β : Fin 9 → ℝ} (hβ : β ∈ jDom) :
    HasDerivAt (fun u => h (Function.update β i u)) (fderiv ℝ h β (Pi.single i 1)) (β i) := by
  have h1 : HasFDerivAt h (fderiv ℝ h β) (Function.update β i (β i)) := by
    rw [Function.update_eq_self]
    exact ((hh.contDiffAt (isOpen_jDom.mem_nhds hβ)).differentiableAt (by simp)).hasFDerivAt
  exact h1.comp_hasDerivAt (β i) (hasDerivAt_update β i (β i))

/-- One insertion raises the degree in `d` by at most one. The function is differentiable along
the coordinate line. -/
theorem JPolyD.ins {n : ℕ} {f : ℂ → (Fin 9 → ℝ) → ℂ} (hf : JPolyD n f) (i : Fin 9) :
    JPolyD (n + 1) (fun d => jIns i (f d)) ∧ ∀ d, ∀ β ∈ jDom,
      DifferentiableAt ℝ (fun u => f d (Function.update β i u)) (β i) := by
  obtain ⟨h, hs, h0, he⟩ := hf
  let A : (Fin 9 → ℝ) → ℂ := fun β => (jMA (jQ i) (jState β) : ℂ)
  let B : (Fin 9 → ℝ) → ℂ := fun β => (jMB (jQ i) (jExt i) (jState β) : ℂ)
  have hx := contDiffOn_jState
  have hof : ContDiff ℝ ∞ fun r : ℝ => (r : ℂ) := Complex.ofRealCLM.contDiff
  have hC : ∀ j, ContDiffOn ℝ ∞ (fun β => jCv (jQ i) (jState β) j) jDom := by
    have e : ∀ a b c : Fin 9, ContDiffOn ℝ ∞ (fun β => jQ i 0 * jState β a + jQ i 1 * jState β b +
        jQ i 2 * jState β c) jDom := fun a b c =>
      ((contDiffOn_const.mul (hx a)).add (contDiffOn_const.mul (hx b))).add
        (contDiffOn_const.mul (hx c))
    intro j
    fin_cases j
    exacts [e 3 4 5, e 4 6 7, e 5 7 8]
  have hA : ContDiffOn ℝ ∞ A jDom := hof.comp_contDiffOn
    (((contDiffOn_const.mul (hC 0)).add (contDiffOn_const.mul (hC 1))).add
      (contDiffOn_const.mul (hC 2)))
  have hE : ContDiffOn ℝ ∞ (fun β => jEv (jQ i) (jExt i) (jState β)) jDom :=
    (((contDiffOn_const.mul (contDiffOn_const.sub (hx 0))).add
      (contDiffOn_const.mul (contDiffOn_const.sub (hx 1)))).add
      (contDiffOn_const.mul (contDiffOn_const.sub (hx 2)))).sub contDiffOn_const
  have hB : ContDiffOn ℝ ∞ B jDom := hof.comp_contDiffOn (contDiffOn_const.sub (hE.pow 2))
  have hderiv : ∀ d, ∀ β ∈ jDom, HasDerivAt (fun u => f d (Function.update β i u))
      (-(jGauss d β * (d * A β + B β)) * (∑ j ∈ Finset.range (n + 1), d ^ j * h j β) +
        jGauss d β * ∑ j ∈ Finset.range (n + 1), d ^ j * fderiv ℝ (h j) β (Pi.single i 1))
      (β i) := by
    intro d β hβ
    have h2 : HasDerivAt (fun u => ∑ j ∈ Finset.range (n + 1),
        d ^ j * h j (Function.update β i u))
        (∑ j ∈ Finset.range (n + 1), d ^ j * fderiv ℝ (h j) β (Pi.single i 1)) (β i) :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_line (hs j) i hβ).const_mul (d ^ j)
    have h3 := (hasDerivAt_jGauss d β i hβ).fun_mul h2
    simp only [Function.update_eq_self] at h3
    exact h3.congr_of_eventuallyEq ((eventually_jU9_pos β i hβ).mono fun u hu => he d _ hu)
  refine ⟨⟨fun j β => (if j = 0 then 0 else A β * h (j - 1) β) + B β * h j β -
    fderiv ℝ (h j) β (Pi.single i 1), fun j => ?_, fun j hj => ?_, fun d β hβ => ?_⟩,
    fun d β hβ => (hderiv d β hβ).differentiableAt⟩
  · refine (ContDiffOn.add ?_ (hB.mul (hs j))).sub ?_
    · split_ifs
      exacts [contDiffOn_const, hA.mul (hs _)]
    · exact ((hs j).fderiv_of_isOpen isOpen_jDom (by simp)).clm_apply contDiffOn_const
  · funext β
    have e1 : h j = 0 := h0 j (by omega)
    have e2 : h (j - 1) = 0 := h0 (j - 1) (by omega)
    simp [e1, e2]
  · change -deriv (fun u => f d (Function.update β i u)) (β i) = _
    rw [(hderiv d β hβ).deriv]
    have e1 : ∑ j ∈ Finset.range (n + 1 + 1), d ^ j * ((if j = 0 then 0 else A β * h (j - 1) β) +
        B β * h j β - fderiv ℝ (h j) β (Pi.single i 1)) =
        d * A β * (∑ j ∈ Finset.range (n + 1), d ^ j * h j β) +
          B β * (∑ j ∈ Finset.range (n + 1), d ^ j * h j β) -
          ∑ j ∈ Finset.range (n + 1), d ^ j * fderiv ℝ (h j) β (Pi.single i 1) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have z1 : h (n + 1) = 0 := h0 _ (by omega)
      congr 1
      · congr 1
        · rw [Finset.sum_range_succ']
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
            ite_true, mul_zero, add_zero, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        · rw [Finset.sum_range_succ, z1, Finset.mul_sum]
          simp only [Pi.zero_apply, mul_zero, add_zero]
          exact Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_range_succ, z1]
        simp
    rw [e1]
    ring

/-- Iterated insertions. -/
theorem JPolyD.iter {n : ℕ} {f : ℂ → (Fin 9 → ℝ) → ℂ} (hf : JPolyD n f) (i : Fin 9) (k : ℕ) :
    JPolyD (n + k) (fun d => (jIns i)^[k] (f d)) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih.ins i).1

end QED.ThreeLoopE.SetEF3j
