/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelMerge
public import QED.ChainProof.SetDModelLift
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Merging a list of duplicate Feynman lines

The distinct parameters occupy the initial slots. Each duplicate is removed
from the end and added to the slot of its representative. Its fibre integral
increases the representative's factorial-normalized exponent by one.
-/

public section

open MeasureTheory
open QED.Integration.Feynman
open QED.Integration.LoopParam

namespace QED.ChainProof.SetDModel

/-- Attach one value per duplicate at the end, starting with the last label in the list. -/
@[expose] def sdModelAppendCopies {T : Type*} {m : ℕ} (f g : Fin (m + 1) → T) :
    (copies : List (Fin (m + 1))) → Fin (m + copies.length + 1) → T
  | [] => f
  | i :: copies => Fin.snoc (sdModelAppendCopies f g copies) (g i)

/-- The position of a representative among the parameters including its duplicates. -/
@[expose] def sdModelRepresentative {m : ℕ} (n : ℕ) (i : Fin (m + 1)) : Fin (m + n + 1) :=
  Fin.castLE (by omega) i

/-- Remove the copies in the stated order and add their barycentric parameters. -/
@[expose] def sdModelCollapseCopies {m : ℕ} :
    (copies : List (Fin (m + 1))) → (Fin (m + copies.length + 1) → ℝ) → Fin (m + 1) → ℝ
  | [], z => z
  | i :: copies, z => sdModelCollapseCopies copies
      (sdModelMerge (sdModelRepresentative copies.length i) z)

private theorem representative_succ {m : ℕ} (n : ℕ) (i : Fin (m + 1)) :
    sdModelRepresentative (n + 1) i = (sdModelRepresentative n i).castSucc := rfl

private theorem appendCopies_at_rep {T : Type*} {m : ℕ} (f g : Fin (m + 1) → T)
    (copies : List (Fin (m + 1))) (i : Fin (m + 1)) :
    sdModelAppendCopies f g copies (sdModelRepresentative copies.length i) = f i := by
  induction copies with
  | nil => rfl
  | cons j copies ih =>
    rw [show sdModelRepresentative (j :: copies).length i = _ from
      representative_succ copies.length i, sdModelAppendCopies, Fin.snoc_castSucc]
    exact ih

private theorem appendCopies_update {T : Type*} {m : ℕ} (f g : Fin (m + 1) → T)
    (copies : List (Fin (m + 1))) (i : Fin (m + 1)) (v : T) :
    sdModelAppendCopies (Function.update f i v) g copies =
      Function.update (sdModelAppendCopies f g copies) (sdModelRepresentative copies.length i) v :=
  by
    induction copies with
    | nil => rfl
    | cons j copies ih =>
      rw [sdModelAppendCopies, sdModelAppendCopies, show
        sdModelRepresentative (j :: copies).length i = _ from representative_succ copies.length i,
        ih]
      funext k
      induction k using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last _).symm, Fin.snoc_last]
      | cast k =>
        by_cases hk : k = sdModelRepresentative copies.length i
        · rw [hk, Function.update_self, Fin.snoc_castSucc, Function.update_self]
        · rw [Function.update_of_ne (Fin.castSucc_injective _ |>.ne hk), Fin.snoc_castSucc,
            Function.update_of_ne hk, Fin.snoc_castSucc]

private theorem continuous_merge_parameter {m : ℕ} (i : Fin (m + 1)) :
    Continuous (sdModelMerge i) := by
  refine continuous_pi fun k => ?_
  by_cases hk : k = i
  · subst k
    simp only [sdModelMerge, Function.update_self]
    fun_prop
  · simp only [sdModelMerge, Function.update_of_ne hk, Fin.init]
    fun_prop

private theorem continuous_collapseCopies {m : ℕ} (copies : List (Fin (m + 1))) :
    Continuous (sdModelCollapseCopies copies) := by
  induction copies with
  | nil => exact continuous_id
  | cons j copies ih => exact ih.comp (continuous_merge_parameter _)

/-- The barycentric pushforward for any number of duplicate parameters, with existing powers
on the representative lines. The initial exponents are stored as exponent minus one. -/
theorem sdModel_integral_simplex_collapseCopies {m : ℕ} (copies : List (Fin (m + 1)))
    (d : Fin (m + 1) → ℕ) (f : (Fin (m + 1) → ℝ) → ℂ) (hf : Measurable f) :
    (∫ x in simplexSet (m + copies.length),
      sdModelWeight (fun j => sdModelAppendCopies d 0 copies j + 1) (simplexPoint x) *
        f (sdModelCollapseCopies copies (simplexPoint x))) =
      ∫ y in simplexSet m,
        sdModelWeight (fun j => d j + copies.count j + 1) (simplexPoint y) *
          f (simplexPoint y) := by
  induction copies generalizing d with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, sdModelCollapseCopies, sdModelAppendCopies,
      List.count_nil]
  | cons i copies ih =>
    let j := sdModelRepresentative copies.length i
    let d' := sdModelAppendCopies d 0 copies
    let g := f ∘ sdModelCollapseCopies copies
    have hg : Measurable g := hf.comp (continuous_collapseCopies copies).measurable
    have hleft (x : Fin (m + (i :: copies).length) → ℝ) :
        sdModelWeight (fun j => sdModelAppendCopies d 0 (i :: copies) j + 1) (simplexPoint x) =
          ∏ k : Fin (m + copies.length + 1),
          (simplexPoint x k.castSucc : ℂ) ^ d' k / ((d' k).factorial : ℂ) := by
      unfold sdModelWeight
      rw [Fin.prod_univ_castSucc]
      simp only [sdModelAppendCopies, Fin.snoc_last, Fin.snoc_castSucc, Nat.add_sub_cancel,
        Pi.zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, d']
      rfl
    simp only [hleft]
    have hmerge := sdModel_integral_simplex_merge_factorials j d' g hg
    change (∫ x in simplexSet (m + copies.length + 1),
        (∏ k : Fin (m + copies.length + 1),
          (simplexPoint x k.castSucc : ℂ) ^ d' k / ((d' k).factorial : ℂ)) *
          g (sdModelMerge j (simplexPoint x))) = _
    rw [hmerge]
    have hup : Function.update d' j (d' j + 1) =
        sdModelAppendCopies (Function.update d i (d i + 1)) 0 copies := by
      rw [appendCopies_update, show d' j = d i from appendCopies_at_rep _ _ _ _]
    rw [hup]
    have hc (k : Fin (m + 1)) :
        Function.update d i (d i + 1) k + copies.count k = d k + (i :: copies).count k := by
      by_cases hk : k = i
      · subst k
        simp [Nat.add_assoc, Nat.add_comm]
      · have hki : ¬ i = k := Ne.symm hk
        simp [hk, hki]
    simpa only [g, Function.comp_apply, sdModelWeight, Nat.add_sub_cancel, hc] using
      ih (Function.update d i (d i + 1))

private theorem barycentricKernel_collapseCopies {L m : ℕ} (copies : List (Fin (m + 1)))
    (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ) (n : ℕ)
    (z : Fin (m + copies.length + 1) → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    sdModelBarycentricKernel (sdModelAppendCopies α α copies) (sdModelAppendCopies p p copies)
        (sdModelAppendCopies M M copies) P n z ℓ =
      sdModelBarycentricKernel α p M P n (sdModelCollapseCopies copies z) ℓ := by
  induction copies with
  | nil => rfl
  | cons i copies ih =>
    simp only [sdModelAppendCopies, sdModelCollapseCopies]
    rw [← appendCopies_at_rep α α copies i, ← appendCopies_at_rep p p copies i,
      ← appendCopies_at_rep M M copies i, sdModel_barycentricKernel_repeat]
    exact ih _

private theorem appendCopies_zero {m : ℕ} (copies : List (Fin (m + 1))) :
    sdModelAppendCopies (0 : Fin (m + 1) → ℕ) 0 copies = 0 := by
  induction copies with
  | nil => rfl
  | cons i copies ih =>
    simp only [sdModelAppendCopies, ih, Pi.zero_apply]
    funext j
    induction j using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply]

/-- Merge all repeated lines of a word into powers on the distinct lines. The factorial and
denominator power still count the full list of original lines. -/
theorem sdModel_pvL_collapseCopies {L m : ℕ} (copies : List (Fin (m + 1)))
    (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    pvL (sdModelAppendCopies α α copies) (sdModelAppendCopies p p copies)
        (sdModelAppendCopies M M copies) P =
      ((m + copies.length).factorial : ℂ) * ∫ x in simplexSet m,
        sdModelWeight (fun j => copies.count j + 1) (simplexPoint x) *
          (Complex.I ^ L * ∫ ℓ, sdModelBarycentricKernel α p M P
            (m + copies.length + 1) (simplexPoint x) ℓ) := by
  let f := fun z => Complex.I ^ L * ∫ ℓ, sdModelBarycentricKernel α p M P
    (m + copies.length + 1) z ℓ
  have hInt : StronglyMeasurable (fun z => ∫ ℓ, sdModelBarycentricKernel α p M P
      (m + copies.length + 1) z ℓ) :=
    (sdModel_measurable_barycentricKernel α p M P _).stronglyMeasurable.integral_prod_right'
  have hf : Measurable f := measurable_const.mul hInt.measurable
  have h := sdModel_integral_simplex_collapseCopies copies 0 f hf
  have hweight (z : Fin (m + copies.length + 1) → ℝ) :
      sdModelWeight (fun i => sdModelAppendCopies (0 : Fin (m + 1) → ℕ) 0 copies i + 1) z =
        1 := by
    simp only [appendCopies_zero, Pi.zero_apply, zero_add, sdModelWeight, Nat.sub_self, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, Finset.prod_const_one]
  simp only [hweight, one_mul, Pi.zero_apply, zero_add] at h
  unfold pvL
  congr 1
  change _ = ∫ x in simplexSet m, sdModelWeight (fun j => copies.count j + 1) (simplexPoint x) *
    f (simplexPoint x)
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  have hk (ℓ : Fin L → Fin 4 → ℝ) :
      euclNumeratorKernelLoopParam (sdModelAppendCopies α α copies) (sdModelAppendCopies p p copies)
        (sdModelAppendCopies M M copies) P 0 x ℓ =
        sdModelBarycentricKernel (sdModelAppendCopies α α copies) (sdModelAppendCopies p p copies)
          (sdModelAppendCopies M M copies) P (m + copies.length + 1) (simplexPoint x) ℓ := by
    simp only [euclNumeratorKernelLoopParam, sdModelBarycentricKernel, sdModelBarycentricShift,
      loopParamShift, Complex.ofReal_zero, zero_mul, sub_zero]
  simp only [f, hk, barycentricKernel_collapseCopies]

end QED.ChainProof.SetDModel
