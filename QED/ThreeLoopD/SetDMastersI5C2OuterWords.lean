/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLDelete
public import QED.ThreeLoopD.SetDMastersI5C2MPLShuffle
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Weighted words for the outer variable

The endpoint derivative prepends one letter to each term, and products
are expanded by shuffle. The value at the base is the empty-word
coefficient when every nonempty word contains a nonzero letter.
-/

public section

open Set Filter Topology
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

/-- Shuffle product of weighted words. -/
@[expose] def wordProduct (L M : List (ℂ × List I5C2Pole)) :
    List (ℂ × List I5C2Pole) :=
  L.flatMap fun p => M.flatMap fun q => (shuffle p.2 q.2).map fun w => (p.1 * q.1, w)

/-- Prepend each letter with its weight to each term. -/
@[expose] def prependWeights (K : List (ℂ × I5C2Pole)) (L : List (ℂ × List I5C2Pole)) :
    List (ℂ × List I5C2Pole) :=
  K.flatMap fun k => L.map fun p => (k.1 * p.1, k.2 :: p.2)

/-- The weighted sum of the kernels that enter a logarithmic derivative. -/
@[expose] noncomputable def evalKernelWeights (s : ℝ) (K : List (ℂ × I5C2Pole)) (v : ℝ) : ℂ :=
  (K.map fun k => k.1 * kernel s k.2 v).sum

theorem evalDeletions_append (s v : ℝ) (L M : List (ℂ × List I5C2Pole)) :
    evalDeletions s (L ++ M) v = evalDeletions s L v + evalDeletions s M v := by
  simp only [evalDeletions, List.map_append, List.sum_append]

theorem evalDeletions_scale (s v : ℝ) (c : ℂ) (L : List (ℂ × List I5C2Pole)) :
    evalDeletions s (L.map fun p => (c * p.1, p.2)) v = c * evalDeletions s L v := by
  induction L with
  | nil => simp [evalDeletions]
  | cons p L ih =>
    simp only [List.map_cons, evalDeletions, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem evalDeletions_mul {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (L M : List (ℂ × List I5C2Pole)) :
    evalDeletions s (wordProduct L M) v = evalDeletions s L v * evalDeletions s M v := by
  induction L with
  | nil => simp [evalDeletions, wordProduct]
  | cons p L ih =>
    simp only [wordProduct, List.flatMap_cons] at ih ⊢
    rw [evalDeletions_append, ih]
    suffices h : evalDeletions s
        (M.flatMap fun q => (shuffle p.2 q.2).map fun w => (p.1 * q.1, w)) v =
        (p.1 * iterated s p.2 v) * evalDeletions s M v by
      rw [h]
      simp only [evalDeletions, List.map_cons, List.sum_cons]
      ring
    clear ih
    induction M with
    | nil => simp [evalDeletions]
    | cons q M ihM =>
      simp only [List.flatMap_cons, evalDeletions_append, ihM]
      have h := iterated_mul_iterated hs hv p.2 q.2
      suffices hh : evalDeletions s
          ((shuffle p.2 q.2).map fun w => (p.1 * q.1, w)) v =
          (p.1 * q.1) * ((shuffle p.2 q.2).map fun w => iterated s w v).sum by
        rw [hh, ← h]
        simp only [evalDeletions, List.map_cons, List.sum_cons]
        ring
      generalize shuffle p.2 q.2 = W
      clear h ihM
      induction W with
      | nil => simp [evalDeletions]
      | cons w W ihW =>
        simp only [evalDeletions, List.map_cons, List.sum_cons] at ihW ⊢
        rw [ihW, mul_add]

private theorem hasDerivAt_evalDeletions_single_prepend {s v : ℝ}
    (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (k : ℂ × I5C2Pole) (L : List (ℂ × List I5C2Pole)) :
    HasDerivAt (evalDeletions s (L.map fun p => (k.1 * p.1, k.2 :: p.2)))
      ((k.1 * kernel s k.2 v) * evalDeletions s L v) v := by
  induction L with
  | nil =>
    change HasDerivAt (fun _ => 0) ((k.1 * kernel s k.2 v) * 0) v
    rw [mul_zero]
    exact hasDerivAt_const v 0
  | cons p L ih =>
    simp only [evalDeletions, List.map_cons, List.sum_cons] at ih ⊢
    have h := ((hasDerivAt_iterated_cons hs hv k.2 p.2).const_mul (k.1 * p.1)).fun_add ih
    exact h.congr_deriv (by ring)

theorem hasDerivAt_evalDeletions_prepend {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (K : List (ℂ × I5C2Pole)) (L : List (ℂ × List I5C2Pole)) :
    HasDerivAt (evalDeletions s (prependWeights K L))
      (evalKernelWeights s K v * evalDeletions s L v) v := by
  induction K with
  | nil =>
    change HasDerivAt (fun _ => 0) (0 * evalDeletions s L v) v
    rw [zero_mul]
    exact hasDerivAt_const v (0 : ℂ)
  | cons k K ih =>
    simp only [prependWeights, List.flatMap_cons, evalKernelWeights, List.map_cons,
      List.sum_cons] at ih ⊢
    have h := (hasDerivAt_evalDeletions_single_prepend hs hv k L).fun_add ih
    apply (h.congr_deriv (by ring : _ = _)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun x => evalDeletions_append s x _ _

theorem hasDerivAt_evalDeletions_log {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (c : ℂ) (K : List (ℂ × I5C2Pole)) :
    HasDerivAt (evalDeletions s ((c, []) :: K.map fun k => (k.1, [k.2])))
      (evalKernelWeights s K v) v := by
  have he : prependWeights K [(1, [])] = K.map (fun k => (k.1, [k.2])) := by
    induction K with
    | nil => rfl
    | cons k K ih => simp [prependWeights, ← ih]
  have h := hasDerivAt_evalDeletions_prepend hs hv K [(1, [])]
  rw [he] at h
  have h1 : evalDeletions s [(1, [])] v = 1 := by simp [evalDeletions, iterated_nil]
  rw [h1, mul_one] at h
  apply (h.const_add c).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun x => by
    simp only [evalDeletions, List.map_cons, List.sum_cons, iterated_nil, mul_one]

/-- Coefficient of the empty word. -/
@[expose] noncomputable def wordConstant (L : List (ℂ × List I5C2Pole)) : ℂ :=
  (L.map fun p => if p.2 = [] then p.1 else 0).sum

theorem tendsto_evalDeletions_base {s : ℝ} (hs : s ∈ Ioo 0 1)
    (L : List (ℂ × List I5C2Pole))
    (hL : ∀ p ∈ L, p.2 = [] ∨ ¬ AllZero (p.2.map shadow)) :
    Tendsto (evalDeletions s L) (𝓝[>] 0) (𝓝 (wordConstant L)) := by
  induction L with
  | nil =>
    exact
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 0) (𝓝 0))
  | cons p L ih =>
    have ht := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    have h : Tendsto (fun v => p.1 * iterated s p.2 v) (𝓝[>] 0)
        (𝓝 (if p.2 = [] then p.1 else 0)) := by
      rcases hL p (List.mem_cons_self ..) with he | hn
      · simpa only [he, iterated_nil, mul_one, ite_eq_left] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => p.1) (𝓝[>] 0) (𝓝 p.1))
      · have he : p.2 ≠ [] := fun he => hn (by simp [he, allZero_nil])
        simpa only [ite_eq_right he, mul_zero] using tendsto_const_nhds.mul
          (tendsto_iterated_zero hs hn)
    exact h.add ht

end QED.ThreeLoopD.I5C2Pole
