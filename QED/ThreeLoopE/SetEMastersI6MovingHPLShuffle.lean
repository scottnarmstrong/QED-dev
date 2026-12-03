/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6MovingHPLEndpoint
import QED.Polylog.HPLShuffle
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Shuffle product for the moving alphabet

The argument differential, the fixed-letter majorant and the
all-zero convention give the shuffle identity for the four poles.
-/

public section

open Real Set Filter Topology QED.Polylog.HPL

namespace QED.ThreeLoopE

private theorem i6_moving_word_pair_zero {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {u v : List I6MovingLetter}
    (hw : ¬(AllZero (u.map I6MovingLetter.fixed) ∧ AllZero (v.map I6MovingLetter.fixed))) :
    Tendsto (fun t => i6MovingHPL s u t * i6MovingHPL s v t) (𝓝[>] 0) (𝓝 0) := by
  let C := s⁻¹ ^ u.length * s⁻¹ ^ v.length
  have hc := (((tendsto_hpl_mul_hpl_zero hw).abs).const_mul C)
  rw [abs_zero, mul_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hu := (i6_movingHPL_control hs u).2 t ht
  have hv := (i6_movingHPL_control hs v).2 t ht
  have hh : 0 ≤ s⁻¹ ^ u.length := pow_nonneg (inv_nonneg.mpr hs.1.le) _
  exact (mul_le_mul hu hv (abs_nonneg _) (mul_nonneg hh (abs_nonneg _))).trans_eq (by
    unfold C
    ring)

private theorem i6_moving_shuffle_allZero {u v w : List I6MovingLetter}
    (h : w ∈ shuffle u v) :
    AllZero (w.map I6MovingLetter.fixed) ↔
      AllZero (u.map I6MovingLetter.fixed) ∧ AllZero (v.map I6MovingLetter.fixed) := by
  rw [← allZero_append, ← List.map_append]
  have hp := (perm_of_mem_shuffle h).map I6MovingLetter.fixed
  exact ⟨fun hz => hz.of_perm hp, fun hz => hz.of_perm hp.symm⟩

private theorem i6_moving_allZero_tendsto_one {s : ℝ} {w : List I6MovingLetter}
    (hw : AllZero (w.map I6MovingLetter.fixed)) (hn : w ≠ []) :
    Tendsto (i6MovingHPL s w) (𝓝[<] 1) (𝓝 0) := by
  rw [i6_movingHPL_allZero hw]
  exact tendsto_hpl_allZero_one hw (by simpa using hn)

/-- The derivative of `x ↦ ∑_{w ∈ L} H(a · w; x)` is `f a x ∑_{w ∈ L} H(w; x)` on `(0, 1)`. -/
private theorem i6_hasDerivAt_sum_movingHPL {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (a : I6MovingLetter) (L : List (List I6MovingLetter)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => ((L.map (a :: ·)).map fun w => i6MovingHPL s w y).sum)
      (a.kernel s x * (L.map fun w => i6MovingHPL s w x).sum) x := by
  induction L with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((i6_movingHPL_hasDerivAt_argument hs hx a w).fun_add ih).congr_deriv (by ring)

/-- The shuffle product, with `x` explicit (for the recursion). -/
private theorem i6_movingHPL_mul_aux {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∀ (u v : List I6MovingLetter) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
    i6MovingHPL s u x * i6MovingHPL s v x = ((shuffle u v).map fun w => i6MovingHPL s w x).sum
  | [], v, x, _ => by simp [i6MovingHPL]
  | a :: u, [], x, _ => by simp [i6MovingHPL]
  | a :: u, b :: v, x, hx => by
    set S : ℝ → ℝ :=
      fun y => ((shuffle (a :: u) (b :: v)).map fun w => i6MovingHPL s w y).sum with hS
    have hSsplit : S = fun y =>
        (((shuffle u (b :: v)).map (a :: ·)).map fun w => i6MovingHPL s w y).sum +
        (((shuffle (a :: u) v).map (b :: ·)).map fun w => i6MovingHPL s w y).sum := by
      funext y
      simp only [hS, shuffle_cons_cons, List.map_append, List.sum_append]
    have hd : ∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun y => i6MovingHPL s (a :: u) y * i6MovingHPL s (b :: v) y - S y) 0 y := by
      intro y hy
      have h1 := (i6_movingHPL_hasDerivAt_argument hs hy a u).fun_mul
        (i6_movingHPL_hasDerivAt_argument hs hy b v)
      have h2 := (i6_hasDerivAt_sum_movingHPL hs a (shuffle u (b :: v)) hy).fun_add
        (i6_hasDerivAt_sum_movingHPL hs b (shuffle (a :: u) v) hy)
      rw [hSsplit]
      refine (h1.fun_sub h2).congr_deriv ?_
      rw [← i6_movingHPL_mul_aux hs u (b :: v) y hy, ← i6_movingHPL_mul_aux hs (a :: u) v y hy]
      ring
    have hmem : ∀ w ∈ shuffle (a :: u) (b :: v), (AllZero (w.map I6MovingLetter.fixed) ↔
        AllZero ((a :: u).map I6MovingLetter.fixed) ∧
        AllZero ((b :: v).map I6MovingLetter.fixed)) := fun w hw => i6_moving_shuffle_allZero hw
    by_cases hz : AllZero ((a :: u).map I6MovingLetter.fixed) ∧
      AllZero ((b :: v).map I6MovingLetter.fixed)
    · -- both words are all zeros: compare the limits at `1⁻`
      have hL : Tendsto (fun y => i6MovingHPL s (a :: u) y * i6MovingHPL s (b :: v) y - S y)
          (𝓝[<] 1) (𝓝 0) := by
        have h1 := (i6_moving_allZero_tendsto_one (s := s) hz.1 (List.cons_ne_nil _ _)).mul
          (i6_moving_allZero_tendsto_one (s := s) hz.2 (List.cons_ne_nil _ _))
        have h2 : Tendsto S (𝓝[<] 1) (𝓝 0) := by
          have := tendsto_list_sum (l := shuffle (a :: u) (b :: v))
            (f := fun w y => i6MovingHPL s w y)
            (a := fun _ => (0 : ℝ)) (x := 𝓝[<] 1) fun w hw => by
              refine i6_moving_allZero_tendsto_one ((hmem w hw).2 hz) ?_
              intro h
              have := length_of_mem_shuffle hw
              simp [h] at this
          simpa using this
        simpa using h1.sub h2
      have := eq_of_hasDerivAt_zero_of_tendsto_left zero_lt_one hd hL x hx
      linarith
    · -- otherwise: compare the limits at `0⁺`
      have hL : Tendsto (fun y => i6MovingHPL s (a :: u) y * i6MovingHPL s (b :: v) y - S y)
          (𝓝[>] 0) (𝓝 0) := by
        have h1 := i6_moving_word_pair_zero hs hz
        have h2 : Tendsto S (𝓝[>] 0) (𝓝 0) := by
          have := tendsto_list_sum (l := shuffle (a :: u) (b :: v))
            (f := fun w y => i6MovingHPL s w y)
            (a := fun _ => (0 : ℝ)) (x := 𝓝[>] 0) fun w hw =>
              i6_movingHPL_tendsto_argument_zero hs w fun h => hz ((hmem w hw).1 h)
          simpa using this
        simpa using h1.sub h2
      have := eq_of_hasDerivAt_zero_of_tendsto_right zero_lt_one hd hL x hx
      linarith
termination_by u v => u.length + v.length

/-- The shuffle product of harmonic polylogarithms: for `0 < x < 1`,
`H(u; x) H(v; x) = ∑_{w ∈ u ⧢ v} H(w; x)`, the sum over the shuffles counted with
multiplicity. -/
theorem i6_movingHPL_mul {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (u v : List I6MovingLetter)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i6MovingHPL s u x * i6MovingHPL s v x = ((shuffle u v).map fun w => i6MovingHPL s w x).sum :=
  i6_movingHPL_mul_aux hs u v x hx

end QED.ThreeLoopE
