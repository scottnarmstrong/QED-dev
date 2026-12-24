/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordCross
public import QED.Polylog.PVWordRule

/-!
# Matching of principal values where the pole goes through infinity
-/

@[expose] public section

open Set Filter Polynomial Real QED.ThreeLoopE
open scoped Topology

namespace QED.Polylog

/-- **Words with letters of two sizes**: the letters `s i` with `b i`, and `y * s i` else. -/
theorem mwordInf_reg_two {ι : Type*} [DecidableEq ι] {o : ι} {s : ι → ℝ → ℝ} {l : ι → ℝ}
    {b : ι → Bool} {w : List ι} (hb : b o = false) (h0 : ∀ y, s o y = 0) (hl0 : l o = 0)
    (hl : ∀ i ∈ w, i ≠ o → 0 < l i)
    (h : ∀ i ∈ w, i ≠ o → ∃ C, ∀ᶠ y in 𝓝[>] 0, |s i y - l i| ≤ C * y) :
    MwordReg (𝓝[>] 0) (fun y => mwordInf (w.map fun i => if b i then s i y else y * s i y))
      (mwordConv (fun u => mwordInf (u.map fun i => if b i then l i else 0))
        (fun v => if ∀ i ∈ v, b i = false then mwordInf (v.map l) else 0) w) := by
  let r : ι → ℝ → ℝ := fun i y => if b i then s i y else y * s i y
  have hs : ∃ m M N, MwordSplit r (fun i => if b i then l i else 0) b m M N w := by
    refine MwordSplit.of_forall fun i hi => ?_
    by_cases hi0 : i = o
    · subst hi0
      refine ⟨1, 1, 1, by norm_num, le_rfl, le_rfl, le_rfl, by simp [hb], by simp [hb],
        by simp [hb], ?_⟩
      filter_upwards [mword_eventually_unit] with y hy
      simp [r, h0, hb, hy.1.le]
    · obtain ⟨C, hC⟩ := h i hi hi0
      cases hbi : b i with
      | true =>
        exact MwordSplit.of_lead (n := 0) (C := C) (hl i hi hi0) (by simpa [r, hbi] using hC)
          (by simp [hbi]) (by simp [hbi])
      | false =>
        refine MwordSplit.of_lead (n := 1) (C := C) (hl i hi hi0) ?_ (by simp [hbi])
          (by simp [hbi])
        filter_upwards [hC, self_mem_nhdsWithin] with y h1 (hy : 0 < y)
        simp only [r, hbi, Bool.false_eq_true, ite_false, pow_one, ← mul_sub, abs_mul,
          abs_of_pos hy]
        exact (mul_le_mul_of_nonneg_left h1 hy.le).trans_eq (by ring)
  obtain ⟨m, M, N, hs⟩ := hs
  have hV (v : List ι) (hv : ∀ i ∈ v, i ∈ w) (hbv : ∀ i ∈ v, b i = false) :
      MwordReg (𝓝[>] 0) (fun y => mwordInf (v.map (r · y))) (mwordInf (v.map l)) := by
    have hp : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ i ∈ v, i ≠ o → 0 < s i y := by
      refine (eventually_all_finite v.finite_toSet).2 fun i hi => ?_
      by_cases hi0 : i = o
      · simp [hi0]
      obtain ⟨C, hC⟩ := h i (hv i hi) hi0
      have ht : Tendsto (fun y : ℝ => C * y) (𝓝[>] 0) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      filter_upwards [hC, ht.eventually_lt_const (hl i (hv i hi) hi0)] with y h1 h2 _
      linarith [(abs_le.1 h1).1]
    refine (mwordReg_scale (A := fun u => mwordInf (u.map l)) h0 hp (fun u hu => ?_) 1).congr
      (Eventually.of_forall fun y => ?_)
    · exact mwordInf_reg h0 hl0 (fun i hi => hl i (hv i (hu.subset hi)))
        fun i hi => h i (hv i (hu.subset hi))
    · exact congrArg mwordInf (List.map_congr_left fun i hi => by simp [r, hbv i hi])
  have h1 := hs.inf_small (w := w) (fun v hv hbv => (hV v hv hbv).slow) fun i hi => hi
  refine MwordReg.of_small (mwordConv_reg (F := fun _ u => mwordInf (u.map _))
    (G := MwordSplit.tail r b) fun u v huv => (mwordReg_const _ _).mul ?_) h1
  by_cases hbv : ∀ i ∈ v, b i = false
  · simpa only [MwordSplit.tail, ite_eq_left hbv] using
      hV v (fun i hi => huv ▸ List.mem_append_right _ hi) hbv
  · simpa only [MwordSplit.tail, ite_eq_right hbv] using mwordReg_const _ 0

end QED.Polylog
