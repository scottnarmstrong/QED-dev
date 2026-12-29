/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.PathRowTests
public import QED.FourLoop.GroupV.SetThree.PathFunctions
public import QED.FourLoop.GroupV.EndBounds

/-!
# The functions of the path of set 3 at both ends
-/

open Finset Filter Topology
open QED.FourLoop.Ends (theta)
open QED.FourLoop.Passage (SizesAtZero SizesAtInfinity)

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree

/-- The functions of the path of set 3. -/
noncomputable def pathValue (t : ℝ) (i : Fin 358) : ℝ := fnT (pathFunction i) t

/-- `16` times the power of `t` at the mass shell: `1/4` with a value there, else `-1/16`. -/
def zeroExponent (i : Fin 358) : ℤ := bif fnConv (pathFunction i) then 4 else -1

/-- Points close to zero from the right are between zero and one. -/
theorem eventually_mem_Ioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos

/-- **The functions at the mass shell.** -/
noncomputable def sizesAtZero : SizesAtZero pathValue where
  c i := fnConv (pathFunction i)
  p := zeroExponent
  pos i h := by
    have h : fnConv (pathFunction i) = true := h
    simp [zeroExponent, h]
  val i := by
    cases hc : fnConv (pathFunction i) with
    | true =>
      obtain ⟨K, hK⟩ := fnT_zero_bound (pathFunction_lt i) hc
      refine ⟨K, eventually_mem_Ioo.mono fun t ht => ?_⟩
      have := hK t ht
      simp only [zeroExponent, hc, pathValue, Bool.cond_true, ite_true]
      norm_num at this ⊢
      exact this
    | false =>
      obtain ⟨K, hK⟩ := theta_fnT_edge_bound (pathFunction_lt i) hc 0
      refine ⟨K, eventually_mem_Ioo.mono fun t ht => ?_⟩
      have := hK t ht
      simp only [zeroExponent, hc, pathValue, Bool.cond_false, Function.iterate_zero, id] at this ⊢
      norm_num at this ⊢
      exact this
  p' := zeroExponent
  der i k h1 h2 := by
    cases hc : fnConv (pathFunction i) with
    | true =>
      obtain ⟨K, hK⟩ := theta_fnT_zero_bound (pathFunction_lt i) hc (n := k) (by omega)
      refine ⟨K, eventually_mem_Ioo.mono fun t ht => ?_⟩
      have := hK t ht
      simp only [zeroExponent, hc, Bool.cond_true]
      norm_num at this ⊢
      exact this
    | false =>
      obtain ⟨K, hK⟩ := theta_fnT_edge_bound (pathFunction_lt i) hc k
      refine ⟨K, eventually_mem_Ioo.mono fun t ht => ?_⟩
      have := hK t ht
      simp only [zeroExponent, hc, Bool.cond_false]
      norm_num at this ⊢
      exact this

/-- `16` times the rate at infinity; a constant function has any rate. -/
def infinityExponent (i : Fin 358) : ℤ :=
    bif fnCst (pathFunction i) then 1000000 else fnRate (pathFunction i)

/-- **The functions at infinity**: the limit is zero, for the seven constant functions their value;
it is known for the tadpole, `1 / 16`. -/
noncomputable def sizesAtInfinity : SizesAtInfinity pathValue where
  v i := bif fnCst (pathFunction i) then fnT (pathFunction i) 0 else 0
  known i := bif fnCst (pathFunction i) then
      (bif Nat.beq (pathFunction i) 433 then some (1 / 16) else none) else some 0
  eq i a h := by
    cases hc : fnCst (pathFunction i) with
    | true =>
      rw [hc, Bool.cond_true] at h
      cases h1 : Nat.beq (pathFunction i) 433 with
      | true =>
        rw [h1, Bool.cond_true, Option.some.injEq] at h
        rw [Bool.cond_true, Nat.eq_of_beq_eq_true h1, fnT_tadpole le_rfl, ← h]
        norm_num
      | false => rw [h1] at h; exact absurd h (by simp)
    | false =>
      rw [hc, Bool.cond_false, Option.some.injEq] at h
      rw [Bool.cond_false, ← h, Rat.cast_zero]
  q := infinityExponent
  pos i h := by
    cases hc : fnCst (pathFunction i) with
    | true => simp [infinityExponent, hc]
    | false => exact absurd (by rw [hc]; rfl) h
  val i := by
    cases hc : fnCst (pathFunction i) with
    | true =>
      refine ⟨0, (eventually_ge_atTop 0).mono fun t ht => ?_⟩
      rw [Bool.cond_true, pathValue, fnT_const hc ht, sub_self, abs_zero, zero_mul]
    | false =>
      obtain ⟨K, hK⟩ := fnT_far_bound (pathFunction_lt i) hc 0
      refine ⟨K, (eventually_gt_atTop 8).mono fun t ht => ?_⟩
      have := hK t ht
      simp only [infinityExponent, hc, pathValue, Bool.cond_false, Function.iterate_zero, id,
          sub_zero, neg_div] at this ⊢
      exact this
  q' := infinityExponent
  der i k h1 h2 := by
    cases hc : fnCst (pathFunction i) with
    | true =>
      refine ⟨0, (eventually_gt_atTop 0).mono fun t ht => ?_⟩
      have := theta_fnT_const hc (n := k) (by omega) ht
      change |theta^[k] (fnT (pathFunction i)) t| ≤ _
      rw [this, abs_zero, zero_mul]
    | false =>
      obtain ⟨K, hK⟩ := fnT_far_bound (pathFunction_lt i) hc k
      refine ⟨K, (eventually_gt_atTop 8).mono fun t ht => ?_⟩
      have := hK t ht
      simp only [infinityExponent, hc, Bool.cond_false, neg_div] at this ⊢
      exact this

end QED.FourLoop.GroupV.SetThree
