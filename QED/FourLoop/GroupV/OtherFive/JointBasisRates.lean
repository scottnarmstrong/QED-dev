/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointBasis
public import QED.FourLoop.GroupV.OtherFive.JointEnds
public import QED.FourLoop.GroupV.OtherFive.EndBounds

/-!
# The rates of the concrete functions and the 283 shell limits

The pointwise identification is only used on the positive axis and
at convergent points of the shell. No value at a divergent point has
to agree with an arbitrary choice of a limit.
-/

open Filter Topology
open QED.FourLoop.Ends (theta)
open QED.FourLoop.SetThree.Num (toFour)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive.Basis

/-- The generated function is the path value on the open half-line. -/
theorem value_pos (i : Fin 857) {t : ℝ} (ht : 0 < t) :
    model.value t i = OtherFive.fnT i t := by
  obtain ⟨_, h⟩ := OtherFive.tendsto_fn i.isLt ht
  exact value_of_limit i ht.le h

/-- The Euler derivatives also agree there, to every order. -/
theorem theta_pos (i : Fin 857) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    theta^[k] (fun t => model.value t i) t = theta^[k] (OtherFive.fnT i) t :=
  theta_congr (fun _ ht => value_pos i ht) k ht

/-- The value at zero is only identified for a convergent function. -/
theorem value_zero (i : Fin 857) (hi : OtherFive.fnConv i = true) :
    model.value 0 i = OtherFive.fnT i 0 := by
  obtain ⟨L, h⟩ := OtherFive.tendsto_shell i.isLt hi
  exact value_of_limit i (L := L) le_rfl (by rw [sub_zero]; exact h)

/-- The full complex limit, before taking a real part. -/
theorem onShell (i : Fin 857) (hi : OtherFive.fnConv i = true) : model.OnShell i := by
  obtain ⟨L, h⟩ := OtherFive.tendsto_shell i.isLt hi
  exact ⟨_, normalized i le_rfl h⟩

/-- Every shell value needed in the Laurent identity is available. -/
theorem shell : Shell model id :=
  fun k hk => onShell (shellSlot k) (final_converges ⟨k, Finset.mem_range.1 hk⟩)

/-- Sixteenths of the exponent at zero, after the possible constant. -/
def p (i : Fin 857) : ℤ := bif OtherFive.fnConv i then 4 else -1

/-- The function is either convergent with rate one quarter or has the edge estimate. -/
theorem zero (i : Fin 857) :
    ZeroRate (fun t => model.value t i) (OtherFive.fnConv i) (p i) := by
  cases hc : OtherFive.fnConv i with
  | true =>
    refine ⟨fun _ => by simp [p, hc], ?_, fun k hk => ?_⟩
    · obtain ⟨K, h⟩ := OtherFive.fnT_zero_bound i.isLt hc
      refine ⟨K, fun t ht => ?_⟩
      rw [ite_eq_left rfl, value_pos i ht.1, value_zero i hc, p, hc]
      have h1 := h t ht
      norm_num at h1 ⊢
      exact h1
    · obtain ⟨K, h⟩ := OtherFive.theta_fnT_zero_bound i.isLt hc hk
      refine ⟨K, fun t ht => ?_⟩
      rw [theta_pos i k ht.1, p, hc]
      have h1 := h t ht
      norm_num at h1 ⊢
      exact h1
  | false =>
    have h (k : ℕ) : ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        |theta^[k] (fun t => model.value t i) t| ≤ C * t ^ ((p i : ℝ) / 16) := by
      obtain ⟨K, hK⟩ := OtherFive.theta_fnT_edge_bound i.isLt hc k
      refine ⟨K, fun t ht => ?_⟩
      rw [theta_pos i k ht.1, p, hc]
      have h1 := hK t ht
      norm_num at h1 ⊢
      exact h1
    exact ⟨by simp, by simpa using h 0, fun k _ => h k⟩

/-- Sixteenths of the exponent at infinity. A constant permits any positive rate. -/
def q (i : Fin 857) : ℤ := bif OtherFive.fnCst i then 1000000 else OtherFive.fnRate i

/-- Only the constant functions contribute an additive constant in the estimate. -/
noncomputable def constant (i : Fin 857) : ℝ :=
  bif OtherFive.fnCst i then OtherFive.fnT i 0 else 0

/-- At index zero the product of the four tadpoles has value one sixteenth.
The five other constants can use interval enclosures if their weights are nonzero. -/
def known (i : Fin 857) : Option ℚ :=
  bif OtherFive.fnCst i then bif Nat.beq i 0 then some (1 / 16) else none else some 0

/-- The constant test and all derivative estimates at infinity. -/
theorem infinity (i : Fin 857) :
    InfinityRate (fun t => model.value t i) (constant i) (known i) (q i) := by
  cases hc : OtherFive.fnCst i with
  | true =>
    refine infinityRate_const (fun t ht => ?_) ?_ ?_
    · rw [value_pos i ht, constant, hc, Bool.cond_true, OtherFive.fnT_const hc ht.le]
    · intro r hr
      rw [known, hc, Bool.cond_true] at hr
      cases hz : Nat.beq i 0 with
      | true =>
        rw [hz, Bool.cond_true, Option.some.injEq] at hr
        rw [constant, hc, Bool.cond_true, Nat.eq_of_beq_eq_true hz,
          OtherFive.fnT_tadpole le_rfl, ← hr]
        norm_num
      | false => rw [hz] at hr; simp at hr
    · simp [q, hc]
  | false =>
    have h (k : ℕ) : ∃ C, ∀ t : ℝ, 8 < t →
        |theta^[k] (fun t => model.value t i) t| ≤ C * t ^ (-((q i : ℝ) / 16)) := by
      obtain ⟨K, hK⟩ := OtherFive.fnT_far_bound i.isLt hc k
      refine ⟨K, fun t ht => ?_⟩
      rw [theta_pos i k (by linarith), q, hc, Bool.cond_false, ← neg_div]
      exact hK t ht
    rw [constant, known, hc, Bool.cond_false, Bool.cond_false]
    exact ⟨by simp, by simp, by simpa using h 0, fun k _ => h k⟩

/-- The five places for which the weight at infinity decides whether an interval is needed. -/
theorem unknown_iff : ∀ i : Fin 857, known i = none ↔ i.val ∈ [1, 11, 67, 68, 134] := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive.Basis
