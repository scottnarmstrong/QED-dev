/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRChk
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fan of the orderings of `N + 2` items

The items are `N` parameters of lines, `1 / y ^ 2` and `1`, where `y` is one more variable. A set of
items is coded by the binary digits of a natural number, and `Fan.bv N` is its ray in the `N + 1`
variables. An ordering of the items gives `N + 1` sets, its proper initial segments.

* `Fan.cover`: every point with positive coordinates is a combination, with nonnegative
  coefficients, of the rays of one ordering.
* `Fan.chain`: the sets of an ordering are proper, not empty and nested.
* `Fan.SetsOK`: the finite conditions on a table and its rays that give a majorant.
-/

@[expose] public section

open Finset QED.ThreeLoopE.ThmR

namespace QED.FourLoop.QuenchedLoop.Electron

/-- `1` if `i` is in the set coded by `b`. The parameters of the lines are the first items, then
come `1 / y ^ 2` and `1`. -/
def bit (b i : ℕ) : ℤ := if b.testBit i then 1 else 0

/-- One of the two sets contains the other. -/
def Nested (b c : ℕ) : Prop := Nat.land b c = b ∨ Nat.land b c = c

namespace Fan

variable {N : ℕ}

/-- The ray of the set `b` in the `N` parameters and `y`. -/
def bv (N b : ℕ) : List ℤ :=
  (List.range N).map (fun i => 2 * (bit b i - bit b (N + 1))) ++ [bit b (N + 1) - bit b N]

/-- The set of the first `k + 1` items in the ordering `σ`. -/
def chainSet (σ : Equiv.Perm (Fin (N + 2))) (k : Fin (N + 1)) : ℕ :=
  ∑ j : Fin (N + 2), if j ≤ k.castSucc then 2 ^ (σ j : ℕ) else 0

/-- The support of a monomial in the first `N` variables. -/
def supp (N : ℕ) (m : List ℕ) : ℕ := (m.take N).foldr (fun a s => 2 * s + a) 0

/-- Exponents at most one, one common power of `y`, and the exchange axiom for the supports. -/
def exch (N : ℕ) (p : Poly) : Bool :=
  let l := p.map fun m => supp N m.1
  (p.all fun m => (m.1.take N).all (· ≤ 1)) &&
    (p.all fun m => m.1.getD N 0 == ((p.headD ([], 0)).1.getD N 0)) &&
    l.all fun a => l.all fun b => (List.range N).all fun i => !(a.testBit i && !b.testBit i) ||
      (List.range N).any fun j => b.testBit j && !a.testBit j && l.contains (a - 2 ^ i + 2 ^ j)

/-- **The conditions on a table `S` and its rays `R b`** for `N` parameters of lines, the radius
`p / q` in `d` and the margin `a / b₀`. Each of them is a finite computation.
* `wf`: sizes, positive coefficients and ranges.
* `poly`: every polynomial has the exchange property.
* `ray`: on every ray the stated orders are lower bounds for the orders of the monomials and each is
  attained (no mask is `0`), the leading terms cancel, and the margin is right.
* `cls`: the classes of a ray are a partition of the terms that are not flat.
* `sign`: a piece of an exponent does not change its sign between nested sets.
* `group`: the terms of a class agree on every nested set. -/
structure SetsOK (N p q a b₀ : ℕ) (S : Data) (R : ℕ → Ray) : Prop where
  wf : S.wfOK (N + 1) = true
  poly : ∀ p ∈ S.P, p ≠ [] ∧ (∀ m ∈ p, m.1.length = N + 1) ∧ exch N p = true
  ray : ∀ b, 0 < b → b + 1 < 2 ^ (N + 2) → (R b).v = bv N b ∧ S.rayF (R b) = true ∧
    S.rayV (R b) = true ∧ S.margOK p q a b₀ (R b) = true ∧ 0 ∉ (R b).ms
  cls : ∀ b, 0 < b → b + 1 < 2 ^ (N + 2) →
    (R b).cls.flatten.Perm ((List.range S.terms.length).filter fun i => !(R b).flat (S.tm i))
  sign : ∀ b c, 0 < b → b + 1 < 2 ^ (N + 2) → 0 < c → c + 1 < 2 ^ (N + 2) → Nested b c →
    ∀ X ∈ S.terms, ∀ e ∈ X.ex, 0 ≤ (R b).pc e * (R c).pc e
  group : ∀ b c, 0 < b → b + 1 < 2 ^ (N + 2) → 0 < c → c + 1 < 2 ^ (N + 2) → Nested b c →
    ∀ g ∈ (R b).cls, ∀ i ∈ g, ∀ j ∈ g, (R c).flat (S.tm i) = (R c).flat (S.tm j) ∧
      (R c).oP.getD (S.tm i).u 0 = (R c).oP.getD (S.tm j).u 0

/-! ### The digits of a set of an ordering -/

/-- The digits of a sum of different powers of two. -/
theorem testBit_sum (s : Finset ℕ) (i : ℕ) : (∑ j ∈ s, 2 ^ j).testBit i = true ↔ i ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]

theorem chainSet_eq (σ : Equiv.Perm (Fin (N + 2))) (k : Fin (N + 1)) : chainSet σ k =
    ∑ i ∈ (univ.filter fun j => j ≤ k.castSucc).map (σ.toEmbedding.trans Fin.valEmbedding),
      2 ^ i := by
  rw [chainSet, sum_map, sum_filter]
  rfl

theorem testBit_chain (σ : Equiv.Perm (Fin (N + 2))) (k : Fin (N + 1)) (i : Fin (N + 2)) :
    (chainSet σ k).testBit i = true ↔ σ.symm i ≤ k.castSucc := by
  rw [chainSet_eq, testBit_sum]
  simp only [mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, h⟩
    have e : σ j = i := Fin.ext h
    rwa [← e, Equiv.symm_apply_apply]
  · exact fun h => ⟨_, h, congrArg Fin.val (σ.apply_symm_apply i)⟩

theorem testBit_chain_large (σ : Equiv.Perm (Fin (N + 2))) (k : Fin (N + 1)) {i : ℕ}
    (hi : N + 2 ≤ i) : (chainSet σ k).testBit i = false := by
  rw [← Bool.not_eq_true, chainSet_eq, testBit_sum]
  simp only [mem_map, mem_filter, mem_univ, true_and, not_exists, not_and]
  intro j _ h
  have : (σ j : ℕ) = i := h
  have := (σ j).isLt
  lia

theorem testBit_chain_mono (σ : Equiv.Perm (Fin (N + 2))) {k l : Fin (N + 1)} (h : k ≤ l) (i : ℕ)
    (hi : (chainSet σ k).testBit i = true) : (chainSet σ l).testBit i = true := by
  by_cases h10 : i < N + 2
  · exact (testBit_chain σ l ⟨i, h10⟩).2 (((testBit_chain σ k ⟨i, h10⟩).1 hi).trans
      (Fin.castSucc_le_castSucc_iff.2 h))
  · rw [testBit_chain_large σ k (not_lt.1 h10)] at hi
    exact absurd hi Bool.false_ne_true

theorem bit_chain (σ : Equiv.Perm (Fin (N + 2))) (k : Fin (N + 1)) (i : Fin (N + 2)) :
    ((bit (chainSet σ k) i : ℤ) : ℝ) = if σ.symm i ≤ k.castSucc then 1 else 0 := by
  simp only [bit, testBit_chain]
  split <;> simp

/-! ### The sets of an ordering -/

theorem land_chain (σ : Equiv.Perm (Fin (N + 2))) {j k : Fin (N + 1)} (h : j ≤ k) :
    Nat.land (chainSet σ j) (chainSet σ k) = chainSet σ j := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  change (chainSet σ j &&& chainSet σ k).testBit i = _
  rw [Nat.testBit_land]
  by_cases h1 : (chainSet σ j).testBit i = true
  · rw [h1, testBit_chain_mono σ h i h1]; rfl
  · rw [Bool.eq_false_iff.2 h1]; rfl

theorem sum_two_pow (n : ℕ) : ∑ i : Fin n, 2 ^ (i : ℕ) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    lia

/-- **The sets of an ordering are proper, not empty and nested.** -/
theorem chain (σ : Equiv.Perm (Fin (N + 2))) (j k : Fin (N + 1)) : 0 < chainSet σ j ∧
    chainSet σ j + 1 < 2 ^ (N + 2) ∧ Nested (chainSet σ j) (chainSet σ k) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun h => ?_
    have := (testBit_chain σ j (σ 0)).2 (by simp)
    simp [h] at this
  · have h : chainSet σ j < ∑ i : Fin (N + 2), 2 ^ (σ i : ℕ) := by
      rw [chainSet]
      refine sum_lt_sum (fun i _ => by split <;> simp) ⟨Fin.last _, mem_univ _, ?_⟩
      rw [ite_eq_right (not_le.2 (Fin.castSucc_lt_last j))]
      positivity
    rw [Equiv.sum_comp σ fun i : Fin (N + 2) => 2 ^ (i : ℕ)] at h
    have := sum_two_pow (N + 2)
    lia
  · rcases le_total j k with h | h
    · exact .inl (land_chain σ h)
    · refine .inr ?_
      have e : Nat.land (chainSet σ j) (chainSet σ k) = Nat.land (chainSet σ k) (chainSet σ j) :=
        Nat.land_comm _ _
      rw [e, land_chain σ h]

/-! ### The coordinates in the fan -/

theorem length_bv (N b : ℕ) : (bv N b).length = N + 1 := by simp [bv]

theorem bv_lt (b : ℕ) {i : ℕ} (hi : i < N) :
    (bv N b).getD i 0 = 2 * (bit b i - bit b (N + 1)) := by
  simp [bv, List.getD, List.getElem?_append, hi]

theorem bv_last (N b : ℕ) : (bv N b).getD N 0 = bit b (N + 1) - bit b N := by
  simp [bv, List.getD]

theorem telescope : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ) (p : Fin (n + 1)),
    ∑ k : Fin n, (f k.castSucc - f k.succ) * (if p ≤ k.castSucc then 1 else 0) =
      f p - f (Fin.last n) := by
  intro n
  induction n with
  | zero => intro f p; obtain rfl : p = Fin.last 0 := Fin.ext (by have := p.isLt; lia); simp
  | succ n ih =>
    intro f p
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun p => ?_) p
    · rw [sum_eq_zero fun k _ => by
        rw [ite_eq_right (not_le.2 (Fin.castSucc_lt_last _)), mul_zero],
        ite_eq_right (not_le.2 (Fin.castSucc_lt_last _))]
      simp
    · have := ih (fun i => f i.castSucc) p
      simp only [Fin.castSucc_le_castSucc_iff, ← Fin.succ_castSucc] at this ⊢
      rw [this, ite_eq_left (Fin.le_last p), Fin.succ_last]
      ring

/-- **The fan covers all parameters.** -/
theorem cover (α : Fin (N + 1) → ℝ) : ∃ (σ : Equiv.Perm (Fin (N + 2))) (s : Fin (N + 1) → ℝ),
    (∀ j, 0 ≤ s j) ∧
      ∀ i : Fin (N + 1), -Real.log (α i) =
        ∑ j, s j * (((bv N (chainSet σ j)).getD i 0 : ℤ) : ℝ) := by
  let w : Fin (N + 2) → ℝ := Fin.snoc (α := fun _ => ℝ)
    (Fin.snoc (α := fun _ => ℝ) (fun i : Fin N => -Real.log (α i.castSucc))
      (2 * Real.log (α (Fin.last N)))) 0
  let σ : Equiv.Perm (Fin (N + 2)) := Tuple.sort fun i => -w i
  have hσ : Monotone ((fun i => -w i) ∘ σ) := Tuple.monotone_sort _
  let s : Fin (N + 1) → ℝ := fun k => (w (σ k.castSucc) - w (σ k.succ)) / 2
  have key (i : Fin (N + 2)) : ∑ k, s k * ((bit (chainSet σ k) i : ℤ) : ℝ) =
      (w i - w (σ (Fin.last _))) / 2 := by
    have := telescope _ (fun j => w (σ j)) (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [← this, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [bit_chain]
    ring
  have h9 : w (Fin.last _) = 0 := Fin.snoc_last _ _
  have k9 := key (Fin.last _)
  rw [h9] at k9
  refine ⟨σ, s, fun k => ?_, fun i => ?_⟩
  · have := hσ (Fin.castSucc_lt_succ (i := k)).le
    simp only [Function.comp_apply] at this
    simp only [s]
    linarith
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · have h8 : w (Fin.last N).castSucc = 2 * Real.log (α (Fin.last N)) := by
        simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
      have k8 := key (Fin.last N).castSucc
      rw [h8] at k8
      have e (k : Fin (N + 1)) :
          s k * (((bv N (chainSet σ k)).getD ((Fin.last N : Fin (N + 1)) : ℕ) 0 : ℤ) : ℝ) =
          s k * ((bit (chainSet σ k) (Fin.last (N + 1) : Fin (N + 2)) : ℤ) : ℝ) -
            s k * ((bit (chainSet σ k) ((Fin.last N).castSucc : Fin (N + 2)) : ℤ) : ℝ) := by
        simp only [Fin.val_last, Fin.val_castSucc, bv_last]
        push_cast
        ring
      simp only [e]
      rw [sum_sub_distrib, k9, k8]
      ring
    · have hi : w i.castSucc.castSucc = -Real.log (α i.castSucc) := by
        simp only [w, Fin.snoc_castSucc]
      have ki := key i.castSucc.castSucc
      rw [hi] at ki
      have e (k : Fin (N + 1)) :
          s k * (((bv N (chainSet σ k)).getD ((i.castSucc : Fin (N + 1)) : ℕ) 0 : ℤ) : ℝ) =
          2 * (s k * ((bit (chainSet σ k) (i.castSucc.castSucc : Fin (N + 2)) : ℤ) : ℝ)) -
            2 * (s k * ((bit (chainSet σ k) (Fin.last (N + 1) : Fin (N + 2)) : ℤ) : ℝ)) := by
        simp only [Fin.val_last, Fin.val_castSucc, bv_lt _ i.isLt]
        push_cast
        ring
      simp only [e]
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, k9, ki]
      ring

end Fan

end QED.FourLoop.QuenchedLoop.Electron
