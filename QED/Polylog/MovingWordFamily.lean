/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordScale
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Fibration of words in moving letters

The words computed by `MwordTable.fib` have the same derivative and the same regularized limit at
the base point as the regularized value at infinity of the word in moving letters. This gives
`MwordFamily.expand_eq`: a sum of products of such values is equal to the sum computed by
`MwordTable.expand`, where all dependence on the parameter is in words with fixed kernels.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Polynomial
open QED.Polylog.HPL QED.ThreeLoopE

namespace QED.Polylog.MwordFamily

open MwordTable MwordSum

variable {T : MwordTable} {B s : ℝ} {c c' K : ℕ → ℝ → ℝ} {Λ : ℕ → ℝ} {y : ℝ}

/-- Logarithmic derivative of the difference of two letters. -/
noncomputable def gapValue (T : MwordTable) (K : ℕ → ℝ → ℝ) (i j : ℕ) (y : ℝ) : ℝ :=
  ((T.gap i j).map fun k => (k.2 : ℝ) * K k.1 y).sum

theorem gapValue_self (i : ℕ) (y : ℝ) : gapValue T K i i y = 0 := by
  simp [gapValue, MwordTable.gap]

theorem gapValue_symm (i j : ℕ) (y : ℝ) : gapValue T K i j y = gapValue T K j i y := by
  have h1 (L : List (ℕ × ℕ × List (ℕ × ℤ))) : findGap i j L = findGap j i L := by
    induction L with
    | nil => rfl
    | cons p L ih => rw [findGap, findGap, ih, Bool.or_comm]
  have h2 : Nat.beq i j = Nat.beq j i := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq, eq_comm]
  rw [gapValue, gapValue, MwordTable.gap, MwordTable.gap, h1, h2]

theorem okWord_iff {w : List ℕ} : okWord T w = true ↔
    w.Pairwise fun a b => a = b ∨ (findGap a b T.gaps).isSome = true := by
  induction w with
  | nil => simp [okWord]
  | cons a w ih => simp [okWord, ih, List.pairwise_cons, List.all_eq_true]

theorem gapValue_mul_of (hg : ∀ p ∈ T.gaps, (p.2.2.map fun k => (k.2 : ℝ) * K k.1 y).sum *
    (c p.1 y - c p.2.1 y) = c' p.1 y - c' p.2.1 y) {i j : ℕ}
    (hij : i = j ∨ (findGap i j T.gaps).isSome = true) :
    gapValue T K i j y * (c i y - c j y) = c' i y - c' j y := by
  by_cases e : i = j
  · subst e; simp
  · have hb : Nat.beq i j = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq]; exact e
    have hs := hij.resolve_left e
    rw [gapValue, MwordTable.gap, hb, Bool.cond_false]
    generalize T.gaps = L at hs hg
    induction L with
    | nil => simp [findGap] at hs
    | cons p L ih =>
      rw [findGap] at hs ⊢
      cases hp : (Nat.beq p.1 i && Nat.beq p.2.1 j) || (Nat.beq p.1 j && Nat.beq p.2.1 i) with
      | false =>
        rw [hp] at hs
        exact ih hs fun q hq => hg q (List.mem_cons_of_mem _ hq)
      | true =>
        have h1 := hg p List.mem_cons_self
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hp
        rw [Bool.cond_true, Option.getD_some]
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · linarith

theorem gapValue_mul (h : MwordFamily T B s c c' K Λ) (hy : y ∈ Ioo 0 B) {i j : ℕ}
    (hij : i = j ∨ (findGap i j T.gaps).isSome = true) :
    gapValue T K i j y * (c i y - c j y) = c' i y - c' j y :=
  gapValue_mul_of (fun p hp => h.gap p hp y hy) hij

theorem gapValue_continuousOn (h : MwordFamily T B s c c' K Λ) (i j : ℕ) :
    ContinuousOn (gapValue T K i j) (Ioo 0 B) := by
  unfold gapValue
  generalize T.gap i j = L
  induction L with
  | nil => simpa using continuousOn_const
  | cons k L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuousOn_const.mul (h.good k.1).cont).add ih

/-- Values of the deletions, as a function of the current variable. -/
theorem deletions_hasDerivAt (h : MwordFamily T B s c c' K Λ) (hy : y ∈ Ioo 0 B)
    (F : List ℕ → MwordSum) (w : List ℕ) :
    HasDerivAt (fun y => (deletions T F none [] w).value s Λ fun w => mwordK K 0 w y)
      (mwordVar (fun i j => gapValue T K i j y) 0
        (fun u => (F u).value s Λ fun w => mwordK K 0 w y) w) y := by
  have push (k : ℕ) (m : ℤ) (S : MwordSum) :
      HasDerivAt (fun y => (S.push k m).value s Λ fun w => mwordK K 0 w y)
        (m * K k y * S.value s Λ fun w => mwordK K 0 w y) y := by
    induction S with
    | nil => simpa [MwordSum.push] using hasDerivAt_const y (0 : ℝ)
    | cons p S ih =>
      have h1 := ((mwordK_hasDerivAt (w := p.1.headD []) (a := k) (fun a _ => h.good a)
        hy).mul_const (p.1.tail.map fun w => mwordInf (w.map Λ)).prod).const_mul (m * poly s p.2)
      refine ((h1.add ih).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp only [MwordSum.push, List.map_cons, value_cons, poly_map_mul, keyValue,
          List.headD_cons, List.tail_cons, Pi.add_apply]
      · rw [value_cons, keyValue]; ring
  have gap (m : ℤ) (S : MwordSum) (L : List (ℕ × ℤ)) :
      HasDerivAt (fun y => (gapTerms m S L).value s Λ fun w => mwordK K 0 w y)
        (m * (L.map fun k => (k.2 : ℝ) * K k.1 y).sum *
          S.value s Λ fun w => mwordK K 0 w y) y := by
    induction L with
    | nil => simpa [gapTerms] using hasDerivAt_const y (0 : ℝ)
    | cons k L ih =>
      refine (((push k.1 (m * k.2) S).add ih).congr_of_eventuallyEq
        (Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp only [gapTerms, value_append, Pi.add_apply]
      · simp only [List.map_cons, List.sum_cons]; push_cast; ring
  have some (b : ℕ) (u w : List ℕ) :
      HasDerivAt (fun y => (deletions T F (some b) u w).value s Λ fun w => mwordK K 0 w y)
        (mwordGapSum (fun i j => gapValue T K i j y) 0 b
          (fun v => (F (u.reverse ++ v)).value s Λ fun w => mwordK K 0 w y) w) y := by
    induction w generalizing b u with
    | nil => simpa [deletions, mwordGapSum] using hasDerivAt_const y (0 : ℝ)
    | cons a w ih =>
      refine ((((gap 1 (F (u.reverse ++ w)) (T.gap b a)).add
        (gap (-1) (F (u.reverse ++ w)) (T.gap a (w.headD 0)))).add
          (ih a (a :: u))).congr_of_eventuallyEq
            (Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp only [deletions, forceSum_eq, value_append, Pi.add_apply]
      · simp only [mwordGapSum, gapValue, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        push_cast; ring
  cases w with
  | nil => simpa [deletions, mwordVar] using hasDerivAt_const y (0 : ℝ)
  | cons a w =>
    refine (((gap (-1) (F w) (T.gap a (w.headD 0))).add
      (some a [a] w)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
    · simp only [deletions, forceSum_eq, value_append, Pi.add_apply, List.nil_append,
        List.reverse_nil]
    · simp only [mwordVar, gapValue, List.reverse_singleton, List.singleton_append]
      push_cast; ring

/-- The deletions vanish at the base point. -/
theorem deletions_zero (F : List ℕ → MwordSum) (p : Option ℕ) (u w : List ℕ) :
    (deletions T F p u w).value s Λ (fun w => if w = [] then 1 else 0) = 0 := by
  have gap (m : ℤ) (S : MwordSum) (L : List (ℕ × ℤ)) :
      (gapTerms m S L).value s Λ (fun w => if w = [] then 1 else 0) = 0 := by
    induction L with
    | nil => simp [gapTerms]
    | cons k L ih =>
      rw [gapTerms, value_append, ih, add_zero]
      clear ih
      induction S with
      | nil => simp [MwordSum.push]
      | cons q S ih' =>
        rw [MwordSum.push, List.map_cons, value_cons]
        simpa [keyValue, MwordSum.push] using ih'
  induction w generalizing p u with
  | nil => simp [deletions]
  | cons a w ih => cases p <;> simp [deletions, forceSum_eq, value_append, gap, ih]

/-- Limit at the base point of a sum of words in the current variable. -/
theorem value_reg (h : MwordFamily T B s c c' K Λ) (hB : 0 < B) (S : MwordSum) :
    MwordReg (𝓝[>] 0) (fun y => S.value s Λ fun w => mwordK K 0 w y)
      (S.value s Λ fun w => if w = [] then 1 else 0) := by
  refine mwordReg_sum S (F := fun p y => poly s p.2 * keyValue Λ (fun w => mwordK K 0 w y) p.1)
    (A := fun p => poly s p.2 * keyValue Λ (fun w => if w = [] then 1 else 0) p.1) fun p _ => ?_
  exact ((mwordK_reg_zero hB fun a _ => h.good a).mul (mwordReg_const _ _)).const_mul _

/-- **Fibration of one word.** -/
theorem fib_eq (h : MwordFamily T B s c c' K Λ) (hB : 0 < B) (hT : T.ok = true) (n : ℕ) :
    ∀ w : List ℕ, w.length ≤ n → (∀ i ∈ w, i < T.lead.length) →
      okWord T (w ++ [0]) = true → ∀ y ∈ Ioo 0 B,
        mwordInf (w.map (c · y)) = (fib T n w).value s Λ fun w => mwordK K 0 w y := by
  have nil (y : ℝ) (hy : y ∈ Ioo 0 B) :
      mwordInf (([] : List ℕ).map (c · y)) = one.value s Λ fun w => mwordK K 0 w y := by
    rw [one_value s Λ (mwordK_mult h.good hy)]
    simp
  induction n with
  | zero =>
    intro w hw _ _ y hy
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]
    exact nil y hy
  | succ n ih =>
    intro w hw hl hok
    cases w with
    | nil => exact nil
    | cons a w =>
      set v := a :: w with hv
      have hpair := okWord_iff.1 hok
      simp only [ok, Bool.and_eq_true] at hT
      have hscale (i : ℕ) (hi : i ∈ v) :
          i = 0 ∨ (0 < i ∧ i < T.lead.length) ∧ (T.leadOf i).1 ∈ T.scales := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · exact Or.inl h0
        · refine Or.inr ⟨⟨h0, hl i hi⟩, ?_⟩
          have h1 : T.leadOf i ∈ T.lead.tail := by
            obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
            have h2 := hl _ hi
            have h3 : T.leadOf (i + 1) = T.lead.tail[i]'(by simp; omega) := by
              simp [leadOf, List.getElem?_eq_getElem h2]
            rw [Nat.succ_eq_add_one, h3]
            exact List.getElem_mem _
          simpa using List.all_eq_true.1 hT.1.1.2 _ h1
      have hlim {Y : List ℕ → ℝ} (hY : Mult Y) := h.limit_reg hB
        (by simp only [ok, Bool.and_eq_true]; exact hT) hY (of_decide_eq_true hT.1.2) hscale
      set A := (limit T T.scales v).value s Λ fun w => if w = [] then 1 else 0
      have hdel := h.value_reg hB (deletions T (fib T n) none [] v)
      rw [deletions_zero] at hdel
      have hg0 := (mwordReg_const (𝓝[>] 0) A).add hdel
      rw [add_zero] at hg0
      have hd (i : ℕ) (hi : i ∈ 0 :: v) (y : ℝ) (hy : y ∈ Ioo 0 B) :
          HasDerivAt (c i) (c' i y) y := by
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [h.zero', show c 0 = fun _ => 0 from funext h.zero]
          exact hasDerivAt_const y 0
        · exact h.deriv i h0 (hl i ((List.mem_cons.1 hi).resolve_left h0.ne')) y hy
      have key := mword_eq_of_deriv (B := B)
        (f := fun y => mwordInf (v.map (c · y)))
        (g := fun y => A + (deletions T (fib T n) none [] v).value s Λ fun w => mwordK K 0 w y)
        (d := fun y => mwordVar (fun i j => gapValue T K i j y) 0
          (fun u => mwordInf (u.map (c · y))) v) (fun y hy => ?_) (fun y hy => ?_)
        (hlim mword_mult_zero) hg0
      · intro y hy
        refine (key hy).trans ?_
        rw [fib, collect_value, value_append]
        exact congrArg (· + _) ((hlim mword_mult_zero).unique_zero
          (hlim (mwordK_mult h.good hy)))
      · refine mwordInf_hasDerivAt (g := gapValue T K) isOpen_Ioo (fun y _ => h.zero y)
          (fun i hi h0 => h.pos i (Nat.pos_of_ne_zero h0) (hl i hi)) hd (fun i hi => ?_)
          (fun i _ j _ => h.gapValue_continuousOn i j) gapValue_symm (gapValue_self 0)
          (fun y hy => (hpair.imp fun hij => h.gapValue_mul hy hij).isChain) hy
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [show c' 0 = fun _ => 0 from funext h.zero']
          exact continuousOn_const
        · exact h.cont i h0 (hl i ((List.mem_cons.1 hi).resolve_left h0.ne'))
      · refine ((h.deletions_hasDerivAt hy (fib T n) v).const_add A).congr_deriv ?_
        refine mwordVar_congr _ 0 fun u hu hlen => (ih u (by omega)
          (fun i hi => hl i (hu.subset hi)) ?_ y hy).symm
        exact okWord_iff.2 (hpair.sublist (hu.append_right [0]))

/-- **Main theorem.** A sum of products of words in moving letters at infinity and words in the
current variable equals the formal sum computed from the table. The hypothesis on `F` and `G` is
closed by `decide +kernel`. -/
theorem expand_eq (h : MwordFamily T B s c c' K Λ) (hB : 0 < B) (hT : T.ok = true)
    {F : MwordTable.Input} {G : MwordSum}
    (hF : (T.okInput F && MwordSum.equal (T.expand F) G) = true) (hy : y ∈ Ioo 0 B) :
    MwordTable.inputValue s c K F y = G.value s Λ fun w => mwordK K 0 w y := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hF
  have hY := mwordK_mult h.good hy
  rw [← value_eq_of_equal h2, expand, collect_value]
  have hterm (q : List ℤ × List (List ℕ) × List ℕ) (hq : ∀ w ∈ q.2.1,
      (∀ i ∈ w, i < T.lead.length) ∧ okWord T (w ++ [0]) = true) :
      (expandTerm T q).value s Λ (fun w => mwordK K 0 w y) = poly s q.1 *
        ((q.2.1.map fun w => mwordInf (w.map (c · y))).prod * mwordK K 0 q.2.2 y) := by
    obtain ⟨a, L, v⟩ := q
    rw [expandTerm]
    induction L with
    | nil => simp [keyValue]
    | cons w L ih =>
      have h3 := hq w List.mem_cons_self
      simp only [List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
      rw [mul_value s Λ hY, ih fun w hw => hq w (List.mem_cons_of_mem _ hw),
        ← h.fib_eq hB hT _ w le_rfl h3.1 h3.2 y hy]
      ring
  rw [okInput, List.all_eq_true] at h1
  clear hF h2
  induction F with
  | nil => simp [inputValue]
  | cons q F ih =>
    rw [List.flatMap_cons, value_append, ← ih fun q hq => h1 q (List.mem_cons_of_mem _ hq),
      hterm q fun w hw => ?_]
    · simp [inputValue]
    · have h3 := List.all_eq_true.1 (h1 q List.mem_cons_self) w hw
      rw [Bool.and_eq_true, List.all_eq_true] at h3
      exact ⟨fun i hi => by simpa using h3.1 i hi, h3.2⟩

end QED.Polylog.MwordFamily

end
