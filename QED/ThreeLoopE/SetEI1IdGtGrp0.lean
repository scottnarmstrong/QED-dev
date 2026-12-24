/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Group

/-!
# A sum of words with a pair outside the table, for positive letters

`familyGroup` is `RatSys.group` for a family of moving letters without a pole: in a sum of words
`[d, x, l]` the pair `(d, l)` need not be in the table, if the word `[d, l]` cancels in the
derivative of the sum.
-/

public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordTable QED.Polylog.MwordFamily
open QED.Polylog.MwordSum

namespace QED.ThreeLoopE

variable {T : MwordTable} {B s : ℝ} {c c' K : ℕ → ℝ → ℝ} {Λ : ℕ → ℝ} {d l : ℕ}

/-- **Fibration of a sum of words `[d, x, l]`** without the pair `(d, l)` in the table. -/
theorem familyGroup (h : MwordFamily T B s c c' K Λ) (hB : 0 < B) (hT : T.ok = true)
    {X : List (ℤ × ℕ)} (hX : MwordSum.equal (skipKer T d l X) [] = true)
    (hW : ∀ p ∈ X, (∀ i ∈ [d, p.2, l], i < T.lead.length) ∧ okWord T [d, p.2, 0] = true ∧
      okWord T [p.2, l, 0] = true ∧ p.2 ≠ d ∧ p.2 ≠ l) {y : ℝ} (hy : y ∈ Ioo 0 B) :
    (X.map fun p => (p.1 : ℝ) * mwordInf ([d, p.2, l].map (c · y))).sum =
      (X.map fun p => (p.1 : ℝ) * (fibSkip T d l [d, p.2, l]).value s Λ fun w =>
        mwordK K 0 w y).sum := by
  set F : List ℕ → MwordSum := fun u => if u = [d, l] then [] else T.fib 2 u with hF
  set A : List ℕ → ℝ := fun w => (limit T T.scales w).value s Λ fun w => if w = [] then 1 else 0
  have hTs := hT
  simp only [ok, Bool.and_eq_true] at hTs
  have hscale {w : List ℕ} (hw : ∀ i ∈ w, i < T.lead.length) (i : ℕ) (hi : i ∈ w) :
      i = 0 ∨ (0 < i ∧ i < T.lead.length) ∧ (T.leadOf i).1 ∈ T.scales := by
    rcases i with - | i
    · exact Or.inl rfl
    · have h2 := hw _ hi
      refine Or.inr ⟨⟨i.succ_pos, h2⟩, ?_⟩
      have h3 : T.leadOf (i + 1) = T.lead.tail[i]'(by simp; omega) := by
        simp [leadOf, List.getElem?_eq_getElem h2]
      simpa using List.all_eq_true.1 hTs.1.1.2 _ (h3 ▸ List.getElem_mem _)
  have hlim {Y : List ℕ → ℝ} (hY : Mult Y) {w : List ℕ} (hw : ∀ i ∈ w, i < T.lead.length) :=
    h.limit_reg hB hT hY (of_decide_eq_true hTs.1.2) (hscale hw)
  have hval (p) (hp : p ∈ X) {t : ℝ} (ht : t ∈ Ioo 0 B) :
      (fibSkip T d l [d, p.2, l]).value s Λ (fun w => mwordK K 0 w t) = A [d, p.2, l] +
        (deletions T F none [] [d, p.2, l]).value s Λ (fun w => mwordK K 0 w t) := by
    rw [fibSkip, collect_value, value_append]
    exact congrArg (· + _) ((hlim (mwordK_mult h.good ht) (hW p hp).1).unique_zero
      (hlim mword_mult_zero (hW p hp).1))
  refine Eq.trans ?_ (congrArg List.sum (List.map_congr_left fun p hp =>
    congrArg ((p.1 : ℝ) * ·) (hval p hp hy))).symm
  have hsub {p} (hp : p ∈ X) {t : ℝ} (ht : t ∈ Ioo 0 B) :
      (F [p.2, l]).value s Λ (fun w => mwordK K 0 w t) = mwordInf ([p.2, l].map (c · t)) ∧
      (F [d, p.2]).value s Λ (fun w => mwordK K 0 w t) = mwordInf ([d, p.2].map (c · t)) ∧
      (F [d, l]).value s Λ (fun w => mwordK K 0 w t) = 0 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hW p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h1
    refine ⟨?_, ?_, by simp [hF]⟩
    · rw [h.fib_eq hB hT 2 [p.2, l] le_rfl (by simpa using h1.2) h3 t ht]
      simp [hF, h4]
    · rw [h.fib_eq hB hT 2 [d, p.2] le_rfl (by simpa using ⟨h1.1, h1.2.1⟩) h2 t ht]
      simp [hF, h5]
  refine mword_eq_of_deriv (B := B) (c := (X.map fun p => (p.1 : ℝ) * A [d, p.2, l]).sum)
    (f := fun y => (X.map fun p => (p.1 : ℝ) * mwordInf ([d, p.2, l].map (c · y))).sum)
    (g := fun y => (X.map fun p => (p.1 : ℝ) * (A [d, p.2, l] +
      (deletions T F none [] [d, p.2, l]).value s Λ (fun w => mwordK K 0 w y))).sum)
    (d := fun y => (X.map fun p => (p.1 : ℝ) *
      mwordVar (fun i j => gapValue T K i j y) 0
        (fun u => (F u).value s Λ (fun w => mwordK K 0 w y)) [d, p.2, l]).sum)
    (fun t ht => ?_) (fun t ht => ?_) ?_ ?_ hy
  · have hd (p) (hp : p ∈ X) : HasDerivAt (fun y => mwordInf ([d, p.2, l].map (c · y)))
        (mwordVar (fun i j => gapValue T K i j t) 0 (fun u => mwordInf (u.map (c · t)))
          [d, p.2, l]) t := by
      obtain ⟨hl, h2, h3, h4, h5⟩ := hW p hp
      have hD (i : ℕ) (hi : i ∈ 0 :: [d, p.2, l]) (y : ℝ) (hy : y ∈ Ioo 0 B) :
          HasDerivAt (c i) (c' i y) y := by
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [h.zero', show c 0 = fun _ => 0 from funext h.zero]
          exact hasDerivAt_const y 0
        · exact h.deriv i h0 (hl i ((List.mem_cons.1 hi).resolve_left h0.ne')) y hy
      refine mwordInf_hasDerivAt (g := gapValue T K) isOpen_Ioo (fun y _ => h.zero y)
        (fun i hi h0 => h.pos i (Nat.pos_of_ne_zero h0) (hl i hi)) hD (fun i hi => ?_)
        (fun i _ j _ => h.gapValue_continuousOn i j) gapValue_symm (gapValue_self 0)
        (fun y hy => ?_) ht
      · rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [show c' 0 = fun _ => 0 from funext h.zero']
          exact continuousOn_const
        · exact h.cont i h0 (hl i ((List.mem_cons.1 hi).resolve_left h0.ne'))
      · have p1 := okWord_iff.1 h2
        have p2 := okWord_iff.1 h3
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at p1 p2
        simpa using ⟨h.gapValue_mul hy p1.1.1, h.gapValue_mul hy p2.1.1,
          by simpa using h.gapValue_mul hy p2.2.1⟩
    refine (list_hasDerivAt X fun p hp => (hd p hp).const_mul (p.1 : ℝ)).congr_deriv ?_
    have h0 := congrArg (· * mwordInf ([d, l].map (c · t))) (skipKer_value (K := K) hX t)
    simp only [zero_mul, ← List.sum_map_mul_right] at h0
    refine Eq.trans ?_ ((List.sum_map_add ..).trans ((congrArg (_ + ·) h0).trans (add_zero _)))
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    obtain ⟨h1, h2, h3⟩ := hsub hp ht
    simp only [mwordVar, mwordGapSum, List.headD_cons, List.headD_nil, h1, h2,
      h3]
    ring
  · exact list_hasDerivAt X fun p _ =>
      ((h.deletions_hasDerivAt ht F [d, p.2, l]).const_add (A [d, p.2, l])).const_mul _
  · exact mwordReg_sum _ fun p hp => (hlim mword_mult_zero (hW p hp).1).const_mul _
  · refine mwordReg_sum _ fun p _ => MwordReg.const_mul ?_ _
    have h1 := h.value_reg hB (deletions T F none [] [d, p.2, l])
    rw [deletions_zero] at h1
    simpa using (mwordReg_const (𝓝[>] 0) (A [d, p.2, l])).add h1

end QED.ThreeLoopE
