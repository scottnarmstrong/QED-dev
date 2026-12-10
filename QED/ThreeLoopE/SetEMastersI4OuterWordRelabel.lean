/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterWordTransport
public import QED.ThreeLoopE.SetEMastersI4OuterWord

/-!
# Set (e), master I₄: relabelling words

A relabelling that preserves the basepoint and the kernels of the
letters in a word preserves its iterated integral. The same
relabelling commutes with the finite transport sum.
-/

@[expose] public section

open Set

namespace QED.ThreeLoopE

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem i4_outer_word_relabel {K : α → ℝ → ℝ} {K' : β → ℝ → ℝ}
    {a : α} {a' : β} (f : α → β) {w : List α}
    (hbase : ∀ e ∈ w, f e = a' ↔ e = a)
    (hker : ∀ e ∈ w, K e = K' (f e)) (x : ℝ) :
    i4OuterWord K a w x = i4OuterWord K' a' (w.map f) x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    have hbase' (d : α) (hd : d ∈ w) := hbase d (List.mem_cons_of_mem _ hd)
    have hker' (d : α) (hd : d ∈ w) := hker d (List.mem_cons_of_mem _ hd)
    have hz : I4OuterWordZeros a' ((e :: w).map f) ↔ I4OuterWordZeros a (e :: w) := by
      simp only [I4OuterWordZeros, List.forall_mem_map]
      exact forall_congr' fun d => forall_congr' fun hd => hbase d hd
    by_cases h : I4OuterWordZeros a (e :: w)
    · rw [i4_outer_word_of_zeros h, i4_outer_word_of_zeros (hz.2 h), List.length_map]
    · have h' : ¬ I4OuterWordZeros a' (f e :: w.map f) := fun h' => h (hz.1 h')
      rw [List.map_cons, i4OuterWord, ite_eq_right h, i4OuterWord, ite_eq_right h',
        hker e (by simp)]
      simp_rw [ih hbase' hker']

omit [DecidableEq α] [DecidableEq β] in
theorem i4_outer_word_transport_relabel {F G : List α → ℝ → ℝ} {F' G' : List β → ℝ → ℝ}
    (f : α → β) (S : Set α) {v w : List α}
    (hv : ∀ e ∈ v, e ∈ S) (hw : ∀ e ∈ w, e ∈ S) (x : ℝ)
    (hF : ∀ u, (∀ e ∈ u, e ∈ S) → F u x = F' (u.map f) x)
    (hG : ∀ u, (∀ e ∈ u, e ∈ S) → G u x = G' (u.map f) x) :
    i4OuterWordTransport F G v w x = i4OuterWordTransport F' G' (v.map f) (w.map f) x := by
  induction w generalizing v with
  | nil => simp only [i4OuterWordTransport, List.map_nil, hF [] hw, hG v hv]
  | cons a w ih =>
    have hV : ∀ e ∈ a :: v, e ∈ S := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hw _ List.mem_cons_self
      · exact hv _ he
    have hW : ∀ e ∈ w, e ∈ S := fun d hd => hw d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, i4OuterWordTransport]
    rw [hG v hv, hF (a :: w) hw, ← List.map_cons, ih hV hW]
    rfl

end QED.ThreeLoopE

end
