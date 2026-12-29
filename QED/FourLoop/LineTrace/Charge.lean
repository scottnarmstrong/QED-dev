/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Frames

/-! # The charge reading of a line as two words of a run

At the external vertex stands the outer momentum `p`. A propagator is `1` minus the slashed vector,
so the trace with the slashed vector is the trace without the vertex minus the trace with an outer
line in its place. Both words have only lines and indices.

* `chargeSum`: the charge reading; `chargeTerms`: the two words; `chargeTerms_sum`: **the sum of
  their traces is the charge reading times the inverse lines**. -/

@[expose] public section

open QED.DimReg.FormalTrace
namespace QED.FourLoop.LineTrace

/-- **The charge reading of a line**: the external vertex has the direction of the outer momentum.
-/
def chargeSum {C : Type*} [CommRing C] (Δ : Data C) (v : List Point) : C :=
    -lineTrace Δ [.prop outP] (.vec outP) (.idx 1) v

/-- The word of a line with the letters `z` at the external vertex. -/
def itemWordAt (z : List Item) (v : List Point) : List Item :=
  ((List.range v.length).map fun k => (if k + 1 < v.length then [.line (lineAt v k)] else []) ++
    (if v.getD k .unit = .probe then z else (v.getD k .unit).item)).reverse.flatten

/-- The charge reading of a line, times `m`. -/
def chargeTerms (num : List (ℕ × ℤ) → ℕ) (m : ℤ) (v : List Point) : List Term :=
  [⟨[[m * lineSign v * photonSign v]], lineNos num v, (photons v).map (2 + ·),
      .line outP :: itemWordAt [.line outP] v⟩,
    ⟨[[-(m * lineSign v * photonSign v)]], lineNos num v, (photons v).map (2 + ·),
        .line outP :: itemWordAt [] v⟩]

/-- With one external vertex a word has one place for its letters. -/
private theorem split_at {α : Type*} (f g : ℕ → List α) (p : ℕ → Prop) [DecidablePred p] {n e : ℕ}
    (he : e < n) (hp : p e)
    (h1 : ∀ k < n, p k → k = e) :
    ∃ a b, ∀ z, ((List.range n).map fun k => f k ++ if p k then z else g k).reverse.flatten = a ++
        z ++ b := by
  have hno (z : List α) (m : ℕ) (hm : m ≤ e) (hn : m ≤ n) : ((List.range m).map fun k => f k ++
      if p k then z else g k) =
      (List.range m).map fun k => f k ++ g k := List.map_congr_left fun k hk => by
    have hk := List.mem_range.1 hk
    rw [ite_eq_right fun h => by have := h1 k (hk.trans_le hn) h; omega]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : e = n
    · subst hn
      refine ⟨f e, ((List.range e).map fun k => f k ++ g k).reverse.flatten, fun z => ?_⟩
      rw [List.range_succ, List.map_append, List.reverse_append, List.flatten_append,
          hno z e le_rfl (Nat.le_succ e)]
      simp [hp]
    · have hpn : ¬ p n := fun h => hn (h1 n (Nat.lt_succ_self n) h).symm
      obtain ⟨a, b, h⟩ := ih (by omega) (fun k hk => h1 k (by omega)) fun z m hm hm' =>
          hno z m hm (by omega)
      refine ⟨f n ++ g n ++ a, b, fun z => ?_⟩
      rw [List.range_succ, List.map_append, List.reverse_append, List.flatten_append, h z]
      simp [hpn]

/-- The place of the external vertex in the word of letters and in the word of the line. -/
theorem exists_split {v : List Point} (hv : v.count .probe = 1) : ∃ a b : List
    (Factor (List (ℕ × ℤ))),
    (∀ z : List Item, (itemWordAt z v).map Item.factor = a ++ z.map Item.factor ++ b) ∧
      ∀ pr, lineWord pr (.idx 1) v = a ++ [.site pr] ++ b := by
  obtain ⟨e, he, hp⟩ := List.getElem_of_mem (List.count_pos_iff.1 (by rw [hv]; exact Nat.one_pos))
  have hd (k : ℕ) (hk : k < v.length) : v.getD k .unit = v[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have h1 (k : ℕ) (hk : k < v.length) (h : v.getD k .unit = .probe) : k = e := by
    rw [hd k hk] at h
    by_contra hne
    have h3 : List.Duplicate Point.probe v := List.duplicate_iff_exists_distinct_get.2 <| by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨⟨k, hk⟩, ⟨e, he⟩, hlt, h.symm, hp.symm⟩
      · exact ⟨⟨e, he⟩, ⟨k, hk⟩, hlt, hp.symm, h.symm⟩
    have h4 := List.duplicate_iff_two_le_count.1 h3
    omega
  obtain ⟨a, b, h⟩ := split_at (fun k => if k + 1 < v.length then [Factor.prop (lineAt v k)]
      else [])
    (fun k => (v.getD k .unit).site (.idx 0) (.idx 1)) (fun k => v.getD k .unit = .probe) he
        (by rw [hd e he, hp]) h1
  refine ⟨a, b, fun z => ?_, fun pr => ?_⟩
  · rw [← h, itemWordAt, List.map_flatten, List.map_reverse, List.map_map]
    congr 3
    funext k
    rw [Function.comp_apply, List.map_append]
    congr 1
    · split_ifs <;> rfl
    · cases v.getD k .unit <;> simp [Point.item, Point.site, Item.factor]
  · rw [← h, lineWord]
    congr 3
    funext k
    congr 1
    cases v.getD k .unit <;> simp [Point.site]

/-- A propagator as mass and slashed vector, in a commutative ring. -/
theorem trace_line {V C : Type*} [CommRing C] (B : V → V → C) (δ : C) (x : V)
    (a c : List (Factor V)) :
    wordTrace δ B 1 (a ++ .prop x :: c) = wordTrace δ B 1 (a ++ c) - wordTrace δ B 1
        (a ++ .site (.vec x) :: c) := by
  simp only [wordTrace_eq_ev, ev_append, ev_site, ev_prop, ← ev_sub, one_mul]

/-- **The sum of the traces of the two words is `m` times the inverse lines times the charge
reading.** -/
theorem chargeTerms_sum {C : Type*} [CommRing C] {Δ : Data C} (num : List (ℕ × ℤ) → ℕ) (m : ℤ)
    {v : List Point}
    (hv : v.count .probe = 1) : ((chargeTerms num m v).map (Term.trace Δ)).sum = m *
        (lineInv Δ num v * chargeSum Δ v) := by
  obtain ⟨a, b, h1, h2⟩ := exists_split hv
  have h3 := trace_line Δ.pair Δ.dim outP (.prop outP :: a) b
  simp only [chargeTerms, chargeSum, lineTrace, h2, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Term.trace, Term.coeff, h1,
    Item.factor, List.length_map, lineInv, List.prod_cons, List.prod_nil, polyAt_cons, polyAt_nil,
        List.cons_append, List.nil_append,
    List.append_nil, List.append_assoc, photonSign] at h3 ⊢
  rw [h3]
  push_cast
  refine Eq.trans (b := ((-1 : C) ^ (photons v).length * (-1) ^ (photons v).length) * _) ?_
      (by rw [sq_sign, one_mul])
  ring
end QED.FourLoop.LineTrace
