/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8Row

/-!
# The value of glued words at a root

Let `r` be a root and `w` a word without the letter `-r`. Then the glued word has a limit at `r`,
and this limit is a sum of products of values `mwordAt`.

* `h8_glues_sub`: a root whose letter does not occur in the word changes nothing.
* `h8At o l r w`: the value at `r` of the word glued at the roots `l`, which are below `r`.
* `h8_root_limit`, `h8_root_zero`: the limit at `r` of a word and of a combination of words.
* `h8At_sym`, `h8At_sym_cons`: the value as a formal sum of words at infinity.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog

namespace QED.ThreeLoopE

variable {L L' w : List ℝ} {r u : ℝ}

/-- **Unused roots.** If all letters of `w` belong to the roots `L'`, a sublist of `L`, then `w`
glued at `L` is `w` glued at `L'`. -/
theorem h8_glues_sub (hL : (0 :: L).Pairwise (· < ·)) (hL' : (0 :: L').Pairwise (· < ·))
    (hs : ∀ x ∈ L', x ∈ L) (hw : ∀ x ∈ w, H8Let L' x) (hu : 0 < u) (huL : u ∉ L) :
    mwordGlues 0 L w u = mwordGlues 0 L' w u := by
  induction w generalizing u with
  | nil => simp [hL, hL']
  | cons c w ih =>
    have hw' : ∀ x ∈ w, H8Let L' x := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hwL : ∀ x ∈ c :: w, H8Let L x := fun x hx => (hw x hx).imp id (hs _)
    refine h8_eq (L := L) (c := 0) (d := fun u => (u + c)⁻¹ * mwordGlues 0 L' w u)
      (fun x hx hxL => ?_) (fun x hx hxL => h8_glues_deriv hL' hw hx fun h => hxL (hs x h))
      (h8_glues_match hL hwL) (fun r hr => ?_) (by simpa using h8_glues_reg hL hwL)
      (by simpa using h8_glues_reg hL' hw) hu huL
    · rw [← ih hw' hx hxL]
      exact h8_glues_deriv hL hwL hx hxL
    · by_cases h : r ∈ L'
      · exact h8_glues_match hL' hw r h
      · exact mwordMatch_diff
          (h8_glues_deriv hL' hw (List.rel_of_pairwise_cons hL hr) h).differentiableAt

/-- The value at the root `r` of a word glued at the roots `l` below `r`, measured from `o`. -/
noncomputable def h8At (o : ℝ) : List ℝ → ℝ → List ℝ → ℝ
  | [], r => mwordAt (r - o)
  | b :: l, r => mwordGlueInf (b - o) (h8At b l r)

theorem h8_at_limit : ∀ {o : ℝ} {l l₂ w : List ℝ}, (o :: (l ++ r :: l₂)).Pairwise (· < ·) →
    (∀ c ∈ w, GluesP o (l ++ r :: l₂) c) → (∀ c ∈ w, c ≠ -(r - o)) →
    Tendsto (mwordGlues o (l ++ r :: l₂) w) (𝓝[≠] (r - o)) (𝓝 (h8At o l r w))
  | o, [], l₂, w, h, hw, hr => by
    have h0 : 0 < r - o := sub_pos.2 (List.rel_of_pairwise_cons h List.mem_cons_self)
    exact (gluesCont h.of_cons).glue_tendsto h0 hw fun e => hr _ (List.mem_of_mem_head? e) rfl
  | o, b :: l, l₂, w, h, hw, hr => by
    have hbr : b < r := List.rel_of_pairwise_cons h.of_cons (by simp)
    refine Tendsto.congr' (f₁ := fun u => mwordConv (fun x =>
      mwordGlues b (l ++ r :: l₂) (x.map (· + (b - o))) (u - (b - o))) (mwordAt (b - o)) w) ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (show b - o < r - o by linarith))] with u hu
      simp [mwordGlues, mwordGlue, not_lt.2 (le_of_lt hu)]
    · refine mwordConv_tendsto (A := fun x => h8At b l r (x.map (· + (b - o)))) fun x v hxv => ?_
      have h1 := h8_at_limit (l := l) (l₂ := l₂) (w := x.map (· + (b - o))) h.of_cons
        (map_letters (P := GluesP b (l ++ r :: l₂)) hxv fun c hc => (hw c hc).2)
        (map_letters (P := fun c => c ≠ -(r - b)) hxv fun c hc e => hr c hc (by linarith))
      refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((by fun_prop : Continuous fun u : ℝ => u - (b - o)).tendsto' _ _
          (by ring)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu e
        exact hu (by have : u - (b - o) = r - b := e; show u = r - o; linarith)

/-- **The limit of a glued word at a root `r`** whose letter does not occur in the word. The list
`l` contains the roots below `r` that are needed, `l₂` those above `r`. -/
theorem h8_root_limit {l l₂ : List ℝ} (hL : (0 :: L).Pairwise (· < ·))
    (hl : (0 :: (l ++ r :: l₂)).Pairwise (· < ·)) (hs : ∀ x ∈ l ++ r :: l₂, x ∈ L)
    (hw : ∀ c ∈ w, H8Let (l ++ r :: l₂) c ∧ c ≠ -r) :
    Tendsto (mwordGlues 0 L w) (𝓝[≠] r) (𝓝 (h8At 0 l r w)) := by
  have h := h8_at_limit (l := l) (l₂ := l₂) (w := w) hl
    (h8_gluesP hl fun c hc => (hw c hc).1) (by simpa using fun c hc => (hw c hc).2)
  rw [sub_zero] at h
  have hr : 0 < r := List.rel_of_pairwise_cons hl (by simp)
  have hfin : ({y | y ∈ L} \ {r}).Finite := L.finite_toSet.sdiff
  refine h.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds (by simp)),
    self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hr)] with y h1 h2 h3
  exact (h8_glues_sub hL hl hs (fun c hc => (hw c hc).1) h3 fun h4 => h1 ⟨h4, h2⟩).symm

/-- **The hypothesis of `h8_row` at a second root**, from an identity between values at `r`. -/
theorem h8_root_zero {l l₂ : List ℝ} (hL : (0 :: L).Pairwise (· < ·))
    (hl : (0 :: (l ++ r :: l₂)).Pairwise (· < ·)) (hs : ∀ x ∈ l ++ r :: l₂, x ∈ L)
    (S : List (ℝ × List ℝ)) (hw : ∀ q ∈ S, ∀ c ∈ q.2, H8Let (l ++ r :: l₂) c ∧ c ≠ -r)
    (h0 : (S.map fun q => q.1 * h8At 0 l r q.2).sum = 0) :
    Tendsto (h8S L S) (𝓝[≠] r) (𝓝 0) := by
  rw [← h0]
  exact tendsto_list_sum S fun q hq => (h8_root_limit hL hl hs (hw q hq)).const_mul q.1

/-! ### Formal sums of words at infinity -/

variable {Λ : ℕ → ℝ} {T : RootTable} {S : List ℕ} {v : List ℕ} {o b : ℝ}

/-- The last interval, from the last root `o` below `r` to `r`. -/
theorem h8At_sym (h : T.Ok Λ S) (hv : ∀ i ∈ v, i ∈ S) (hT : Λ T.root = r - o) :
    symVal Λ (symAt T v) = h8At o [] r (v.map Λ) := by
  rw [symAt_value h hv, hT, h8At]

/-- The interval from `o` to the root `b`. -/
theorem h8At_sym_cons {l : List ℝ} (h : T.Ok Λ S) (hv : ∀ i ∈ v, i ∈ S)
    (hT : Λ T.root = b - o) {V : List ℕ → WordSum} {S' : List ℕ}
    (hS : ∀ i ∈ S, T.shift i ∈ S' ∧ Λ (T.shift i) = Λ i + Λ T.root)
    (hV : ∀ x, (∀ i ∈ x, i ∈ S') → symVal Λ (V x) = h8At b l r (x.map Λ)) :
    symVal Λ (symGlue T V v) = h8At o (b :: l) r (v.map Λ) := by
  rw [symGlue_value h hv hS hV, hT, h8At]

end QED.ThreeLoopE

end
