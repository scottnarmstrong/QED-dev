/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordFamily
public import QED.Polylog.MovingWordSmall

/-!
# Three fibrations in a row

`mwordChain_sound`: a sum of products of words with moving letters is expanded in the first
variable; the coefficient of every word in the first variable is expanded in the second, and the
coefficients there in the third variable. The result is compared with a list of products of
three words. The kernel evaluates the check `mwordChain`; no intermediate sum is stored.
-/

@[expose] public section

open Set QED.ThreeLoopE

namespace QED.Polylog

open MwordSum MwordTable

/-- The elements of `L` with the given word. -/
def wordSel {α : Type} (h : α → List ℕ) (u : List ℕ) (L : List α) : List α :=
  L.filter fun a => Nat.beq (cmpWord (h a) u) 0

/-- The word is in the list. -/
def wordMem (U : List (List ℕ)) (u : List ℕ) : Bool := U.any fun v => Nat.beq (cmpWord u v) 0

/-- The head of a key. -/
def termHead (p : MwordKey × List ℤ) : List ℕ := p.1.headD []

/-- The coefficient of the word `u`, as an input for the next variable. -/
def wordCoeff (u : List ℕ) (S : MwordSum) : MwordTable.Input :=
  (wordSel termHead u S).map fun p => (p.2, p.1.tail, [])

/-- Products of three words: words in the first and second variable, and a term in the third. -/
abbrev MwordTarget := List (List ℕ × List ℕ × (MwordKey × List ℤ))

/-- Evaluate a target completely. -/
def forceTarget {R : Type} (E : MwordTarget) (k : MwordTarget → R) : R :=
  forceList (fun e k => forceList forceNat e.1 fun u => forceList forceNat e.2.1 fun v =>
    forceTerm e.2.2 fun p => k (u, v, p)) E k

/-- The check in the second and third variables. -/
def mwordChain₂ (T₂ T₃ : MwordTable) (V : List (List ℕ)) (F : MwordTable.Input)
    (E : MwordTarget) : Bool :=
  T₂.okInput F && forceSum (T₂.expand F) fun H =>
    H.all (fun p => wordMem V (termHead p)) && E.all (fun e => wordMem V e.2.1) &&
      V.all fun v => T₃.okInput (wordCoeff v H) && equal (T₃.expand (wordCoeff v H))
        ((wordSel (fun e => e.2.1) v E).map fun e => e.2.2)

/-- The check. -/
def mwordChain (T₁ T₂ T₃ : MwordTable) (U V : List (List ℕ)) (F : MwordTable.Input)
    (E : MwordTarget) : Bool :=
  T₁.okInput F && forceTarget E fun E => forceSum (T₁.expand F) fun G =>
    G.all (fun p => wordMem U (termHead p)) &&
      E.all (fun e => wordMem U e.1) && U.all fun u =>
        mwordChain₂ T₂ T₃ V (wordCoeff u G) (wordSel (fun e => e.1) u E)

theorem cmpWord_self (u : List ℕ) : cmpWord u u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [cmpWord, ih]

theorem cmpWord_beq (u v : List ℕ) : Nat.beq (cmpWord u v) 0 = decide (u = v) := by
  by_cases h : u = v
  · subst h; simp [cmpWord_self]
  · rw [decide_eq_false h, Bool.eq_false_iff]
    exact fun h1 => h (cmpWord_eq (Nat.eq_of_beq_eq_true h1))

theorem forceTarget_eq {R : Type} (E : MwordTarget) (k : MwordTarget → R) :
    forceTarget E k = k E := by
  refine forceList_eq (fun e k => ?_) E k
  rw [forceList_eq forceNat_eq, forceList_eq forceNat_eq, forceTerm_eq]

/-- Sorting a sum by words. -/
theorem wordSel_sum {α : Type} (h : α → List ℕ) (f : α → ℝ) {U : List (List ℕ)} (hU : U.Nodup)
    {L : List α} (hL : (L.all fun a => wordMem U (h a)) = true) :
    (L.map f).sum = (U.map fun u => ((wordSel h u L).map f).sum).sum := by
  induction L with
  | nil => simp [wordSel]
  | cons a L ih =>
    rw [List.all_cons, Bool.and_eq_true] at hL
    have h1 (u : List ℕ) : ((wordSel h u (a :: L)).map f).sum =
        (if h a = u then f a else 0) + ((wordSel h u L).map f).sum := by
      simp only [wordSel, List.filter_cons, cmpWord_beq]
      by_cases e : h a = u <;> simp [e]
    simp only [h1]
    rw [List.sum_map_add, ← ih hL.2, List.map_cons, List.sum_cons]
    congr 1
    have hm : h a ∈ U := by
      obtain ⟨v, hv, h2⟩ := List.any_eq_true.1 hL.1
      rw [cmpWord_beq, decide_eq_true_eq] at h2
      rwa [h2]
    clear h1 hL ih
    induction U with
    | nil => simp at hm
    | cons v U ih =>
      rw [List.nodup_cons] at hU
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 hm with e | e
      · rw [ite_eq_left e, List.sum_eq_zero, add_zero]
        intro x hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
        exact ite_eq_right fun e' => hU.1 (by rwa [← e, e'])
      · rw [ite_eq_right fun e' => hU.1 (by rwa [← e']), zero_add]
        exact ih hU.2 e

theorem mem_wordSel {α : Type} {h : α → List ℕ} {u : List ℕ} {L : List α} {a : α}
    (ha : a ∈ wordSel h u L) : h a = u := by
  have := (List.mem_filter.1 ha).2
  rwa [cmpWord_beq, decide_eq_true_eq] at this

variable {T₁ T₂ T₃ : MwordTable} {B₁ B₂ B₃ s x y z : ℝ} {c₁ c₁' K₁ c₂ c₂' K₂ c₃ c₃' K₃ : ℕ → ℝ → ℝ}
  {Λ : ℕ → ℝ} {U V : List (List ℕ)} {F : MwordTable.Input} {E : MwordTarget}

/-- `MwordFamily.expand_eq` without a comparison: the value of the expansion. -/
theorem expand_value (h : MwordFamily T₁ B₁ s c₁ c₁' K₁ Λ) (hT : T₁.ok = true)
    (h1 : T₁.okInput F = true) (hx : x ∈ Ioo 0 B₁) : MwordTable.inputValue s c₁ K₁ F x =
      (T₁.expand F).value s Λ fun w => mwordK K₁ 0 w x := by
  have hY := mwordK_mult h.good hx
  have hterm (q : List ℤ × List (List ℕ) × List ℕ) (hq : ∀ w ∈ q.2.1,
      (∀ i ∈ w, i < T₁.lead.length) ∧ okWord T₁ (w ++ [0]) = true) :
      (expandTerm T₁ q).value s Λ (fun w => mwordK K₁ 0 w x) = poly s q.1 *
        ((q.2.1.map fun w => mwordInf (w.map (c₁ · x))).prod * mwordK K₁ 0 q.2.2 x) := by
    obtain ⟨a, L, v⟩ := q
    rw [expandTerm]
    induction L with
    | nil => simp [keyValue]
    | cons w L ih =>
      have h3 := hq w List.mem_cons_self
      simp only [List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
      rw [mul_value s Λ hY, ih fun w hw => hq w (List.mem_cons_of_mem _ hw),
        ← h.fib_eq (hx.1.trans hx.2) hT _ w le_rfl h3.1 h3.2 x hx]
      ring
  rw [expand, collect_value]
  rw [okInput, List.all_eq_true] at h1
  induction F with
  | nil => simp [inputValue]
  | cons q F ih =>
    rw [List.flatMap_cons, value_append, ← ih fun q hq => h1 q (List.mem_cons_of_mem _ hq),
      hterm q fun w hw => ?_]
    · simp [inputValue]
    · have h3 := List.all_eq_true.1 (h1 q List.mem_cons_self) w hw
      rw [Bool.and_eq_true, List.all_eq_true] at h3
      exact ⟨fun i hi => by simpa using h3.1 i hi, h3.2⟩

/-- A formal sum, sorted by its words. -/
theorem value_eq_wordCoeff (hU : U.Nodup) {S : MwordSum} (Y : List ℕ → ℝ)
    (hS : (S.all fun p => wordMem U (termHead p)) = true) : S.value s (c₂ · y) Y =
      (U.map fun u => Y u * MwordTable.inputValue s c₂ K₂ (wordCoeff u S) y).sum := by
  rw [MwordSum.value, wordSel_sum termHead _ hU hS]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  rw [MwordTable.inputValue, wordCoeff, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have h0 : termHead p = u := mem_wordSel hp
  have h1 : p.1.headD [] = u := h0
  simp only [Function.comp_apply, keyValue, h1, mwordK_nil]
  ring

theorem mwordChain₂_sound (h₂ : MwordFamily T₂ B₂ s c₂ c₂' K₂ (c₃ · z))
    (h₃ : MwordFamily T₃ B₃ s c₃ c₃' K₃ Λ) (o₂ : T₂.ok = true) (o₃ : T₃.ok = true)
    (hy : y ∈ Ioo 0 B₂) (hz : z ∈ Ioo 0 B₃) (hV : V.Nodup)
    (h : mwordChain₂ T₂ T₃ V F E = true) : MwordTable.inputValue s c₂ K₂ F y =
      (E.map fun e => mwordK K₂ 0 e.2.1 y *
        (poly s e.2.2.2 * keyValue Λ (fun w => mwordK K₃ 0 w z) e.2.2.1)).sum := by
  simp only [mwordChain₂, forceSum_eq, Bool.and_eq_true] at h
  obtain ⟨h1, ⟨h3, h4⟩, h5⟩ := h
  rw [expand_value h₂ o₂ h1 hy,
    value_eq_wordCoeff (K₂ := K₃) hV _ h3,
    wordSel_sum (fun e : List ℕ × List ℕ × (MwordKey × List ℤ) => e.2.1) _ hV h4]
  congr 1
  refine List.map_congr_left fun v hv => ?_
  rw [h₃.expand_eq (hz.1.trans hz.2) o₃ (List.all_eq_true.1 h5 v hv) hz, MwordSum.value,
    List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [mem_wordSel he]
  rfl

/-- **Soundness of the check.** -/
theorem mwordChain_sound (h₁ : MwordFamily T₁ B₁ s c₁ c₁' K₁ (c₂ · y))
    (h₂ : MwordFamily T₂ B₂ s c₂ c₂' K₂ (c₃ · z)) (h₃ : MwordFamily T₃ B₃ s c₃ c₃' K₃ Λ)
    (o₁ : T₁.ok = true) (o₂ : T₂.ok = true) (o₃ : T₃.ok = true)
    (hx : x ∈ Ioo 0 B₁) (hy : y ∈ Ioo 0 B₂) (hz : z ∈ Ioo 0 B₃) (hU : U.Nodup) (hV : V.Nodup)
    (h : mwordChain T₁ T₂ T₃ U V F E = true) : MwordTable.inputValue s c₁ K₁ F x =
      (E.map fun e => mwordK K₁ 0 e.1 x * (mwordK K₂ 0 e.2.1 y *
        (poly s e.2.2.2 * keyValue Λ (fun w => mwordK K₃ 0 w z) e.2.2.1))).sum := by
  simp only [mwordChain, forceTarget_eq, forceSum_eq, Bool.and_eq_true] at h
  obtain ⟨h1, ⟨h3, h4⟩, h5⟩ := h
  rw [expand_value h₁ o₁ h1 hx,
    value_eq_wordCoeff (K₂ := K₂) hU _ h3,
    wordSel_sum (fun e : List ℕ × List ℕ × (MwordKey × List ℤ) => e.1) _ hU h4]
  congr 1
  refine List.map_congr_left fun u hu => ?_
  rw [mwordChain₂_sound h₂ h₃ o₂ o₃ hy hz hV (List.all_eq_true.1 h5 u hu),
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [mem_wordSel he]

/-! ### Paths -/

/-- A function of words, applied after a translation of the letters; `0` if a letter has no
translation. -/
def wordCode (f : ℕ → Option ℕ) (Y : List ℕ → ℝ) : List ℕ → ℝ
  | [] => Y []
  | a :: w => match f a with
    | none => 0
    | some b => wordCode f (fun v => Y (b :: v)) w

/-- The cuts of a word into a translated prefix and a suffix. -/
def wordCuts (f : ℕ → Option ℕ) : List ℕ → List (List ℕ × List ℕ)
  | [] => [([], [])]
  | a :: w => ([], a :: w) :: match f a with
    | none => []
    | some b => (wordCuts f w).map fun p => (b :: p.1, p.2)

/-- Translation of a word, as a list with at most one element. -/
def wordTrans (f : ℕ → Option ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: w => match f a with
    | none => []
    | some b => (wordTrans f w).map (b :: ·)

theorem mwordConv_code (f : ℕ → Option ℕ) (G : List ℕ → ℝ) (w : List ℕ) (Y : List ℕ → ℝ) :
    mwordConv (wordCode f Y) G w = ((wordCuts f w).map fun p => Y p.1 * G p.2).sum := by
  induction w generalizing Y with
  | nil => simp [mwordConv, wordCode, wordCuts]
  | cons a w ih =>
    rw [mwordConv, wordCuts, List.map_cons, List.sum_cons, wordCode]
    congr 1
    cases h : f a with
    | none =>
      have e : (fun u => wordCode f Y (a :: u)) = wordCode (fun _ => none) fun _ => 0 := by
        funext u; cases u <;> simp [wordCode, h]
      have e' (w : List ℕ) : mwordConv (wordCode (fun _ => none) fun _ => 0) G w = 0 := by
        refine Eq.trans (mwordConv_congr (f' := fun _ => 0) (g' := G) fun u v _ => ?_) ?_
        · cases u <;> simp [wordCode]
        · induction w with
          | nil => simp [mwordConv]
          | cons b w ih => rw [mwordConv, ih]; simp
      rw [e, e']; simp
    | some b =>
      have e : (fun u => wordCode f Y (a :: u)) = wordCode f fun v => Y (b :: v) := by
        funext u; simp [wordCode, h]
      rw [e, ih]; simp [Function.comp_def]

theorem wordCode_eq (f : ℕ → Option ℕ) (w : List ℕ) (Y : List ℕ → ℝ) :
    wordCode f Y w = ((wordTrans f w).map Y).sum := by
  induction w generalizing Y with
  | nil => simp [wordCode, wordTrans]
  | cons a w ih =>
    rw [wordCode, wordTrans]
    cases f a with
    | none => simp
    | some b => simp [ih, Function.comp_def]

/-- Two evaluations that agree on the words in the letters `S`. -/
theorem wordCode_congr {f : ℕ → Option ℕ} {S : Set ℕ} (hf : ∀ i k, f i = some k → k ∈ S)
    {Y Y' : List ℕ → ℝ} (h : ∀ u, (∀ k ∈ u, k ∈ S) → Y u = Y' u) (w : List ℕ) :
    wordCode f Y w = wordCode f Y' w := by
  induction w generalizing Y Y' with
  | nil => exact h [] (by simp)
  | cons a w ih =>
    rw [wordCode, wordCode]
    cases ha : f a with
    | none => rfl
    | some b => exact ih fun u hu => h _ (List.forall_mem_cons.2 ⟨hf a b ha, hu⟩)

/-- Words in the letters `S`, translated by `f`. -/
theorem wordCode_ite {f : ℕ → Option ℕ} {g r : ℕ → ℝ} {S : List ℕ}
    (h1 : ∀ i ∈ S, ∃ k, f i = some k ∧ g i = r k) (h2 : ∀ i ∉ S, f i = none)
    (Y : List ℝ → ℝ) (w : List ℕ) :
    (if ∀ i ∈ w, i ∈ S then Y (w.map g) else 0) = wordCode f (fun u => Y (u.map r)) w := by
  induction w generalizing Y with
  | nil => simp [wordCode]
  | cons a w ih =>
    rw [wordCode]
    by_cases ha : a ∈ S
    · obtain ⟨k, h3, h4⟩ := h1 a ha
      rw [h3]
      simpa [ha, h4] using ih fun v => Y (r k :: v)
    · rw [h2 a ha]
      simp [ha]

end QED.Polylog
