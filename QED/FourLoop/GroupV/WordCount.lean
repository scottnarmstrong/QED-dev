/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetCoefficient

/-!
# The number of words of each set

`card_words`: there are `24 * n` irreducible words of four photons with a position of the external
vertex in set `s`, with `n = 148, 148, 40, 50, 108, 24` for the six sets. The factor `24` is the
number of ways to label the photons. The sum of the six numbers is `518`.

The words are counted by their prefixes. For the count only three numbers matter: the photons that
have not begun, that are open, and that have ended.
-/

@[expose] public section

open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-- The photons that occur `k` times in `u`. -/
def labelsWithCount (u : List Photon) (k : ℕ) := Finset.univ.filter fun i => u.count i = k

/-- The number of photons that occur `k` times in `u`. -/
def labelCount (u : List Photon) (k : ℕ) := (labelsWithCount u k).card

/-- A beginning of an irreducible word: no photon occurs more than twice, and at each position
inside at least one photon is open. -/
def IsPrefix (u : List Photon) : Prop :=
  (∀ i : Photon, u.count i ≤ 2) ∧
    ∀ j : ℕ, 0 < j → j < u.length → ∃ i : Photon, (u.take j).count i = 1

/-- The word is empty or a photon is open at its end. -/
def IsOpenOrEmpty (u : List Photon) := u.length = 0 ∨ 0 < labelCount u 1

/-- The number of positions of the external vertex in `u` that belong to set `s`. -/
def positionCount (s : SetIndex) (u : List Photon) : ℕ :=
  ∑ j ∈ Finset.range u.length, if 0 < j ∧ IsInSet s (sidesAt u j) then 1 else 0

/-- The number of positions after one more letter: the end of the old word becomes a position. -/
def nextCount (s : SetIndex) (m a b c q : ℕ) :=
  q + if 0 < m ∧ (b, min c a, max c a) = setType s then 1 else 0

/-- The number of positions of the external vertex for set `s`, summed over all ways to complete a
word: `n` places are left and `m` are filled, `a` photon labels are unused, `b` open and `c` closed,
and the filled part has `q` such positions. -/
def countFrom (s : SetIndex) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, c, q => if c = 4 then q else 0
  | n+1, m, a, b, c, q =>
    if m = 0 ∨ 0 < b then
      let r := nextCount s m a b c q
      a * countFrom s n (m+1) (a-1) (b+1) c r + b * countFrom s n (m+1) a (b-1) (c+1) r
    else 0

/-- The numbers of positions, computed from the recursion. -/
theorem countFrom_values : ∀ s : SetIndex,
    countFrom s 8 0 4 0 0 0 = 24 * (![148,148,40,50,108,24] : SetIndex → ℕ) s := by
  intro s
  fin_cases s <;> decide +kernel

/-- The definition of `labelsWithCount`. -/
theorem mem_labelsWithCount (u : List Photon) (i : Photon) (k : ℕ) : i ∈ labelsWithCount u k ↔
    u.count i = k := by
  simp [labelsWithCount]

/-- One more letter moves one photon to the next count. -/
theorem labelCount_append (u : List Photon) (i : Photon) (k : ℕ) :
    labelCount (u ++ [i]) k =
      (labelCount u k - (if u.count i = k then 1 else 0)) +
      if u.count i + 1 = k then 1 else 0 := by
  have hs : labelsWithCount (u ++ [i]) k =
      if u.count i + 1 =
          k then insert i ((labelsWithCount u k).erase i) else (labelsWithCount u k).erase i := by
    ext a
    by_cases ha : a = i
    · subst a
      split <;> simp [mem_labelsWithCount, List.count_append, *]
    · split <;> simp [ha, Ne.symm ha, mem_labelsWithCount, List.count_append]
  unfold labelCount
  rw [hs]
  have he : ((labelsWithCount u k).erase i).card =
      (labelsWithCount u k).card - (if u.count i = k then 1 else 0) := by
    by_cases h : u.count i = k
    · rw [ite_eq_left h, Finset.card_erase_of_mem ((mem_labelsWithCount _ _ _).mpr h)]
    · rw [ite_eq_right h, Nat.sub_zero,
        Finset.erase_eq_of_notMem (mt (mem_labelsWithCount _ _ _).mp h)]
  split
  · rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _), he]
  · rw [he, Nat.add_zero]

/-- When one more letter gives a prefix again. -/
theorem isPrefix_append (u : List Photon) (i : Photon) :
    IsPrefix (u ++ [i]) ↔ IsPrefix u ∧ IsOpenOrEmpty u ∧ u.count i < 2 := by
  simp only [IsPrefix, IsOpenOrEmpty, labelCount, List.length_append, List.length_singleton,
      Finset.card_pos,
    Finset.Nonempty, mem_labelsWithCount]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨⟨fun j => ?_, fun k hk hlt => ?_⟩, ?_, ?_⟩
    · have hj := h j
      rw [List.count_append] at hj
      exact (Nat.le_add_right _ _).trans hj
    · rw [← List.take_append_of_le_length (l₂ := [i]) hlt.le]
      exact h' k hk (Nat.lt_succ_of_lt hlt)
    · by_cases hz : u.length = 0
      · exact .inl hz
      · have := h' _ (Nat.pos_of_ne_zero hz) (Nat.lt_succ_self _)
        rw [List.take_append_of_le_length le_rfl, List.take_length] at this
        exact .inr this
    · simpa [List.count_append] using h i
  · rintro ⟨⟨h, h'⟩, hv, hi⟩
    refine ⟨fun j => ?_, fun k hk hlt => ?_⟩
    · by_cases he : j = i
      · subst j
        simpa [List.count_append] using hi
      · simpa [List.count_append, Ne.symm he] using h j
    · rw [List.take_append_of_le_length (Nat.le_of_lt_succ hlt)]
      rcases (Nat.le_of_lt_succ hlt).eq_or_lt with he | hl
      · rw [he, List.take_length]
        exact hv.resolve_left (ne_of_gt (he ▸ hk))
      · exact h' _ hk hl

/-- A prefix in which all four photons have ended is an irreducible word. -/
theorem isIrreducibleWord_univ_iff (u : List Photon) :
    IsIrreducibleWord Finset.univ u ↔ IsPrefix u ∧ labelCount u 2 = 4 := by
  have last : labelCount u 2 = 4 ↔ ∀ i : Photon, u.count i = 2 := by
    change (labelsWithCount u 2).card = Fintype.card Photon ↔ _
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [mem_labelsWithCount]
  rw [last]
  simp only [IsIrreducibleWord, Finset.mem_univ, forall_const, true_and, IsPrefix]
  constructor
  · rintro ⟨_, _, h, hg⟩
    exact ⟨⟨fun i => (h i).le, hg⟩, h⟩
  · rintro ⟨⟨_, hg⟩, h⟩
    refine ⟨Finset.univ_nonempty, Finset.eq_univ_iff_forall.mpr fun i => ?_, h, hg⟩
    rw [List.mem_toFinset, ← List.count_pos_iff, h i]
    decide

/-- With the external vertex at the end, the crossing photons are the open ones. -/
theorem sideCount_sidesAt_length (u : List Photon) (hu : IsPrefix u) :
    sideCount (sidesAt u u.length) Side.crossing Finset.univ = labelCount u 1 ∧
    sideCount (sidesAt u u.length) Side.before Finset.univ = labelCount u 2 ∧
    sideCount (sidesAt u u.length) Side.after Finset.univ = labelCount u 0 := by
  have h (i : Photon) : u.count i = 0 ∨ u.count i = 1 ∨ u.count i = 2 := by
    have := hu.1 i
    omega
  unfold sideCount labelCount labelsWithCount
  refine ⟨congrArg Finset.card (Finset.filter_congr ?_),
    congrArg Finset.card (Finset.filter_congr ?_), congrArg Finset.card (Finset.filter_congr ?_)⟩
  all_goals
    intro i _
    rcases h i with hi | hi | hi <;> simp [sidesAt, hi, Side.crossing, Side.before, Side.after]

/-- The number of positions follows the recursion. -/
theorem positionCount_append (s : SetIndex) (u : List Photon) (i : Photon) (hu : IsPrefix u) :
    positionCount s (u ++ [i]) =
      nextCount s u.length (labelCount u 0) (labelCount u 1) (labelCount u 2) (positionCount s u) :=
          by
  unfold positionCount nextCount
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  have same (j : ℕ) (hj : j ≤ u.length) : sidesAt (u ++ [i]) j = sidesAt u j := by
    funext a
    simp only [sidesAt, List.take_append_of_le_length hj]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [same j (Finset.mem_range.mp hj).le]
  · obtain ⟨hz, hl, hr⟩ := sideCount_sidesAt_length u hu
    rw [same _ le_rfl]
    simp only [IsInSet, hz, hl, hr]

/-- The sum of `positionCount` over all ways to complete `u` by `n` letters. -/
def completions (s : SetIndex) (n : ℕ) (u : List Photon) :=
  ∑ f : Fin n → Photon, if IsIrreducibleWord Finset.univ (u ++
      List.ofFn f) then positionCount s (u ++ List.ofFn f) else 0

/-- The first of the `n + 1` letters is one of the four photons. -/
theorem completions_succ (s : SetIndex) (n : ℕ) (u : List Photon) :
    completions s (n+1) u = ∑ i : Photon, completions s n (u ++ [i]) := by
  unfold completions
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Photon)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro f _
  rw [List.ofFn_succ]
  simp [Fin.consEquiv_apply]

/-- A sum over the photons that depends only on their counts in `u`. -/
theorem sum_ite_count (u : List Photon) (A B : ℕ) :
    (∑ i : Photon, ((if u.count i = 0 then A else 0) + (if u.count i = 1 then B else 0))) =
      labelCount u 0 * A + labelCount u 1 * B := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp [labelCount, labelsWithCount]

/-- The sum over all completions is given by the recursion in the three numbers. -/
theorem completions_eq_countFrom (s : SetIndex) (n : ℕ) (u : List Photon) :
    completions s n u =
        if IsPrefix u then countFrom s n u.length (labelCount u 0) (labelCount u 1) (labelCount u 2)
      (positionCount s u) else 0 := by
  induction n generalizing u with
  | zero =>
    unfold completions
    rw [Fintype.sum_unique]
    simp [isIrreducibleWord_univ_iff, countFrom, ite_and]
  | succ n ih =>
    rw [completions_succ, countFrom]
    by_cases hu : IsPrefix u
    · rw [ite_eq_left hu]
      by_cases hl : IsOpenOrEmpty u
      · simp only [ite_eq_left (show u.length = 0 ∨ 0 < labelCount u 1 from hl)]
        rw [← sum_ite_count]
        apply Finset.sum_congr rfl
        intro i _
        rw [ih, isPrefix_append, positionCount_append s u i hu]
        have hb := hu.1 i
        have : u.count i = 0 ∨ u.count i = 1 ∨ u.count i = 2 := by omega
        rcases this with hi | hi | hi <;>
          simp [hi, hu, hl, labelCount_append]
      · rw [ite_eq_right (show ¬(u.length = 0 ∨ 0 < labelCount u 1) from hl)]
        exact Finset.sum_eq_zero fun i _ => by rw [ih]; simp [isPrefix_append, hl]
    · rw [ite_eq_right hu]
      exact Finset.sum_eq_zero fun i _ => by rw [ih]; simp [isPrefix_append, hu]

/-- For a word of eight letters the positions are `1` to `7`. -/
theorem card_positions_eq (s : SetIndex) (w : List Photon) (hw : w.length = 8) :
    ((Finset.Icc 1 7).filter fun j => IsInSet s (sidesAt w j)).card = positionCount s w := by
  have h : Finset.Icc 1 7 = (Finset.range 8).filter fun j => 0 < j := by decide
  rw [positionCount, hw, h, Finset.filter_filter, Finset.card_filter]

/-- The number of words with positions is the sum over the completions of the empty word. -/
theorem sum_positions_eq_completions (s : SetIndex) :
    (∑ w ∈ irreducibleWords Finset.univ,
      ((Finset.Icc 1 7).filter fun p => IsInSet s (sidesAt (List.ofFn w) p)).card) =
      completions s 8 [] := by
  unfold irreducibleWords
  rw [Finset.sum_filter]
  change (∑ f : Fin 8 → Photon, if IsIrreducibleWord Finset.univ (List.ofFn f) then
      ((Finset.Icc 1 7).filter fun p => IsInSet s (sidesAt (List.ofFn f) p)).card else 0) = _
  unfold completions
  apply Finset.sum_congr rfl
  intro f _
  rw [List.nil_append, card_positions_eq s _ List.length_ofFn]

/-- **The number of words of each set**, with labelled photons. -/
theorem card_words (s : SetIndex) :
    (∑ w ∈ irreducibleWords Finset.univ,
      ((Finset.Icc 1 7).filter fun p => IsInSet s (sidesAt (List.ofFn w) p)).card) =
        24 * (![148, 148, 40, 50, 108, 24] : SetIndex → ℕ) s := by
  rw [sum_positions_eq_completions s, completions_eq_countFrom]
  have h : IsPrefix [] := by simp [IsPrefix]
  have h₀ : labelCount [] 0 = 4 := by simp [labelCount, labelsWithCount, Photon]
  have h₁ : labelCount [] 1 = 0 := by simp [labelCount, labelsWithCount]
  have h₂ : labelCount [] 2 = 0 := by simp [labelCount, labelsWithCount]
  have hz : positionCount s [] = 0 := by simp [positionCount]
  rw [ite_eq_left h, h₀, h₁, h₂, hz]
  exact countFrom_values s

end

end QED.FourLoop.GroupV

end
