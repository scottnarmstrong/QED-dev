/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.PackedFields
public import QED.FourLoop.GroupV.TargetCoefficients
public import QED.FourLoop.GroupV.Relations.RecordKinds

/-!
# All remaining rows of the tables against the whole target

`ComparedTables` joins the comparisons of several tables, one after the other, with consecutive rows
of the target. The sum over all stored rows at a label is the coefficient of this label
(`rowSum_allChunks`). Together: the sum of all remaining rows at a label is minus the common
denominator times the target, plus the exceptions (`ComparedTables.sum_eq_target`).
-/

open Finset
open QED.FourLoop.GroupV.TargetRows

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-- The entries of the record `c` of a table with the tree `T` and the labels in `K`. -/
def tableRecord (fam : List ℕ) (T : Relations.Tr) (K : Relations.KT) (c : ℕ) : List Entry :=
  labelledEntries fam (Relations.dat T c).v.sel ((K.node Relations.lev c).labs.take 32) 0

/-- The sum over the entries of a record as a sum over its 32 places. -/
theorem entrySum_tableRecord (fam : List ℕ) (T : Relations.Tr) (K : Relations.KT) (c : ℕ)
    (z : ℕ → ℤ) (y : ℕ) :
    entrySum z y (tableRecord fam T K c) = ∑ r ∈ range 32,
      if (((K.node Relations.lev c).labs)[r]?).map (Relations.unp fam) = some y then
        z ((Relations.dat T c).v.sel r) else 0 := by
  rw [tableRecord, entrySum_labelledEntries]
  rfl

/-- **Compared tables**: the tables `Ts`, from the records `tots` to `stop`, and the rows `p` to
`q - 1` of the target agree up to the exceptions `ea` and `et`. -/
structure ComparedTables {α : Type} (es : α → ℕ → List Entry) (stop : α → ℕ) (z c : ℕ → ℕ → ℤ)
    (n : ℕ) (l : List ℕ) (Ts : List α) (tots : List ℕ) (p q : ℕ) (ea : List Entry)
    (et : List ℕ) : Prop where
  le : p ≤ q
  eq : ∀ y, Relations.zeroLab y = false →
    (∀ t ∈ l.flatMap chunkRows, zeroMark t ≠ 0 → label t ≠ y) → ∀ k < n,
      ∑ x : Fin Ts.length, ∑ i ∈ Ico (tots.getD x 0) (stop (Ts.get x)),
          entrySum (z k) y (es (Ts.get x) i) =
        rowSum (c k) y (rowsBetween l p q) + entrySum (z k) y ea - rowSum (c k) y et

namespace ComparedTables

variable {α : Type} {es : α → ℕ → List Entry} {stop : α → ℕ} {z c : ℕ → ℕ → ℤ} {n : ℕ} {l : List ℕ}

/-- No table and no rows. -/
theorem nil (p : ℕ) : ComparedTables es stop z c n l [] [] p p [] [] where
  le := le_rfl
  eq y _ _ k _ := by simp [rowsBetween, rowSum, entrySum]

/-- One more table before the others. -/
theorem cons {T : α} {Ts : List α} {a : ℕ} {tots : List ℕ} {p q s : ℕ} {ea ea' : List Entry}
    {et et' : List ℕ} (h : ComparedPiece (es T) z c n l a (stop T) p q ea et)
    (h' : ComparedTables es stop z c n l Ts tots q s ea' et') :
    ComparedTables es stop z c n l (T :: Ts) (a :: tots) p s (ea ++ ea') (et ++ et') where
  le := h.le'.trans h'.le
  eq y hy hm k hk := by
    have h1 := h.eq y hy hm k hk
    have h2 := h'.eq y hy hm k hk
    have e : ∑ x : Fin (T :: Ts).length, ∑ i ∈ Ico ((a :: tots).getD x 0) (stop ((T :: Ts).get x)),
        entrySum (z k) y (es ((T :: Ts).get x) i) =
        ∑ i ∈ Ico a (stop T), entrySum (z k) y (es T i) +
          ∑ x : Fin Ts.length, ∑ i ∈ Ico (tots.getD x 0) (stop (Ts.get x)),
            entrySum (z k) y (es (Ts.get x) i) :=
      Fin.sum_univ_succ (n := Ts.length) fun x : Fin (Ts.length + 1) =>
        ∑ i ∈ Ico ((a :: tots).getD x 0) (stop ((T :: Ts).get x)),
          entrySum (z k) y (es ((T :: Ts).get x) i)
    rw [e, h1, h2, ← rowsBetween_append l h.le' h'.le, rowSum_append, entrySum_append,
      rowSum_append]
    ring

end ComparedTables

/-! ### The whole target -/

/-- The stored numbers of all hosts. -/
def allChunks (D : Data) : List ℕ := (List.finRange 17).flatMap D.B

/-- A row that is not `0` belongs to `rowNumbers`. -/
theorem mem_rowNumbers {l : List ℕ} {t : ℕ} (h : t ∈ l.flatMap chunkRows) (h0 : t ≠ 0) :
    t ∈ rowNumbers l := by
  induction l with
  | nil => simp at h
  | cons s l ih =>
    have e : rowNumbers (s :: l) = List.rec (rowNumbers l)
        (fun r _ ih' => bif Nat.beq r 0 then ih' else r :: ih') (chunkRows s) := rfl
    rw [e]
    rw [List.flatMap_cons, List.mem_append] at h
    generalize chunkRows s = m at h
    induction m with
    | nil => exact ih (h.resolve_left (by simp))
    | cons r m ihm =>
      change t ∈ (bif Nat.beq r 0 then _ else r :: _)
      cases h1 : Nat.beq r 0 with
      | true =>
        refine ihm (h.imp_left fun h2 => (List.mem_cons.1 h2).resolve_left fun h3 => ?_)
        exact h0 (h3.trans (Nat.eq_of_beq_eq_true h1))
      | false =>
        rcases h with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihm (.inl h))
        · exact List.mem_cons_of_mem _ (ihm (.inr h))

/-- The number `0` does not belong to `rowNumbers`. -/
theorem ne_zero_of_mem_rowNumbers {l : List ℕ} : ∀ t ∈ rowNumbers l, t ≠ 0 := by
  induction l with
  | nil => intro t h; exact absurd h (by simp [rowNumbers])
  | cons s l ih =>
    have e : rowNumbers (s :: l) = List.rec (rowNumbers l)
        (fun r _ ih' => bif Nat.beq r 0 then ih' else r :: ih') (chunkRows s) := rfl
    rw [e]
    generalize chunkRows s = m
    induction m with
    | nil => exact ih
    | cons r m ihm =>
      intro t h
      have h : t ∈ (bif Nat.beq r 0 then _ else r :: _) := h
      cases h1 : Nat.beq r 0 with
      | true => rw [h1] at h; exact ihm t h
      | false =>
        rw [h1] at h
        rcases List.mem_cons.1 h with rfl | h
        · intro h2; rw [h2] at h1; exact absurd h1 (by decide)
        · exact ihm t h

/-- The empty rows do not change the sum. -/
theorem rowSum_flatMap_chunkRows (c : ℕ → ℤ) (y : ℕ) (l : List ℕ) :
    rowSum c y (l.flatMap chunkRows) = rowSum c y (rowNumbers l) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have e : rowNumbers (s :: l) = List.rec (rowNumbers l)
        (fun r _ ih' => bif Nat.beq r 0 then ih' else r :: ih') (chunkRows s) := rfl
    rw [e, List.flatMap_cons, rowSum_append, ih]
    generalize chunkRows s = m
    induction m with
    | nil => rw [rowSum_nil, zero_add]
    | cons r m ihm =>
      change _ = rowSum c y (bif Nat.beq r 0 then _ else r :: _)
      rw [rowSum_cons, add_assoc, ihm]
      cases h1 : Nat.beq r 0 with
      | true => rw [ite_eq_left (Nat.eq_of_beq_eq_true h1), zero_add]; rfl
      | false => rw [Bool.cond_false, rowSum_cons]

/-- The sum over the rows of one host. -/
theorem rowSum_host (D : Data) (k : Fin 17) (f : List ℤ → ℤ) (y : ℕ) :
    rowSum (fun t => f (coefficients t)) y ((D.B k).flatMap chunkRows) =
      if (k : ℕ) = y / 16 ^ 14 then f (D.coefficientsOf y) -
        (if ∃ u ∈ D.rows k, u.1 = y then 0 else f (D.coefficientsOf y)) else 0 := by
  rw [rowSum_flatMap_chunkRows]
  have h1 : ∀ m : List ℕ, (∀ t ∈ m, t ∈ rowNumbers (D.B k)) →
      (m.map labelledCoefficients).Pairwise (fun u v => u.1 < v.1) →
      rowSum (fun t => f (coefficients t)) y m =
        if ∃ u ∈ m.map labelledCoefficients, u.1 = y then f (D.coefficientsOf y) else 0 := by
    intro m
    induction m with
    | nil => intro _ _; simp [rowSum]
    | cons t m ih =>
      intro hm hp
      rw [List.map_cons, List.pairwise_cons] at hp
      rw [rowSum_cons, ite_eq_right (ne_zero_of_mem_rowNumbers t (hm t List.mem_cons_self)),
        ih (fun t ht => hm t (List.mem_cons_of_mem _ ht)) hp.2]
      by_cases h2 : label t = y
      · have h3 : ¬ ∃ u ∈ m.map labelledCoefficients, u.1 = y := by
          rintro ⟨u, hu, h4⟩
          have : label t < u.1 := hp.1 u hu
          omega
        have h5 : D.coefficientsOf y = coefficients t := by
          rw [← h2]
          exact D.coefficientsOf_row (k := k) (u := labelledCoefficients t)
            (List.mem_map_of_mem (hm t List.mem_cons_self))
        rw [ite_eq_left h2, ite_eq_right h3, ite_eq_left ⟨labelledCoefficients t,
          List.mem_map_of_mem List.mem_cons_self, h2⟩, h5, add_zero]
      · rw [ite_eq_right h2, zero_add]
        refine if_congr ⟨?_, ?_⟩ rfl rfl
        · rintro ⟨u, hu, h3⟩; exact ⟨u, List.mem_cons_of_mem _ hu, h3⟩
        · rintro ⟨u, hu, h3⟩
          rw [List.map_cons] at hu
          rcases List.mem_cons.1 hu with rfl | hu
          · exact absurd h3 h2
          · exact ⟨u, hu, h3⟩
  rw [h1 _ (fun _ h => h) (D.pairwise_rows k)]
  have e : (rowNumbers (D.B k)).map labelledCoefficients = D.rows k := rfl
  rw [e]
  by_cases h2 : ∃ u ∈ D.rows k, u.1 = y
  · obtain ⟨u, hu, h3⟩ := h2
    have h4 := D.host_of_mem_rows hu
    rw [h3] at h4
    rw [ite_eq_left ⟨u, hu, h3⟩, ite_eq_left h4.symm, ite_eq_left ⟨u, hu, h3⟩, sub_zero]
  · rw [ite_eq_right h2, ite_eq_right h2, sub_self, ite_self]

/-- **The sum over all rows of the target** at a label is the function `f` of its coefficients. -/
theorem rowSum_allChunks (D : Data) (f : List ℤ → ℤ) (h0 : f [] = 0) {y : ℕ}
    (hy : y / 16 ^ 14 < 17) :
    rowSum (fun t => f (coefficients t)) y ((allChunks D).flatMap chunkRows) =
      f (D.coefficientsOf y) := by
  have h1 : ∀ m : List (Fin 17),
      rowSum (fun t => f (coefficients t)) y ((m.flatMap D.B).flatMap chunkRows) =
      (m.map fun k => rowSum (fun t => f (coefficients t)) y ((D.B k).flatMap chunkRows)).sum := by
    intro m
    induction m with
    | nil => rfl
    | cons k m ih =>
      rw [List.flatMap_cons, List.flatMap_append, rowSum_append, ih, List.map_cons, List.sum_cons]
  have h2 : ((List.finRange 17).map fun k =>
      rowSum (fun t => f (coefficients t)) y ((D.B k).flatMap chunkRows)).sum =
      ∑ k : Fin 17, rowSum (fun t => f (coefficients t)) y ((D.B k).flatMap chunkRows) := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [allChunks, h1, h2, Fintype.sum_eq_single ⟨y / 16 ^ 14, hy⟩ fun k hk => ?_, rowSum_host,
    ite_eq_left rfl]
  · split_ifs with h3
    · rw [sub_zero]
    · rw [sub_self, D.coefficientsOf_eq_nil, h0]
      intro k u hu h4
      have h5 := D.host_of_mem_rows hu
      rw [h4] at h5
      exact h3 ⟨u, (Fin.ext h5 : (⟨_, hy⟩ : Fin 17) = k) ▸ hu, h4⟩
  · rw [rowSum_host, ite_eq_right fun h => hk (Fin.ext h)]

/-- A marked row has no label outside the vanishing sectors. -/
theorem label_ne_of_zeroMark_ne_zero (D : Data) {y : ℕ} (hy : Relations.zeroLab y = false) :
    ∀ t ∈ (allChunks D).flatMap chunkRows, zeroMark t ≠ 0 → label t ≠ y := by
  intro t ht hm h
  obtain ⟨s, hs, hts⟩ := List.mem_flatMap.1 ht
  obtain ⟨k, -, hs⟩ := List.mem_flatMap.1 hs
  have h0 : t ≠ 0 := fun h => hm (by rw [h]; rfl)
  have h1 := (D.ok k).zero (mem_rowNumbers (List.mem_flatMap.2 ⟨s, hs, hts⟩) h0) hm
  rw [h, hy] at h1
  exact absurd h1 (by simp)

/-- The coefficient of the order `k` in a list, times `-K`, for the orders from `lo` on. -/
def scaledListCoefficient (lo K k : ℕ) (P : List ℤ) : ℤ :=
  if lo ≤ k then -((K : ℤ) * P.getD (k - lo) 0) else 0

/-- The same coefficient, read from a row and from its list. -/
theorem scaledCoefficient_eq_list {lo K k : ℕ} (hk : k < lo + 5) (t : ℕ) :
    scaledCoefficient lo K k t = scaledListCoefficient lo K k (coefficients t) := by
  rw [scaledCoefficient, scaledListCoefficient]
  refine if_congr Iff.rfl ?_ rfl
  have h : k - lo < 5 := by omega
  generalize k - lo = j at h
  interval_cases j <;> rfl

/-- All rows of a list of chunks. -/
theorem rowsBetween_all (l : List ℕ) {q : ℕ} (hq : q = 32 * l.length) :
    rowsBetween l 0 q = l.flatMap chunkRows := by
  have h : (l.flatMap chunkRows).length = 32 * l.length := by
    induction l generalizing q with
    | nil => rfl
    | cons s l ih =>
      rw [List.flatMap_cons, List.length_append, ih rfl, List.length_cons]
      change 32 + _ = _
      ring
  rw [rowsBetween, List.drop_zero, Nat.sub_zero, hq, ← h, List.take_length]

/-- **All remaining rows of the tables**: minus `K` times the target, and the exceptions. -/
theorem ComparedTables.sum_eq_target {α : Type} {es : α → ℕ → List Entry} {stop : α → ℕ}
    {z : ℕ → ℕ → ℤ} {lo K : ℕ} (D : Data) {Ts : List α} {tots : List ℕ} {q : ℕ} {ea : List Entry}
    {et : List ℕ}
    (h : ComparedTables es stop z (scaledCoefficient lo K) (lo + 5) (allChunks D) Ts tots 0 q ea et)
    (hq : q = 32 * (allChunks D).length) {y : ℕ} (hy : y / 16 ^ 14 < 17)
    (hz : Relations.zeroLab y = false) {k : ℕ} (hk : k < lo + 5) :
    ∑ x : Fin Ts.length, ∑ i ∈ Ico (tots.getD x 0) (stop (Ts.get x)),
        entrySum (z k) y (es (Ts.get x) i) =
      scaledListCoefficient lo K k (D.coefficientsOf y) + entrySum (z k) y ea -
        rowSum (scaledCoefficient lo K k) y et := by
  rw [h.eq y hz (label_ne_of_zeroMark_ne_zero D hz) k hk, rowsBetween_all _ hq]
  congr 2
  rw [show scaledCoefficient lo K k = fun t => scaledListCoefficient lo K k (coefficients t)
      from funext fun t => scaledCoefficient_eq_list hk t]
  exact rowSum_allChunks D (scaledListCoefficient lo K k) (by simp [scaledListCoefficient]) hy

end QED.FourLoop.GroupV.RemainingRows
