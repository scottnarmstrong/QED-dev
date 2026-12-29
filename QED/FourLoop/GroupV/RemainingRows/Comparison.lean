/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.ZeroLabels
public import QED.FourLoop.GroupV.TargetRows

/-!
# The remaining rows of a table compared with the stored target

After the relations of a table are used, closing rows remain, each with one label. An *entry*
`(y, v)` is such a row: its label `y` and its packed multiplier `v`. The test `compareRows` goes
through the entries of a table and the stored rows of the target, both with increasing labels:

* a row of the target that is empty, or marked as a label of a vanishing sector, is left out;
* an entry and a row with the same label and matching coefficients cancel;
* everything else has to be the next one in two lists of exceptions, for entries and for rows.

If the test passes, the sums over the entries and over the rows differ by the sums over the
exceptions, at each label outside the vanishing sectors (`entrySum_eq_of_compare`). `ComparedPiece`
says this for consecutive records of a table; neighbouring pieces can be joined.
-/

open Finset
open QED.FourLoop.GroupV.TargetRows

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-- A remaining row of a table: its label and its packed multiplier. -/
abbrev Entry := ℕ × ℕ

/-- The sum over the entries with the label `y`; `z` reads one coefficient of a multiplier. -/
def entrySum (z : ℕ → ℤ) (y : ℕ) (l : List Entry) : ℤ :=
  (l.map fun p => if p.1 = y then z p.2 else 0).sum

/-- The sum over the stored rows of the target with the label `y`; `c` reads one coefficient, and
the number `0` is no row. -/
def rowSum (c : ℕ → ℤ) (y : ℕ) (l : List ℕ) : ℤ :=
  (l.map fun t => if t = 0 then 0 else if label t = y then c t else 0).sum

/-- The sum over the entries with one more entry. -/
theorem entrySum_cons (z y p l) :
    entrySum z y (p :: l) = (if p.1 = y then z p.2 else 0) + entrySum z y l := by simp [entrySum]

/-- The sum over the entries of two lists. -/
theorem entrySum_append (z y l l') :
    entrySum z y (l ++ l') = entrySum z y l + entrySum z y l' := by simp [entrySum]

/-- The sum over the rows with one more row. -/
theorem rowSum_cons (c y t l) :
    rowSum c y (t :: l) = (if t = 0 then 0 else if label t = y then c t else 0) + rowSum c y l := by
  simp [rowSum]

/-- The sum over the rows of two lists. -/
theorem rowSum_append (c y l l') :
    rowSum c y (l ++ l') = rowSum c y l + rowSum c y l' := by simp [rowSum]

/-- The sum over no rows. -/
theorem rowSum_nil (c y) : rowSum c y [] = 0 := rfl

/-! ### The test -/

/-- The next exception among the entries has to be `(y, v)`; the test goes on with `f`. -/
def takeEntry (y v : ℕ) (ea : List Entry) (f : List Entry → Bool) : Bool :=
  List.rec false (fun p l _ => bif Nat.beq p.1 y && Nat.beq p.2 v then f l else false) ea

/-- If the next exception among the rows is `t`, the test goes on with `f`, otherwise the result is
`g`. -/
def takeRow (t : ℕ) (et : List ℕ) (f : List ℕ → Bool) (g : Bool) : Bool :=
  List.rec g (fun p l _ => bif Nat.beq p t then f l else g) et

/-- The test for one entry `(y, v)`; `out` is the test for the entries after it, and `eqv v t`
compares the coefficients. -/
def compareEntry (eqv : ℕ → ℕ → Bool) (y v : ℕ) (out : List ℕ → List Entry → List ℕ → Bool)
    (ts : List ℕ) : List Entry → List ℕ → Bool :=
  List.rec (motive := fun _ => List Entry → List ℕ → Bool)
    (fun ea et => takeEntry y v ea fun ea' => out [] ea' et)
    (fun t ts' ih ea et =>
      bif Nat.beq (zeroMark t) 0 then
        bif Nat.beq (label t) y && !(Nat.beq t 0) then
          bif eqv v t then out ts' ea et
          else takeRow t et (fun et' => takeEntry y v ea fun ea' => out ts' ea' et') false
        else bif Nat.beq t 0 then ih ea et
          else takeRow t et (fun et' => ih ea et')
            (takeEntry y v ea fun ea' => out (t :: ts') ea' et)
      else ih ea et) ts

/-- The test for the rows after the last entry: each of them is empty, marked or an exception. -/
def compareEnd (ts : List ℕ) : List Entry → List ℕ → Bool :=
  List.rec (motive := fun _ => List Entry → List ℕ → Bool) (fun ea et => ea.isEmpty && et.isEmpty)
    (fun t _ ih ea et => bif Nat.beq (zeroMark t) 0 && !(Nat.beq t 0) then
        takeRow t et (fun et' => ih ea et') false
      else ih ea et) ts

/-- **The comparison** of the entries `es` with the rows `ts`, with the exceptions `ea` among the
entries and `et` among the rows. -/
def compareRows (eqv : ℕ → ℕ → Bool) (es : List Entry) : List ℕ → List Entry → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → List Entry → List ℕ → Bool) compareEnd
    (fun e _ ih => compareEntry eqv e.1 e.2 ih) es

section Sound

variable {z c : ℕ → ℤ} {y₀ : ℕ} {eqv : ℕ → ℕ → Bool}

/-- If `takeEntry` passes, the first exception is `(y, v)`, and the test goes on. -/
theorem takeEntry_spec {y v : ℕ} {ea : List Entry} {f : List Entry → Bool}
    (h : takeEntry y v ea f = true) : ∃ l, ea = (y, v) :: l ∧ f l = true := by
  cases ea with
  | nil => exact absurd h (by simp [takeEntry])
  | cons p l =>
    have h : (bif Nat.beq p.1 y && Nat.beq p.2 v then f l else false) = true := h
    cases h1 : (Nat.beq p.1 y && Nat.beq p.2 v) with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      rw [Bool.and_eq_true] at h1
      exact ⟨l, by rw [← Nat.eq_of_beq_eq_true h1.1, ← Nat.eq_of_beq_eq_true h1.2], h⟩

/-- If `takeRow` passes, the first exception is `t` and the test goes on, or the other test
passes. -/
theorem takeRow_spec {t : ℕ} {et : List ℕ} {f : List ℕ → Bool} {g : Bool}
    (h : takeRow t et f g = true) : (∃ l, et = t :: l ∧ f l = true) ∨ g = true := by
  cases et with
  | nil => exact .inr h
  | cons p l =>
    have h : (bif Nat.beq p t then f l else g) = true := h
    cases h1 : Nat.beq p t with
    | false => rw [h1] at h; exact .inr h
    | true => rw [h1] at h; exact .inl ⟨l, by rw [Nat.eq_of_beq_eq_true h1], h⟩

/-- The number `a` is the sum over the rows, plus the exceptions among the entries, minus those
among the rows, at the label `y₀`. -/
def SumsAgree (z c : ℕ → ℤ) (y₀ : ℕ) (a : ℤ) (ts : List ℕ) (ea : List Entry) (et : List ℕ) : Prop :=
  a = rowSum c y₀ ts + entrySum z y₀ ea - rowSum c y₀ et

/-- The test for one entry adds its coefficient at the label `y₀`. -/
theorem sumsAgree_of_compareEntry {y v : ℕ} {a : ℤ} (heq : ∀ v t, eqv v t = true → z v = c t)
    {out : List ℕ → List Entry → List ℕ → Bool}
    (h0 : ∀ ts, (∀ t ∈ ts, zeroMark t ≠ 0 → label t ≠ y₀) → ∀ ea et,
      out ts ea et = true → SumsAgree z c y₀ a ts ea et) :
    ∀ ts, (∀ t ∈ ts, zeroMark t ≠ 0 → label t ≠ y₀) → ∀ ea et,
      compareEntry eqv y v out ts ea et = true →
      SumsAgree z c y₀ ((if y = y₀ then z v else 0) + a) ts ea et := by
  intro ts
  induction ts with
  | nil =>
    intro hm ea et h
    obtain ⟨l, rfl, h1⟩ := takeEntry_spec (f := fun ea' => out [] ea' et) h
    have := h0 [] hm l et h1
    unfold SumsAgree at this ⊢
    rw [entrySum_cons]
    linarith
  | cons t ts ih =>
    intro hm ea et h
    have hm' : ∀ t ∈ ts, zeroMark t ≠ 0 → label t ≠ y₀ := fun t ht =>
        hm t (List.mem_cons_of_mem _ ht)
    have h : (bif Nat.beq (zeroMark t) 0 then
        bif Nat.beq (label t) y && !(Nat.beq t 0) then
          bif eqv v t then out ts ea et
          else takeRow t et (fun et' => takeEntry y v ea fun ea' => out ts ea' et') false
        else bif Nat.beq t 0 then compareEntry eqv y v out ts ea et
          else takeRow t et (fun et' => compareEntry eqv y v out ts ea et')
            (takeEntry y v ea fun ea' => out (t :: ts) ea' et)
      else compareEntry eqv y v out ts ea et) = true := h
    cases h1 : Nat.beq (zeroMark t) 0 with
    | false =>
      rw [h1] at h
      have := ih hm' ea et h
      have h2 : label t ≠ y₀ := hm t List.mem_cons_self fun h3 => by
        rw [h3] at h1; exact absurd h1 (by simp)
      unfold SumsAgree at this ⊢
      rw [rowSum_cons, ite_eq_right h2]
      simpa using this
    | true =>
      rw [h1, Bool.cond_true] at h
      cases h2 : (Nat.beq (label t) y && !(Nat.beq t 0)) with
      | true =>
        rw [h2, Bool.cond_true] at h
        rw [Bool.and_eq_true] at h2
        have h3 := Nat.eq_of_beq_eq_true h2.1
        have h4 : t ≠ 0 := fun h => by rw [h] at h2; exact absurd h2.2 (by simp)
        cases h5 : eqv v t with
        | true =>
          rw [h5] at h
          have := h0 ts hm' ea et h
          unfold SumsAgree at this ⊢
          rw [rowSum_cons, ite_eq_right h4, h3, ← heq v t h5]
          linarith
        | false =>
          rw [h5] at h
          obtain ⟨l, rfl, h6⟩ := (takeRow_spec h).resolve_right (by simp)
          obtain ⟨l', rfl, h7⟩ := takeEntry_spec (f := fun ea' => out ts ea' l) h6
          have := h0 ts hm' l' l h7
          unfold SumsAgree at this ⊢
          rw [rowSum_cons, rowSum_cons, entrySum_cons]
          linarith
      | false =>
        rw [h2, Bool.cond_false] at h
        cases h3 : Nat.beq t 0 with
        | true =>
          rw [h3] at h
          have := ih hm' ea et h
          unfold SumsAgree at this ⊢
          rw [rowSum_cons, ite_eq_left (Nat.eq_of_beq_eq_true h3), zero_add]
          exact this
        | false =>
          rw [h3, Bool.cond_false] at h
          rcases takeRow_spec h with ⟨l, rfl, h6⟩ | h6
          · have := ih hm' ea l h6
            unfold SumsAgree at this ⊢
            rw [rowSum_cons, rowSum_cons]
            linarith
          · obtain ⟨l', rfl, h7⟩ := takeEntry_spec (f := fun ea' => out (t :: ts) ea' et) h6
            have := h0 (t :: ts) hm l' et h7
            unfold SumsAgree at this ⊢
            rw [entrySum_cons]
            linarith

/-- The rows after the last entry are exceptions, or they do not count at the label `y₀`. -/
theorem sumsAgree_of_compareEnd :
    ∀ ts, (∀ t ∈ ts, zeroMark t ≠ 0 → label t ≠ y₀) → ∀ ea et, compareEnd ts ea et = true →
      SumsAgree z c y₀ 0 ts ea et := by
  intro ts
  induction ts with
  | nil =>
    intro _ ea et h
    have h : (ea.isEmpty && et.isEmpty) = true := h
    rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at h
    rw [h.1, h.2]
    simp [SumsAgree, entrySum, rowSum]
  | cons t ts ih =>
    intro hm ea et h
    have hm' : ∀ t ∈ ts, zeroMark t ≠ 0 → label t ≠ y₀ := fun t ht =>
        hm t (List.mem_cons_of_mem _ ht)
    have h : (bif Nat.beq (zeroMark t) 0 && !(Nat.beq t 0) then
        takeRow t et (fun et' => compareEnd ts ea et') false
      else compareEnd ts ea et) = true := h
    cases h1 : (Nat.beq (zeroMark t) 0 && !(Nat.beq t 0)) with
    | true =>
      rw [h1] at h
      obtain ⟨l, rfl, h6⟩ := (takeRow_spec h).resolve_right (by simp)
      have := ih hm' ea l h6
      unfold SumsAgree at this ⊢
      rw [rowSum_cons, rowSum_cons]
      linarith
    | false =>
      rw [h1] at h
      have := ih hm' ea et h
      unfold SumsAgree at this ⊢
      have h2 : (if t = 0 then 0 else if label t = y₀ then c t else 0) = 0 := by
        by_cases h3 : t = 0
        · rw [ite_eq_left h3]
        · rw [ite_eq_right h3, ite_eq_right (hm t List.mem_cons_self fun h4 => ?_)]
          rw [h4] at h1
          have h5 : Nat.beq t 0 = false := by
            cases h6 : Nat.beq t 0 with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true h6) h3
          rw [h5] at h1
          exact absurd h1 (by decide)
      rw [rowSum_cons, h2, zero_add]
      exact this

/-- **What the comparison says**: the sums over the entries and over the rows differ by the
exceptions, at each label that no marked row has. -/
theorem entrySum_eq_of_compare (heq : ∀ v t, eqv v t = true → z v = c t) :
    ∀ (es : List Entry) (ts : List ℕ),
      (∀ t ∈ ts, zeroMark t ≠ 0 → label t ≠ y₀) → ∀ ea et, compareRows eqv es ts ea et = true →
      entrySum z y₀ es = rowSum c y₀ ts + entrySum z y₀ ea - rowSum c y₀ et
  | [], ts, hm, ea, et, h => sumsAgree_of_compareEnd ts hm ea et h
  | e :: es, ts, hm, ea, et, h => by
    rw [entrySum_cons]
    exact sumsAgree_of_compareEntry (y := e.1) (v := e.2) (out := compareRows eqv es) heq
        (entrySum_eq_of_compare heq es) ts hm ea et h

end Sound

/-! ### Labels of vanishing sectors -/

/-- All entries have labels in vanishing sectors. -/
def areZeroLabels (es : List Entry) : Bool :=
  List.rec true (fun e _ ih => bif isZeroLabel e.1 then ih else false) es

/-- Entries with labels in vanishing sectors do not count at the other labels. -/
theorem entrySum_eq_zero_of_areZeroLabels {z : ℕ → ℤ} {y₀ : ℕ} (hy : Relations.zeroLab y₀ = false) :
    ∀ es : List Entry, areZeroLabels es = true → entrySum z y₀ es = 0
  | [], _ => rfl
  | e :: es, h => by
    have h : (bif isZeroLabel e.1 then areZeroLabels es else false) = true := h
    cases h1 : isZeroLabel e.1 with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      rw [entrySum_cons, entrySum_eq_zero_of_areZeroLabels hy es h, ite_eq_right fun h2 => ?_,
          add_zero]
      rw [← h2, zeroLab_of_isZeroLabel h1] at hy
      exact absurd hy (by simp)

/-! ### Pieces of a table -/

/-- The rows `a` to `b - 1` of the target, which is stored with 32 rows in each number of `l`. -/
def rowsBetween (l : List ℕ) (a b : ℕ) : List ℕ := ((l.flatMap chunkRows).drop a).take (b - a)

/-- The rows `a` to `b - 1`, without reading the numbers before the row `a`. -/
def fastRowsBetween (l : List ℕ) (a b : ℕ) : List ℕ :=
  (((l.drop (Nat.div a 32)).flatMap chunkRows).drop (Nat.mod a 32)).take (Nat.sub b a)

/-- If each `f x` has `n` entries, the concatenation without its first `n * q + s` entries is the
one for the list without its first `q` elements, without `s` more entries. -/
theorem drop_flatMap_of_length {f : ℕ → List ℕ} {n : ℕ} (hf : ∀ x, (f x).length = n) :
    ∀ (l : List ℕ) (q s : ℕ), (l.flatMap f).drop (n * q + s) = ((l.drop q).flatMap f).drop s
  | l, 0, s => by simp
  | [], q + 1, s => by simp
  | x :: l, q + 1, s => by
    rw [List.flatMap_cons, List.drop_succ_cons, ← drop_flatMap_of_length hf l q s,
      show n * (q + 1) + s = n + (n * q + s) by ring, ← List.drop_drop,
      List.drop_append_of_le_length (hf x).ge, List.drop_of_length_le (hf x).le, List.nil_append]

/-- Both definitions give the same rows. -/
theorem fastRowsBetween_eq (l : List ℕ) (a b : ℕ) : fastRowsBetween l a b = rowsBetween l a b := by
  have h := drop_flatMap_of_length (f := chunkRows) (n := 32) (fun _ => rfl) l (a / 32) (a % 32)
  rw [Nat.div_add_mod] at h
  unfold rowsBetween fastRowsBetween
  rw [h]
  rfl

/-- The rows from `a` to `b` and from `b` to `d` are the rows from `a` to `d`. -/
theorem rowsBetween_append (l : List ℕ) {a b d : ℕ} (h1 : a ≤ b) (h2 : b ≤ d) :
    rowsBetween l a b ++ rowsBetween l b d = rowsBetween l a d := by
  unfold rowsBetween
  rw [show d - a = (b - a) + (d - b) by omega, List.take_add, List.drop_drop,
    show a + (b - a) = b by omega]

/-- **A compared piece**: the records `a` to `b - 1` of a table and the rows `p` to `q - 1` of the
target agree up to the exceptions `ea` and `et`. The coefficient of the order `k` is read by `z k`
in the table and by `c k` in the target. -/
structure ComparedPiece (es : ℕ → List Entry) (z c : ℕ → ℕ → ℤ) (n : ℕ) (l : List ℕ) (a b p q : ℕ)
    (ea : List Entry) (et : List ℕ) : Prop where
  le : a ≤ b
  le' : p ≤ q
  eq : ∀ y, Relations.zeroLab y = false →
    (∀ t ∈ l.flatMap chunkRows, zeroMark t ≠ 0 → label t ≠ y) → ∀ k < n,
      ∑ i ∈ Ico a b, entrySum (z k) y (es i) =
        rowSum (c k) y (rowsBetween l p q) + entrySum (z k) y ea - rowSum (c k) y et

namespace ComparedPiece

variable {es : ℕ → List Entry} {z c : ℕ → ℕ → ℤ} {n : ℕ} {l : List ℕ} {a b d p q s : ℕ}
    {ea ea' : List Entry} {et et' : List ℕ}

/-- Two neighbouring pieces give one piece. -/
theorem append (h : ComparedPiece es z c n l a b p q ea et)
    (h' : ComparedPiece es z c n l b d q s ea' et') :
    ComparedPiece es z c n l a d p s (ea ++ ea') (et ++ et') where
  le := h.le.trans h'.le
  le' := h.le'.trans h'.le'
  eq y hy hm k hk := by
    rw [← sum_Ico_consecutive _ h.le h'.le, h.eq y hy hm k hk, h'.eq y hy hm k hk,
      ← rowsBetween_append l h.le' h'.le', rowSum_append, entrySum_append, rowSum_append]
    ring

/-- The entries of the records `a` to `a + n - 1`. -/
def recordEntries (es : ℕ → List Entry) (n : ℕ) : ℕ → List Entry :=
  Nat.rec (motive := fun _ => ℕ → List Entry) (fun _ => [])
    (fun _ ih a => List.append (es a) (ih (Nat.succ a))) n

/-- The sum over the entries of consecutive records. -/
theorem entrySum_recordEntries (f : ℕ → ℤ) (y : ℕ) :
    ∀ n a, entrySum f y (recordEntries es n a) = ∑ i ∈ Ico a (a + n), entrySum f y (es i)
  | 0, a => by simp [recordEntries, entrySum]
  | n + 1, a => by
    have h : recordEntries es (n + 1) a = es a ++ recordEntries es n (a + 1) := rfl
    have h1 : a + 1 + n = a + (n + 1) := by ring
    rw [h, entrySum_append, entrySum_recordEntries f y n (a + 1), h1,
      Finset.sum_eq_sum_Ico_succ_bot (show a < a + (n + 1) from Nat.lt_add_of_pos_right n.succ_pos)]

/-- **A piece from its comparison** with the rows of the target. -/
theorem of_compare {eqv : ℕ → ℕ → Bool} (heq : ∀ v t, eqv v t = true → ∀ k < n, z k v = c k t)
    (hab : Nat.ble a b = true) (hpq : Nat.ble p q = true)
    (h : compareRows eqv (recordEntries es (Nat.sub b a) a) (fastRowsBetween l p q) ea et = true) :
    ComparedPiece es z c n l a b p q ea et where
  le := Nat.le_of_ble_eq_true hab
  le' := Nat.le_of_ble_eq_true hpq
  eq y hy hm k hk := by
    have hab := Nat.le_of_ble_eq_true hab
    have h1 := entrySum_eq_of_compare (z := z k) (c := c k) (y₀ := y) (fun v t h => heq v t h k hk)
        _ _ (fun t ht => hm t ?_) ea et h
    · have e : a + Nat.sub b a = b := Nat.add_sub_cancel' hab
      rwa [entrySum_recordEntries, e, fastRowsBetween_eq] at h1
    · rw [fastRowsBetween_eq] at ht
      exact List.mem_of_mem_drop (List.mem_of_mem_take ht)

/-- **A piece with labels in vanishing sectors** needs no rows of the target. -/
theorem of_areZeroLabels (hab : Nat.ble a b = true)
    (h : areZeroLabels (recordEntries es (Nat.sub b a) a) = true) :
    ComparedPiece es z c n l a b p p [] [] where
  le := Nat.le_of_ble_eq_true hab
  le' := le_rfl
  eq y hy hm k hk := by
    have hab := Nat.le_of_ble_eq_true hab
    have h1 := entrySum_eq_zero_of_areZeroLabels (z := z k) hy _ h
    have e : a + Nat.sub b a = b := Nat.add_sub_cancel' hab
    rw [entrySum_recordEntries, e] at h1
    rw [h1]
    simp [rowsBetween, rowSum, entrySum]

end ComparedPiece

end QED.FourLoop.GroupV.RemainingRows
