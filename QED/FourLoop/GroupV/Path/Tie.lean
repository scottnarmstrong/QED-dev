/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.ReplaySound
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Subperm

/-!
# The columns and the rows of the relations have the same entries

A relation number `r` is stored as a row `rows r`, a list of coefficients with labels. The columns
`cols` store the same entries once more, sorted by label: a column is (number of the label, list of
coefficients with the numbers of the relations, places of the entries in the rows). Entries of a
column with numbers from `R` on are something else and are skipped. The test reads each entry of the
columns once and finds it in its row; at the end it compares the number of the entries with the
number of all terms of the rows.

* `colsSound`: a sum over the entries of a relation can be taken over the columns or over the row;
* `checkColumns_append`: the columns can be tested in parts.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (force force_eq rec_eq)

namespace QED.FourLoop.GroupV.Path

/-- Two coefficients have the same terms in the same order. -/
noncomputable def shortPolyEq (a : ShortPoly) : ShortPoly → Bool :=
  ShortPoly.rec (motive := fun _ => ShortPoly → Bool) (fun b => ShortPoly.rec true (fun _ _ _ _ _ =>
      false) b)
    (fun r i j _ ih b => ShortPoly.rec false (fun r' i' j' l' _ => cif Nat.beq r r' then cif Nat.beq
        i i' then
      cif Nat.beq j j' then ih l' else false else false else false) b) a

/-- `K` at the term with the place `s`, or `false`. -/
noncomputable def termAt (l : ShortTerms) : ℕ → (ShortPoly → Label → Bool) → Bool :=
  ShortTerms.rec (motive := fun _ => ℕ → (ShortPoly → Label → Bool) → Bool) (fun _ _ => false)
    (fun L _ ih s K => cif Nat.beq s 0 then K (.c 1 0 0 .z) L else ih (Nat.pred s) K)
    (fun k L _ ih s K => cif Nat.beq s 0 then K k L else ih (Nat.pred s) K) l

/-- One entry of the column of the label `l`: relation `r`, coefficient `k`. The relation is not
below `lo`, and the row has this entry at the next place. `n` counts the entries. -/
noncomputable def entry (rows : ℕ → ShortTerms) (R l : ℕ) (k : ShortPoly) (r : ℕ) (ih : ℕ → List ℕ →
    ℕ → Bool)
    (lo : ℕ) (ps : List ℕ) (n : ℕ) : Bool :=
  cif Nat.ble R r then ih lo ps n else cif Nat.ble lo r then
    List.rec (motive := fun _ => Bool) false (fun s ps _ =>
      cif termAt (rows r) s (fun k' L => cif Nat.beq L.id l then shortPolyEq k k' else false) then
        force (Nat.succ n) (ih (Nat.succ r) ps) else false) ps
    else false

/-- The entries of the column of the label `l`; `K` gets the number of entries. -/
noncomputable def checkColumn (rows : ℕ → ShortTerms) (R l : ℕ) (K : ℕ → Bool) (c : ShortTerms) : ℕ
    → List ℕ → ℕ → Bool :=
  ShortTerms.rec (motive := fun _ => ℕ → List ℕ → ℕ → Bool) (fun _ _ n => K n)
    (fun L _ ih => entry rows R l (.c 1 0 0 .z) L.id ih) (fun k L _ ih => entry rows R l k L.id ih)
        c

/-- All columns; the numbers of their labels increase and are not below `lo`. At the end the number
of the entries is `entryCount`. -/
noncomputable def checkColumns (rows : ℕ → ShortTerms) (R entryCount : ℕ) (cols : List
    (ℕ × ShortTerms × List ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ n => Nat.beq n entryCount)
    (fun c _ ih lo n => cif Nat.ble lo c.1 then checkColumn rows R c.1 (ih (Nat.succ c.1)) c.2.1 0
        c.2.2 n else false)
    cols

/-- The number of terms. -/
noncomputable def termCount (l : ShortTerms) : ℕ := ShortTerms.rec 0 (fun _ _ s => Nat.succ s)
    (fun _ _ _ s => Nat.succ s) l

/-- The number of the entries in the first `R` rows, plus `n`. -/
noncomputable def entryCount (rows : ℕ → ShortTerms) (R : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => n) (fun r ih n =>
      force (Nat.add n (termCount (rows r))) ih) R

/-- **Rows and columns have the same entries**, so a sum over the entries of the relation `r` can be
taken over the columns or over the row. -/
def ColsSound : Prop := ∀ (rows : ℕ → ShortTerms) (R : ℕ) (cols : List (ℕ × ShortTerms × List ℕ)),
  checkColumns rows R (entryCount rows R 0) cols 0 0 = true → ∀ (F : ShortPoly → ℕ → ℂ), ∀ r < R,
    (cols.map fun c => (c.2.1.list.map fun u => if u.2.id = r then F u.1 c.1 else 0).sum).sum =
      ((rows r).list.map fun u => F u.1 u.2.id).sum

/-! ### Equations for the certificate checks -/

/-- `termAt` of the empty list. -/
theorem termAt_zero (s : ℕ) (K : ShortPoly → Label → Bool) : termAt .z s K = false := rfl

/-- `termAt` of a label without coefficient. -/
theorem termAt_one (L : Label) (t : ShortTerms) (s : ℕ) (K : ShortPoly → Label → Bool) :
    termAt (.o L t) s K =
      (cif Nat.beq s 0 then K (.c 1 0 0 .z) L else termAt t (Nat.pred s) K) := rfl

/-- `termAt` of a label with a coefficient. -/
theorem termAt_coeff (k : ShortPoly) (L : Label) (t : ShortTerms) (s : ℕ) (K : ShortPoly → Label →
    Bool) :
    termAt (.c k L t) s K =
      (cif Nat.beq s 0 then K k L else termAt t (Nat.pred s) K) := rfl

/-- `entry` as a lookup in a list. -/
theorem entry_eq (rows : ℕ → ShortTerms) (R l : ℕ) (k : ShortPoly) (r : ℕ)
    (ih : ℕ → List ℕ → ℕ → Bool) (lo : ℕ) (places : List ℕ) (n : ℕ) :
    entry rows R l k r ih lo places n =
      if R ≤ r then ih lo places n else if lo ≤ r then
        match places with
        | [] => false
        | s :: rest =>
          if termAt (rows r) s (fun k' L => cif Nat.beq L.id l then shortPolyEq k k' else false) =
              true
          then ih (r + 1) rest (n + 1) else false
      else false := by
  cases places <;> simp only [entry, rec_eq, Nat.ble_eq, force_eq]

/-- The test of a column at the end of the list. -/
theorem checkColumn_zero (rows : ℕ → ShortTerms) (R l : ℕ) (K : ℕ → Bool)
    (lo : ℕ) (places : List ℕ) (n : ℕ) : checkColumn rows R l K .z lo places n = K n := rfl

/-- The test of a column for a label without coefficient. -/
theorem checkColumn_one (rows : ℕ → ShortTerms) (R l : ℕ) (K : ℕ → Bool) (L : Label)
    (t : ShortTerms) :
    checkColumn rows R l K (.o L t) = entry rows R l (.c 1 0 0 .z) L.id (checkColumn rows R l K
        t) := rfl

/-- The test of a column for a label with a coefficient. -/
theorem checkColumn_coeff (rows : ℕ → ShortTerms) (R l : ℕ) (K : ℕ → Bool) (k : ShortPoly)
    (L : Label)
    (t : ShortTerms) : checkColumn rows R l K (.c k L t) = entry rows R l k L.id (checkColumn rows R
        l K t) := rfl

/-- The test of no columns. -/
theorem checkColumns_nil (rows : ℕ → ShortTerms) (R count lo n : ℕ) :
    checkColumns rows R count [] lo n = Nat.beq n count := rfl

/-- The test of one more column. -/
theorem checkColumns_cons (rows : ℕ → ShortTerms) (R count lo n : ℕ) (c : ℕ × ShortTerms × List ℕ)
    (cs : List (ℕ × ShortTerms × List ℕ)) :
    checkColumns rows R count (c :: cs) lo n =
      (cif Nat.ble lo c.1 then
        checkColumn rows R c.1 (checkColumns rows R count cs (c.1 + 1)) c.2.1 0 c.2.2 n else
            false) := rfl

/-- The number of entries of no rows. -/
theorem entryCount_zero (rows : ℕ → ShortTerms) (n : ℕ) : entryCount rows 0 n = n := rfl

/-- The number of entries of one more row. -/
theorem entryCount_succ (rows : ℕ → ShortTerms) (r n : ℕ) :
    entryCount rows (r + 1) n = force (n + termCount (rows r)) (entryCount rows r) := rfl

/-! ### Row lookups -/

/-- The coefficient check tests structural equality. -/
theorem shortPolyEq_eq_true (a b : ShortPoly) : shortPolyEq a b = true ↔ a = b := by
  induction a generalizing b with
  | z => cases b <;> simp [shortPolyEq]
  | c r i j a ih =>
    cases b with
    | z => simp [shortPolyEq]
    | c r' i' j' b =>
      have step : shortPolyEq (.c r i j a) (.c r' i' j' b) =
          (cif Nat.beq r r' then cif Nat.beq i i' then cif Nat.beq j j' then
            shortPolyEq a b else false else false else false) := rfl
      rw [step]
      simp only [rec_eq, Nat.beq_eq, Bool.ite_false_right, Bool.and_eq_true,
        decide_eq_true_eq, ih, ShortPoly.c.injEq]

/-- The certificate lookup applies its test to the indexed list term. -/
theorem termAt_eq_getElem (t : ShortTerms) (s : ℕ) (K : ShortPoly → Label → Bool) :
    termAt t s K = (t.list[s]?).elim false (fun u => K u.1 u.2) := by
  induction t generalizing s with
  | z => simp [termAt_zero, ShortTerms.list]
  | o L t ih => cases s <;> simp [termAt_one, rec_eq, ShortTerms.list, ih]
  | c k L t ih => cases s <;> simp [termAt_coeff, rec_eq, ShortTerms.list, ih]

/-- A successful entry lookup identifies a row term with the given coefficient and label ID. -/
theorem termAt_hit {t : ShortTerms} {s l : ℕ} {k : ShortPoly}
    (h : termAt t s (fun k' L => cif Nat.beq L.id l then shortPolyEq k k' else false) = true) :
    ∃ L : Label, t.list[s]? = some (k, L) ∧ L.id = l := by
  rw [termAt_eq_getElem] at h
  generalize t.list[s]? = hit at h ⊢
  cases hit with
  | none => cases h
  | some u =>
    obtain ⟨k', L⟩ := u
    change (cif Nat.beq L.id l then shortPolyEq k k' else false) = true at h
    simp only [rec_eq, Nat.beq_eq, Bool.ite_false_right,
      Bool.and_eq_true, decide_eq_true_eq, shortPolyEq_eq_true] at h
    obtain ⟨hlabel, rfl⟩ := h
    exact ⟨L, rfl, hlabel⟩

/-- A row position consists of a relation index and the place within that row. -/
def rowTerm (rows : ℕ → ShortTerms) (p : ℕ × ℕ) : Option (ShortPoly × Label) :=
  (rows p.1).list[p.2]?

/-- A row position contributes only to the sum for its own relation. -/
noncomputable def rowValue (rows : ℕ → ShortTerms) (F : ShortPoly → ℕ → ℂ) (r : ℕ) (p : ℕ × ℕ) :
    ℂ :=
  if p.1 = r then (rowTerm rows p).elim 0 (fun u => F u.1 u.2.id) else 0

/-- The sum over the entries of a column. -/
noncomputable def columnSum (F : ShortPoly → ℕ → ℂ) (r l : ℕ) (terms : List (ShortPoly × Label)) :
    ℂ :=
  (terms.map fun u => if u.2.id = r then F u.1 l else 0).sum

/-- The sum over the entries of all columns. -/
noncomputable def columnsSum (F : ShortPoly → ℕ → ℂ) (r : ℕ)
    (cols : List (ℕ × ShortTerms × List ℕ)) : ℂ :=
  (cols.map fun c => columnSum F r c.1 c.2.1.list).sum

/-! ### Positions certified by the columns -/

/-- The positions from one column match its label, account for its count, and preserve its sum. -/
def ColumnWitness (rows : ℕ → ShortTerms) (R l lo : ℕ) (K : ℕ → Bool)
    (terms : List (ShortPoly × Label)) (n : ℕ) : Prop :=
  ∃ picked : List (ℕ × ℕ),
    K (n + picked.length) = true ∧ picked.Nodup ∧
    (∀ p ∈ picked, p.1 < R ∧ lo ≤ p.1 ∧ ∃ u, rowTerm rows p = some u ∧ u.2.id = l) ∧
    ∀ (F : ShortPoly → ℕ → ℂ) r, r < R → columnSum F r l terms = (picked.map (rowValue rows F
        r)).sum

/-- An in-range entry adds one matching position, and a skipped entry contributes zero. -/
theorem entry_positions {rows : ℕ → ShortTerms} {R l : ℕ} {K : ℕ → Bool} {k : ShortPoly} {L : Label}
    {tail : List (ShortPoly × Label)} {ih : ℕ → List ℕ → ℕ → Bool} {lo : ℕ} {places : List ℕ}
        {n : ℕ}
    (tail_sound : ∀ lo places n, ih lo places n = true → ColumnWitness rows R l lo K tail n)
    (h : entry rows R l k L.id ih lo places n = true) :
    ColumnWitness rows R l lo K ((k, L) :: tail) n := by
  rw [entry_eq] at h
  split at h
  · rename_i hskip
    obtain ⟨picked, hcount, hnodup, hmatch, hsum⟩ := tail_sound lo places n h
    refine ⟨picked, hcount, hnodup, hmatch, ?_⟩
    intro F r hr
    have hne : L.id ≠ r := by omega
    simpa [columnSum, hne] using hsum F r hr
  · rename_i hkeep
    split at h
    · rename_i hlo
      cases places with
      | nil => cases h
      | cons s places =>
        simp only [Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hcheck, htail⟩ := h
        obtain ⟨L', hterm, hlabel⟩ := termAt_hit hcheck
        obtain ⟨picked, hcount, hnodup, hmatch, hsum⟩ := tail_sound (L.id + 1) places (n + 1) htail
        let p : ℕ × ℕ := (L.id, s)
        have hp : rowTerm rows p = some (k, L') := hterm
        refine ⟨p :: picked, ?_, ?_, ?_, ?_⟩
        · have hlen : n + (p :: picked).length = n + 1 + picked.length := by
            simp only [List.length_cons]
            omega
          rwa [hlen]
        · refine List.nodup_cons.mpr ⟨?_, hnodup⟩
          intro hmem
          have hnext := (hmatch p hmem).2.1
          change L.id + 1 ≤ L.id at hnext
          omega
        · intro q hq
          rcases List.mem_cons.mp hq with heq | hq
          · subst q
            exact ⟨Nat.lt_of_not_ge hkeep, hlo, (k, L'), hp, hlabel⟩
          · obtain ⟨hqR, hqlow, u, hu, hul⟩ := hmatch q hq
            exact ⟨hqR, by omega, u, hu, hul⟩
        · intro F r hr
          have hvalue : rowValue rows F r p = if L.id = r then F k l else 0 := by
            unfold rowValue
            rw [hp]
            simp [p, hlabel]
          simp only [columnSum, List.map_cons, List.sum_cons, hvalue]
          exact congrArg (fun z => (if L.id = r then F k l else 0) + z) (hsum F r hr)
    · cases h

/-- An accepted column supplies distinct matching row positions. -/
theorem checkColumn_positions {rows : ℕ → ShortTerms} {R l : ℕ} {K : ℕ → Bool} {c : ShortTerms}
    {lo : ℕ} {places : List ℕ} {n : ℕ} (h : checkColumn rows R l K c lo places n = true) :
    ColumnWitness rows R l lo K c.list n := by
  induction c generalizing lo places n with
  | z =>
    refine ⟨[], ?_, List.nodup_nil, by simp, by simp [columnSum, ShortTerms.list]⟩
    simpa only [List.length_nil, Nat.add_zero, checkColumn_zero] using h
  | o L t ih =>
    rw [checkColumn_one] at h
    exact entry_positions (L := L) (tail := t.list)
      (fun lo places n ht => ih (lo := lo) (places := places) (n := n) ht) h
  | c k L t ih =>
    rw [checkColumn_coeff] at h
    exact entry_positions (L := L) (tail := t.list)
      (fun lo places n ht => ih (lo := lo) (places := places) (n := n) ht) h

/-- Strictly increasing column labels keep the positions of different columns disjoint. -/
theorem checkColumns_positions {rows : ℕ → ShortTerms} {R count : ℕ} {cols : List (ℕ × ShortTerms ×
    List ℕ)}
    {lo n : ℕ} (h : checkColumns rows R count cols lo n = true) :
    ∃ picked : List (ℕ × ℕ),
      n + picked.length = count ∧ picked.Nodup ∧
      (∀ p ∈ picked, p.1 < R ∧ ∃ u, rowTerm rows p = some u ∧ lo ≤ u.2.id) ∧
      ∀ (F : ShortPoly → ℕ → ℂ) r, r < R → columnsSum F r cols = (picked.map (rowValue rows F
          r)).sum := by
  induction cols generalizing lo n with
  | nil =>
    refine ⟨[], ?_, List.nodup_nil, by simp, by simp [columnsSum]⟩
    simpa only [List.length_nil, Nat.add_zero, checkColumns_nil, Nat.beq_eq] using h
  | cons c cs ih =>
    simp only [checkColumns_cons, rec_eq, Nat.ble_eq] at h
    split at h
    · rename_i hl
      obtain ⟨first, htail, hnodup₁, hmatch₁, hsum₁⟩ := checkColumn_positions h
      obtain ⟨rest, hcount, hnodup₂, hmatch₂, hsum₂⟩ := ih htail
      refine ⟨first ++ rest, ?_, ?_, ?_, ?_⟩
      · simpa only [List.length_append, Nat.add_assoc] using hcount
      · refine List.nodup_append.mpr ⟨hnodup₁, hnodup₂, ?_⟩
        intro p hp q hq heq
        subst q
        obtain ⟨_, _, u, hu, hul⟩ := hmatch₁ p hp
        obtain ⟨_, v, hv, hvl⟩ := hmatch₂ p hq
        have huv : u = v := Option.some.inj (hu.symm.trans hv)
        subst v
        omega
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨hpR, _, u, hu, hul⟩ := hmatch₁ p hp
          exact ⟨hpR, u, hu, by omega⟩
        · obtain ⟨hpR, u, hu, hul⟩ := hmatch₂ p hp
          exact ⟨hpR, u, hu, by omega⟩
      · intro F r hr
        simp only [columnsSum, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        exact congrArg₂ (· + ·) (hsum₁ F r hr) (hsum₂ F r hr)
    · cases h

/-! ### Enumeration of the row positions -/

/-- The places of the entries of one row. -/
def positionsInRow (rows : ℕ → ShortTerms) (r : ℕ) : List (ℕ × ℕ) :=
  (rows r).list.zipIdx.map fun u => (r, u.2)

/-- The places of the entries of all rows. -/
def allPositions (rows : ℕ → ShortTerms) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | r + 1 => allPositions rows r ++ positionsInRow rows r

/-- A successful lookup in the first `R` rows belongs to the enumeration. -/
theorem mem_allPositions {rows : ℕ → ShortTerms} {R : ℕ} {p : ℕ × ℕ} {u : ShortPoly × Label}
    (hr : p.1 < R) (hterm : rowTerm rows p = some u) : p ∈ allPositions rows R := by
  induction R with
  | zero => omega
  | succ R ih =>
    rw [allPositions, List.mem_append]
    by_cases h : p.1 < R
    · exact Or.inl (ih h)
    · have heq : R = p.1 := by omega
      subst R
      exact Or.inr (List.mem_map.mpr ⟨(u, p.2), List.mk_mem_zipIdx_iff_getElem?.mpr hterm, rfl⟩)

/-- The packed length counts the terms in the list. -/
theorem termCount_eq_length (t : ShortTerms) : termCount t = t.list.length := by
  induction t with
  | z => rfl
  | o L t ih => exact congrArg Nat.succ ih
  | c k L t ih => exact congrArg Nat.succ ih

/-- The checker totals the number of enumerated positions. -/
theorem entryCount_eq_length (rows : ℕ → ShortTerms) (R n : ℕ) :
    entryCount rows R n = n + (allPositions rows R).length := by
  induction R generalizing n with
  | zero => simp [entryCount_zero, allPositions]
  | succ R ih =>
    rw [entryCount_succ, force_eq, ih, allPositions, List.length_append]
    simp only [positionsInRow, List.length_map, List.length_zipIdx, termCount_eq_length]
    omega

/-- Summing the tagged positions of the selected row gives the ordinary row sum. -/
theorem sum_positionsInRow (rows : ℕ → ShortTerms) (F : ShortPoly → ℕ → ℂ) (r i : ℕ) :
    ((positionsInRow rows i).map (rowValue rows F r)).sum =
      if i = r then ((rows i).list.map fun u => F u.1 u.2.id).sum else 0 := by
  rw [positionsInRow, List.map_map]
  by_cases h : i = r
  · subst i
    rw [ite_eq_left rfl]
    calc
      _ = (((rows r).list.zipIdx.map Prod.fst).map (fun u => F u.1 u.2.id)).sum := by
        rw [List.map_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro u hu
        have hterm := List.mem_zipIdx_iff_getElem?.mp hu
        simp [rowValue, rowTerm, hterm]
      _ = _ := by rw [List.zipIdx_map_fst]
  · rw [ite_eq_right h]
    apply List.sum_eq_zero
    intro value hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    simp [rowValue, h]

/-- In the full enumeration, only the selected row contributes. -/
theorem sum_allPositions (rows : ℕ → ShortTerms) (F : ShortPoly → ℕ → ℂ) (r R : ℕ) :
    ((allPositions rows R).map (rowValue rows F r)).sum =
      if r < R then ((rows r).list.map fun u => F u.1 u.2.id).sum else 0 := by
  induction R with
  | zero => simp [allPositions]
  | succ R ih =>
    rw [allPositions, List.map_append, List.sum_append, ih, sum_positionsInRow]
    by_cases hr : r < R
    · have hne : R ≠ r := by omega
      simp [hr, hne, Nat.lt_succ_of_lt hr]
    · by_cases heq : R = r
      · subst r
        simp
      · have hge : ¬ r < R + 1 := by omega
        simp [hr, heq, hge]

/-- The accepted positions are a permutation of the row positions, so their sums agree. -/
theorem colsSound : ColsSound := by
  intro rows R cols h F r hr
  obtain ⟨picked, hcount, hnodup, hmatch, hsum⟩ := checkColumns_positions h
  have hsub : picked ⊆ allPositions rows R := by
    intro p hp
    obtain ⟨hpR, u, hu, _⟩ := hmatch p hp
    exact mem_allPositions hpR hu
  have hlen : picked.length = (allPositions rows R).length := by
    simpa only [entryCount_eq_length, Nat.zero_add] using hcount
  have hperm : picked.Perm (allPositions rows R) :=
    (hnodup.subperm hsub).perm_of_length_le hlen.ge
  change columnsSum F r cols = _
  calc
    _ = (picked.map (rowValue rows F r)).sum := hsum F r hr
    _ = ((allPositions rows R).map (rowValue rows F r)).sum := (hperm.map _).sum_eq
    _ = _ := by rw [sum_allPositions, ite_eq_left hr]

/-! ### The columns in parts -/

/-- What follows a column can be replaced by a weaker test. -/
theorem checkColumn_mono {rows : ℕ → ShortTerms} {R l : ℕ} {K K' : ℕ → Bool}
    (h : ∀ n, K n = true → K' n = true) : ∀ {c : ShortTerms} {lo : ℕ} {places : List ℕ} {n : ℕ},
      checkColumn rows R l K c lo places n = true →
        checkColumn rows R l K' c lo places n = true := by
  have key {k : ShortPoly} {r : ℕ} {f f' : ℕ → List ℕ → ℕ → Bool}
      (H : ∀ lo places n, f lo places n = true → f' lo places n = true) (lo places n)
      (h : entry rows R l k r f lo places n = true) : entry rows R l k r f' lo places n = true := by
    rw [entry_eq] at h ⊢
    split_ifs at h ⊢
    · exact H _ _ _ h
    · cases places with
      | nil => exact h
      | cons s places =>
        dsimp only at h ⊢
        split_ifs at h ⊢
        exact H _ _ _ h
  intro c
  induction c with
  | z => exact fun h1 => h _ h1
  | o L t ih | c k L t ih =>
    exact fun {lo places n} => key (r := L.id) (f := checkColumn rows R l K t)
      (f' := checkColumn rows R l K' t) (fun _ _ _ => ih) lo places n

/-- **Two parts of the columns together.** The first part has the numbers below `m` and uses the
entries up to `p`; the second part begins with the number `m`. -/
theorem checkColumns_append {rows : ℕ → ShortTerms} {R p q m : ℕ}
    {B : List (ℕ × ShortTerms × List ℕ)} (hB : checkColumns rows R q B m p = true) :
    ∀ {A : List (ℕ × ShortTerms × List ℕ)} {lo n : ℕ}, lo ≤ m → (∀ c ∈ A, c.1 < m) →
      checkColumns rows R p A lo n = true → checkColumns rows R q (A ++ B) lo n = true
  | [], lo, n, h, _, h1 => by
    obtain rfl : n = p := Nat.eq_of_beq_eq_true h1
    cases B with
    | nil => exact hB
    | cons c B =>
      rw [List.nil_append, checkColumns_cons]
      simp only [checkColumns_cons, rec_eq, Nat.ble_eq] at hB ⊢
      split_ifs at hB with h2
      rw [ite_eq_left (h.trans h2)]
      exact hB
  | c :: A, lo, n, h, h2, h1 => by
    rw [List.cons_append]
    simp only [checkColumns_cons, rec_eq, Nat.ble_eq] at h1 ⊢
    split_ifs at h1 with h3
    rw [ite_eq_left h3]
    exact checkColumn_mono (fun n h4 => checkColumns_append hB
      (h2 c List.mem_cons_self) (fun c' h' => h2 c' (List.mem_cons_of_mem _ h')) h4) h1

end QED.FourLoop.GroupV.Path

end
