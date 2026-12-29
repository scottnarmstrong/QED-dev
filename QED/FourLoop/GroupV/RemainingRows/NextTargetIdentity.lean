/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HostTarget
public import QED.FourLoop.GroupV.NextTable
public import QED.FourLoop.GroupV.TableReduction
public import QED.FourLoop.GroupV.RemainingRows.TargetIdentity
public import QED.FourLoop.GroupV.RemainingRows.NextFinalTest
public import QED.FourLoop.GroupV.RemainingRows.NextRemainingRecords

/-!
# A stored target and one table with the orders -19 to 4

The remaining rows of a table in the format `Relations.Next` are compared with the rows of a stored
target `D`. The exceptions, together with the final integrals, pass the final test
(`RemainingTestsNext`). Then the target is, in each order, the sum of the numbers of the table and
of the final integrals (`exists_nextTab_of_tests`).
-/

open Finset
open QED.FourLoop.GroupV.TargetRows
open QED.FourLoop.GroupV.Relations (JoinFile JoinTable LabOk)

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

namespace Next

/-! ### The pieces of a table -/

/-- The records `a` to `b - 1` of the table `T` agree with the rows `p` to `q - 1` of the target `D`
up to the exceptions `ea` and `et`; `K` is the common denominator of the table. -/
abbrev Piece (D : Data) (K : ℕ) (T : JoinTable) (a b p q : ℕ) (ea : List Entry) (et : List ℕ) :
    Prop :=
  ComparedPiece (tableRecords T) (fun k v => Relations.Next.zd v k) (scaledCoefficient 19 K) 24
    (allChunks D) a b p q ea et

/-- The records `a` to `b - 1` and `a'` to `b' - 1` of the table `T` agree with the rows `p` to
`q - 1` of the target `D` up to the exceptions `ea` and `et` and the queue `P`. -/
abbrev Blocks (D : Data) (K : ℕ) (T : JoinTable) (a b a' b' p q : ℕ) (ea : List Entry)
    (et P : List ℕ) : Prop :=
  ComparedBlocks (tableRecords T) (fun k v => Relations.Next.zd v k) (scaledCoefficient 19 K) 24
    (allChunks D) a b a' b' p q ea et P

/-- **The tests of one step**: the records `b` to `d - 1` of the first block against the rows `q` to
`s - 1`, then the records `b'` to `d' - 1` of the second block against the queue `P` and the rows
`et₁` that were left. The rows `X` become exceptions, and `P'` is the new queue. -/
structure StepTests (D : Data) (K : ℕ) (T : JoinTable) (b d b' d' q s : ℕ) (P et₁ X P' : List ℕ)
    (ea₁ ea₂ : List Entry) : Prop where
  records : Nat.ble b d = true
  records' : Nat.ble b' d' = true
  rows : Nat.ble q s = true
  first : compareRows (matchesRowNext K)
    (ComparedPiece.recordEntries (tableRecords T) (Nat.sub d b) b)
    (fastRowsBetween (allChunks D) q s) ea₁ et₁ = true
  noMark : haveNoMark (List.append P et₁) = true
  second : compareRows (matchesRowNext K)
    (ComparedPiece.recordEntries (tableRecords T) (Nat.sub d' b') b') (List.append P et₁) ea₂
    (List.append X P') = true

variable {D : Data} {K : ℕ} {T : JoinTable} {a b d a' b' d' p q s : ℕ}
  {ea ea' ea₁ ea₂ : List Entry} {et et' P X et₁ P' : List ℕ}

/-- At the beginning nothing is compared. -/
theorem Blocks.start (D : Data) (K : ℕ) (T : JoinTable) (a a' p : ℕ) :
    Blocks D K T a a a' a' p p [] [] [] := ComparedBlocks.start a a' p

/-- One step whose tests hold. -/
theorem Blocks.step (hK : IsDenominatorNext K) (h : Blocks D K T a b a' b' p q ea et P)
    (t : StepTests D K T b d b' d' q s P et₁ X P' ea₁ ea₂) :
    Blocks D K T a d a' d' p s (List.append ea (List.append ea₁ ea₂)) (List.append et X) P' :=
  ComparedBlocks.step (zd_eq_of_matchesRowNext hK) h t.records t.records' t.rows t.first t.noMark
    t.second

/-- Both blocks are done: they are one piece, and the queue belongs to the exceptions. -/
theorem Blocks.toPiece (h : Blocks D K T a b b d p q ea et P) :
    Piece D K T a d p q ea (List.append et P) := ComparedBlocks.toComparedPiece h

/-- A piece from the comparison of the entries of the records `a` to `b - 1` with the rows `p` to
`q - 1` of the target; `ea` and `et` are the exceptions on the two sides. -/
theorem Piece.of_compare (hK : IsDenominatorNext K) (hab : Nat.ble a b = true)
    (hpq : Nat.ble p q = true)
    (h : compareRows (matchesRowNext K)
      (ComparedPiece.recordEntries (tableRecords T) (Nat.sub b a) a)
      (fastRowsBetween (allChunks D) p q) ea et = true) : Piece D K T a b p q ea et :=
  ComparedPiece.of_compare (zd_eq_of_matchesRowNext hK) hab hpq h

/-- A piece whose labels belong to vanishing sectors. -/
theorem Piece.of_areZeroLabels (hab : Nat.ble a b = true)
    (h : areZeroLabels (ComparedPiece.recordEntries (tableRecords T) (Nat.sub b a) a) = true) :
    Piece D K T a b p p [] [] := ComparedPiece.of_areZeroLabels hab h

/-- Two neighbouring pieces. -/
theorem Piece.append (h : Piece D K T a b p q ea et) (h' : Piece D K T b d q s ea' et') :
    Piece D K T a d p s (List.append ea ea') (List.append et et') := ComparedPiece.append h h'

/-- The tables `Ts`, from the records `tots` on, agree with the rows `p` to `q - 1` of the target
`D` up to the exceptions `ea` and `et`. -/
abbrev Tables (D : Data) (K : ℕ) (Ts : List JoinTable) (tots : List ℕ) (p q : ℕ) (ea : List Entry)
    (et : List ℕ) : Prop :=
  ComparedTables tableRecords JoinTable.stop (fun k v => Relations.Next.zd v k)
    (scaledCoefficient 19 K) 24 (allChunks D) Ts tots p q ea et

/-- No tables and no rows. -/
theorem Tables.nil (D : Data) (K p : ℕ) : Tables D K [] [] p p [] [] := ComparedTables.nil p

/-- One more table before the others. -/
theorem Tables.cons {Ts : List JoinTable} {tots : List ℕ} (h : Piece D K T a T.stop p q ea et)
    (h' : Tables D K Ts tots q s ea' et') :
    Tables D K (T :: Ts) (a :: tots) p s (ea ++ ea') (et ++ et') := ComparedTables.cons h h'

/-- **Tested lists of files and tables**: all files of relations with the tables of their closing
rows are one certificate, in which only the records of the tables from the numbers `totals` on
remain. From the record `stop i` on, all closing rows of the file `i` are in vanishing sectors. -/
structure CheckedLists (files : List JoinFile) (tables : List JoinTable) (totals : List ℕ) :
    Prop where
  joined : ∃ stop : ℕ → ℕ, (∃ φ : Fin files.length → ℕ → Fin tables.length × ℕ,
    Relations.Next.Joined (fun i => (files.get i).file) (fun x => (tables.get x).data.file) φ
      (fun i => stop i) (Relations.columnRest fun x : Fin tables.length => totals.getD x 0)) ∧
    ∀ i : Fin files.length, Relations.Next.File.Good (files.get i).file
  tableProofs : Relations.Next.JoinTableProofs tables
  stops : (tables.all fun t => Nat.ble t.stop Relations.NC) = true

end Next

/-! ### The identity -/

/-- **What the kernel tests** about the remaining rows of the tables `Ts` with the common
denominator `K`, for a stored target `D` and the final integrals `F` as items: the comparison with
all rows of the target, and that the exceptions together with `F` vanish. -/
structure RemainingTestsNext (D : Data) (F : List Item) (K : ℕ) (Ts : List JoinTable)
    (tots : List ℕ) where
  q : ℕ
  hq : q = 32 * (allChunks D).length
  positive : 0 < K
  ea : List Entry
  et : List ℕ
  compared : Next.Tables D K Ts tots 0 q ea et
  vanish : sumsVanishNext (sortItems ((nextItems (1 / K) ea ++ targetItemsNext K (-1 / K) et) ++ F))
    0 (fun _ => 0) = true

variable {Ts : List JoinTable} {tots : List ℕ} {D : Data} {F : List Item} {K : ℕ}

/-- **The target is the sum of the table and of the final integrals**, for each label outside the
vanishing sectors, in the orders `k - 19`. The number `f y k` is the contribution of the final
integrals to the label `y` in this order. -/
theorem target_eq_nextTable_add_final (h : RemainingTestsNext D F K Ts tots)
    (hT : Relations.Next.JoinTableProofs Ts)
    (hs : (Ts.all fun t => Nat.ble t.stop Relations.NC) = true) {f : ℕ → ℕ → ℚ}
    (hF : ∀ y, ∀ k < 24, itemSum y k F = -f y k) {y : ℕ} (hy : LabOk y)
    (hz : Relations.zeroLab y = false) {k : ℕ} (hk : k < 24) :
    (if 19 ≤ k then ((D.coefficientsOf y).getD (k - 19) 0 : ℚ) else 0) =
      -((remainingSum Relations.Next.zd Ts tots y k : ℤ) : ℚ) / K + f y k := by
  have hK : (K : ℚ) ≠ 0 := by exact_mod_cast h.positive.ne'
  have h0 := itemSum_eq_zero_of_sumsVanishNext hz hk _ _ _ h.vanish
  rw [ite_self, zero_add, itemSum_sortItems, itemSum_append, itemSum_append, itemSum_nextItems,
    itemSum_targetItemsNext, hF y k hk] at h0
  have h1 : remainingSum Relations.Next.zd Ts tots y k = _ :=
    (Next.sum_remaining_eq hT hs y k).trans
      (h.compared.sum_eq_target D h.hq hy.1 hz (show k < 19 + 5 by omega))
  have h2 : ((remainingSum Relations.Next.zd Ts tots y k : ℤ) : ℚ) =
      (scaledListCoefficient 19 K k (D.coefficientsOf y) : ℤ) +
        (entrySum (fun v => Relations.Next.zd v k) y h.ea : ℤ) -
        (rowSum (scaledCoefficient 19 K k) y h.et : ℤ) := by
    rw [h1]; push_cast; ring
  have h3 : ((scaledListCoefficient 19 K k (D.coefficientsOf y) : ℤ) : ℚ) =
      -(if 19 ≤ k then ((D.coefficientsOf y).getD (k - 19) 0 : ℚ) else 0) * K := by
    rw [scaledListCoefficient]
    split_ifs
    · push_cast; ring
    · simp
  rw [h3] at h2
  field_simp at h0 ⊢
  linear_combination h0 + h2

/-- **The reduction of a stored target by one tested list of tables.** If the remaining rows pass
the tests against the target `D` and the final integrals `F`, there is a table with the property
`NextTab.Good`, and in each order the target is the sum of the number of the table and of the
contribution `f` of the final integrals. -/
theorem exists_nextTab_of_tests {files : List JoinFile} (hT : Next.CheckedLists files Ts tots)
    (h : RemainingTestsNext D F K Ts tots) {f : ℕ → ℕ → ℚ}
    (hF : ∀ y, ∀ k < 24, itemSum y k F = -f y k) :
    ∃ A : NextTab, A.Good hostLabels ∧ ∀ y, LabOk y → Relations.zeroLab y = false →
      ∀ k : ℕ, k < 24 → polynomialOrder (D.coefficientsOf y) ((k : ℤ) - 19) =
        Relations.Stored.storedOrder 19 A.Den (A.g y) ((k : ℤ) - 19) + f y k := by
  obtain ⟨stop, ⟨φ, h1⟩, h2⟩ := hT.joined
  refine ⟨⟨_, _, φ, _, _, K, remainingNumbers Relations.Next.zd 24 Ts tots⟩,
    ⟨h1, h2, ?_, fun x hx L hL => ?_, fun y _ _ k hk => ?_⟩, fun y hy hz k hk => ?_⟩
  · exact Int.natCast_ne_zero.2 h.positive.ne'
  · exact mem_hostLabels.2 (Next.labOk_of_mem_remaining
      (tot := fun x : Fin Ts.length => tots.getD x 0) hT.tableProofs x hx L hL)
  · rw [remainingNumbers_getD _ _ _ _ hk, neg_neg]
    rfl
  · have h3 : -((19 : ℕ) : ℤ) ≤ (k : ℤ) - 19 ∧ (k : ℤ) - 19 ≤ 4 := by omega
    have h4 : ((k : ℤ) - 19 + (19 : ℕ)).toNat = k := by omega
    have h5 : polynomialOrder (D.coefficientsOf y) ((k : ℤ) - 19) =
        if 19 ≤ k then ((D.coefficientsOf y).getD (k - 19) 0 : ℚ) else 0 := by
      rw [polynomialOrder]
      by_cases h : 19 ≤ k
      · have h6 : ((k : ℤ) - 19).toNat = k - 19 := by omega
        rw [ite_eq_left (by omega), ite_eq_left h, h6]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    rw [h5, target_eq_nextTable_add_final h hT.tableProofs hT.stops hF hy hz hk,
      Relations.Stored.storedOrder, ite_eq_left h3, h4, remainingNumbers_getD _ _ _ _ hk]
    push_cast
    ring

end QED.FourLoop.GroupV.RemainingRows
