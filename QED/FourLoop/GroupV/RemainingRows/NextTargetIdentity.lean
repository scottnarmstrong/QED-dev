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

/-- The factor of the denominator in the sum over rows of the target. -/
private theorem rowSum_scaledCoefficient (K k y : ℕ) (l : List ℕ) :
    rowSum (scaledCoefficient 19 K k) y l = K * rowSum (scaledCoefficient 19 1 k) y l := by
  have h (t : ℕ) : scaledCoefficient 19 K k t = K * scaledCoefficient 19 1 k t := by
    unfold scaledCoefficient
    split_ifs <;> push_cast <;> ring
  simp only [rowSum, ← List.sum_map_mul_left, h, mul_ite, mul_zero]

/-- The exceptions of a table with the denominator `K` as items: the entries `ea`, and minus the
rows `et` of the target. -/
def exceptionItems (K : ℕ) (ea : List Entry) (et : List ℕ) : List Item :=
  nextItems (1 / K) ea ++ targetItemsNext K (-1 / K) et

/-- **Compared tables with a denominator for each table**: the tables `Ts` with the denominators
`Ks`, from the records `tots` on, agree with the rows `p` to `q - 1` of the target `D` up to the
items `X`. -/
structure Tables (D : Data) (Ks : List ℕ) (Ts : List JoinTable) (tots : List ℕ) (p q : ℕ)
    (X : List Item) : Prop where
  le : p ≤ q
  eq : ∀ y, Relations.zeroLab y = false →
    (∀ t ∈ (allChunks D).flatMap chunkRows, zeroMark t ≠ 0 → label t ≠ y) → ∀ k < 24,
      ∑ x : Fin Ts.length, ((∑ i ∈ Ico (tots.getD x 0) (Ts.get x).stop,
          entrySum (fun v => Relations.Next.zd v k) y (tableRecords (Ts.get x) i) : ℤ) : ℚ) /
            (Ks.getD x 0 : ℕ) =
        (rowSum (scaledCoefficient 19 1 k) y (rowsBetween (allChunks D) p q) : ℤ) + itemSum y k X

/-- No tables and no rows. -/
theorem Tables.nil (D : Data) (p : ℕ) : Tables D [] [] [] p p [] where
  le := le_rfl
  eq y _ _ k _ := by simp [rowsBetween, rowSum, itemSum]

/-- One more table before the others. -/
theorem Tables.cons {Ks : List ℕ} {Ts : List JoinTable} {tots : List ℕ} {X : List Item}
    (hK : Nat.ble 1 K = true) (h : Piece D K T a T.stop p q ea et)
    (h' : Tables D Ks Ts tots q s X) :
    Tables D (K :: Ks) (T :: Ts) (a :: tots) p s (exceptionItems K ea et ++ X) where
  le := h.le'.trans h'.le
  eq y hy hm k hk := by
    have hK0 : (K : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.pos_iff_ne_zero.1 (Nat.le_of_ble_eq_true hK))
    have h1 := h.eq y hy hm k hk
    have h2 := h'.eq y hy hm k hk
    refine (Fin.sum_univ_succ _).trans ((congrArg (_ + ·) h2).trans ?_)
    change ((∑ i ∈ Ico a T.stop, entrySum (fun v => Relations.Next.zd v k) y (tableRecords T i) :
      ℤ) : ℚ) / (K : ℕ) + _ = _
    rw [h1, ← rowsBetween_append _ h.le' h'.le, rowSum_append, itemSum_append, exceptionItems,
      itemSum_append, itemSum_nextItems, itemSum_targetItemsNext,
      rowSum_scaledCoefficient K]
    push_cast
    field_simp
    ring

/-- **Tested lists of files and tables**: all files of relations with the tables of their closing
rows are one certificate, in which only the records of the tables from the numbers `totals` on
remain. The files have the denominators `ps`, the tables the denominators `Ks`. From the record
`stop i` on, all closing rows of the file `i` are in vanishing sectors. -/
structure CheckedLists (files : List JoinFile) (ps : List ℕ) (tables : List JoinTable)
    (Ks totals : List ℕ) : Prop where
  joined : ∃ stop : ℕ → ℕ, (∃ φ : Fin files.length → ℕ → Fin tables.length × ℕ,
    Relations.Next.Joined (fun i => (files.get i).file) (fun x => (tables.get x).data.file)
      (fun i => (ps.getD i 0 : ℕ)) (fun x => (Ks.getD x 0 : ℕ)) φ (fun i => stop i)
      (Relations.columnRest fun x : Fin tables.length => totals.getD x 0)) ∧
    ∀ i : Fin files.length, Relations.Next.File.Good (files.get i).file
  tableProofs : Relations.Next.JoinTableProofs tables
  stops : (tables.all fun t => Nat.ble t.stop Relations.NC) = true

end Next

/-! ### The identity -/

/-- **What the kernel tests** about the remaining rows of the tables `Ts` with the denominators
`Ks`, for a stored target `D` and the final integrals `F` as items: the comparison with all rows of
the target, and that the exceptions `X` together with `F` vanish. -/
structure RemainingTestsNext (D : Data) (F : List Item) (Ks : List ℕ) (Ts : List JoinTable)
    (tots : List ℕ) where
  q : ℕ
  hq : q = 32 * (allChunks D).length
  X : List Item
  compared : Next.Tables D Ks Ts tots 0 q X
  vanish : sumsVanishNext (sortItems (X ++ F)) 0 (fun _ => 0) = true

variable {Ts : List JoinTable} {tots Ks : List ℕ} {D : Data} {F : List Item}

/-- The coefficients of joined tables at the label `y`: minus the sums over the remaining rows, each
table with its own denominator. -/
noncomputable def remainingOrder (Ks : List ℕ) (Ts : List JoinTable) (tots : List ℕ) (y : ℕ)
    (j : ℤ) : ℚ :=
  -∑ x ∈ Relations.columnRest fun x : Fin Ts.length => tots.getD x 0, ∑ r ∈ range 32,
    (if (((Ts.get x.1).data.file.labs x.2)[r]?).map (Relations.unp (Ts.get x.1).data.file.fam) =
        some y then
      (Relations.Next.zd ((Relations.dat (Ts.get x.1).data.file.T x.2).v.sel r) (j + 19).toNat :
        ℚ) / ((Ks.getD x.1 0 : ℕ) : ℤ) else 0)

/-- **The target is the sum of the table and of the final integrals**, for each label outside the
vanishing sectors, in the orders `k - 19`. The number `f y k` is the contribution of the final
integrals to the label `y` in this order. -/
theorem target_eq_nextTable_add_final (h : RemainingTestsNext D F Ks Ts tots)
    (hT : Relations.Next.JoinTableProofs Ts)
    (hs : (Ts.all fun t => Nat.ble t.stop Relations.NC) = true) {f : ℕ → ℕ → ℚ}
    (hF : ∀ y, ∀ k < 24, itemSum y k F = -f y k) {y : ℕ} (hy : LabOk y)
    (hz : Relations.zeroLab y = false) {k : ℕ} (hk : k < 24) :
    (if 19 ≤ k then ((D.coefficientsOf y).getD (k - 19) 0 : ℚ) else 0) =
      remainingOrder Ks Ts tots y ((k : ℤ) - 19) + f y k := by
  have h0 := itemSum_eq_zero_of_sumsVanishNext hz hk _ _ _ h.vanish
  rw [ite_self, zero_add, itemSum_sortItems, itemSum_append, hF y k hk] at h0
  have h1 := h.compared.eq y hz (label_ne_of_zeroMark_ne_zero D hz) k hk
  have h2 : rowSum (scaledCoefficient 19 1 k) y (rowsBetween (allChunks D) 0 h.q) =
      scaledListCoefficient 19 1 k (D.coefficientsOf y) := by
    rw [rowsBetween_all _ h.hq,
      show scaledCoefficient 19 1 k = fun t => scaledListCoefficient 19 1 k (coefficients t)
        from funext fun t => scaledCoefficient_eq_list hk t]
    exact rowSum_allChunks D (scaledListCoefficient 19 1 k) (by simp [scaledListCoefficient]) hy.1
  have h3 : ((scaledListCoefficient 19 1 k (D.coefficientsOf y) : ℤ) : ℚ) =
      -(if 19 ≤ k then ((D.coefficientsOf y).getD (k - 19) 0 : ℚ) else 0) := by
    rw [scaledListCoefficient]
    split_ifs
    · push_cast; ring
    · simp
  have h4 : remainingOrder Ks Ts tots y ((k : ℤ) - 19) =
      -∑ x : Fin Ts.length, ((∑ i ∈ Ico (tots.getD x 0) (Ts.get x).stop,
          entrySum (fun v => Relations.Next.zd v k) y (tableRecords (Ts.get x) i) : ℤ) : ℚ) /
            (Ks.getD x 0 : ℕ) := by
    rw [remainingOrder, show ((k : ℤ) - 19 + 19).toNat = k by omega,
      Next.sum_remaining_div_eq hT hs y k fun x => ((Ks.getD x 0 : ℕ) : ℤ)]
    rfl
  rw [h2, h3] at h1
  rw [h4, h1]
  linear_combination h0

/-- **The reduction of a stored target by one tested list of tables.** If the remaining rows pass
the tests against the target `D` and the final integrals `F`, there is a table with the property
`NextTab.Good`, and in each order the target is the sum of the coefficient of the table and of the
contribution `f` of the final integrals. -/
theorem exists_nextTab_of_tests {files : List JoinFile} {ps : List ℕ}
    (hT : Next.CheckedLists files ps Ts Ks tots) (h : RemainingTestsNext D F Ks Ts tots)
    {f : ℕ → ℕ → ℚ} (hF : ∀ y, ∀ k < 24, itemSum y k F = -f y k) :
    ∃ A : NextTab, A.Good hostLabels ∧ ∀ y, LabOk y → Relations.zeroLab y = false →
      ∀ k : ℕ, k < 24 → polynomialOrder (D.coefficientsOf y) ((k : ℤ) - 19) =
        A.order y ((k : ℤ) - 19) + f y k := by
  obtain ⟨stop, ⟨φ, h1⟩, h2⟩ := hT.joined
  refine ⟨⟨_, _, _, _, φ, _, _, remainingOrder Ks Ts tots⟩,
    ⟨h1, h2, fun x hx L hL => ?_, fun y _ _ k hk => ?_⟩, fun y hy hz k hk => ?_⟩
  · exact mem_hostLabels.2 (Next.labOk_of_mem_remaining
      (tot := fun x : Fin Ts.length => tots.getD x 0) hT.tableProofs x hx L hL)
  · change _ = -remainingOrder Ks Ts tots y ((k : ℤ) - 19)
    rw [remainingOrder, neg_neg, show ((k : ℤ) - 19 + 19).toNat = k by omega]
    rfl
  · have h5 : polynomialOrder (D.coefficientsOf y) ((k : ℤ) - 19) =
        if 19 ≤ k then ((D.coefficientsOf y).getD (k - 19) 0 : ℚ) else 0 := by
      rw [polynomialOrder]
      by_cases h : 19 ≤ k
      · have h6 : ((k : ℤ) - 19).toNat = k - 19 := by omega
        rw [ite_eq_left (by omega), ite_eq_left h, h6]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    rw [h5, target_eq_nextTable_add_final h hT.tableProofs hT.stops hF hy hz hk]

end QED.FourLoop.GroupV.RemainingRows
