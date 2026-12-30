/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.RemainingRecords
public import QED.FourLoop.GroupV.Relations.NextJoinedLists

/-!
# The remaining records of joined tables with the orders -19 to 4

The two statements of `RemainingRecords.lean` for tables in the format `Relations.Next`:
`labOk_of_mem_remaining`, all labels of the remaining rows are in range, and `sum_remaining_div_eq`,
the sum over the remaining rows is a sum over the entries of the remaining records.
-/

open Finset
open QED.FourLoop.GroupV.Relations (JoinTable columnRest NC LabOk unp dat)

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows.Next

variable {tables : List JoinTable} {tot : Fin tables.length → ℕ}

/-- The labels of all remaining rows are in range. -/
theorem labOk_of_mem_remaining (h : Relations.Next.JoinTableProofs tables)
    (x : Fin tables.length × ℕ) (hx : x ∈ columnRest tot) :
    ∀ L ∈ (tables.get x.1).data.file.labs x.2, LabOk (unp (tables.get x.1).data.file.fam L) := by
  intro L hL
  have hc : x.2 < NC := mem_range.1 (mem_product.1 (mem_filter.1 hx).1).2
  obtain ⟨h1, h2⟩ := h.get x.1
  have h3 := h1.good.chunk x.2 hc
  have e : (tables.get x.1).data.file.labs x.2 =
      (((tables.get x.1).data.file.info x.2).map Relations.Info.labs).getD [] := rfl
  rw [e] at hL
  cases h4 : (tables.get x.1).data.file.info x.2 with
  | none => rw [h4] at hL; exact absurd hL (by simp)
  | some i =>
    obtain ⟨Ls, rfl⟩ := h2 x.2 hc i h4
    rw [h4] at h3 hL
    exact labOk_of_labIn h1.good.fam_lt (labIn_of_closeOk h3 L hL)

/-- **The sum over the remaining rows**, each table divided by a number `q x` of its own, as a sum
over the entries of the remaining records. -/
theorem sum_remaining_div_eq (h : Relations.Next.JoinTableProofs tables)
    (hs : (tables.all fun t => Nat.ble t.stop NC) = true) (y k : ℕ) (q : Fin tables.length → ℤ) :
    ∑ x ∈ columnRest tot, ∑ r ∈ range 32,
      (if (((tables.get x.1).data.file.labs x.2)[r]?).map
          (unp (tables.get x.1).data.file.fam) = some y then
        (Relations.Next.zd ((dat (tables.get x.1).data.file.T x.2).v.sel r) k : ℚ) / q x.1
          else 0) =
      ∑ x : Fin tables.length, ((∑ i ∈ Ico (tot x) (tables.get x).stop,
        entrySum (fun v => Relations.Next.zd v k) y (tableRecords (tables.get x) i) : ℤ) : ℚ) /
          q x := by
  have hb (x : Fin tables.length) : (tables.get x).stop ≤ NC :=
    Nat.le_of_ble_eq_true (List.all_eq_true.1 hs _ (List.get_mem _ _))
  rw [Relations.Next.sum_columnRest (J := fun x => (tables.get x).data.file)
    (fun x => (h.get x).1) hb
    (fun x => ∑ r ∈ range 32,
      (if (((tables.get x.1).data.file.labs x.2)[r]?).map
          (unp (tables.get x.1).data.file.fam) = some y then
        (Relations.Next.zd ((dat (tables.get x.1).data.file.T x.2).v.sel r) k : ℚ) / q x.1 else 0))
    (fun x c h0 => sum_eq_zero fun r _ => by dsimp only; rw [h0]; simp)]
  refine sum_congr rfl fun x _ => ?_
  rw [Int.cast_sum, sum_div]
  refine sum_congr rfl fun c hc => ?_
  have h1 := (h.get x).1
  rw [tableRecords, entrySum_tableRecord, h1.labs c ((mem_Ico.1 hc).2.trans_le (hb x)), h1.fam,
    h1.tab, Int.cast_sum, sum_div]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

end QED.FourLoop.GroupV.RemainingRows.Next
