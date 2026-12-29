/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.WholeTarget
public import QED.FourLoop.GroupV.Relations.JoinedLists
public import QED.FourLoop.GroupV.Relations.WideJoinedLists

/-!
# The remaining records of joined tables

In the limit theorems for joined tables the remaining closing rows are a sum over all records and
places. For tables with their proofs `JoinTableProofs`, `sum_remaining_eq` writes this sum with the
entries of the records, as in `ComparedTables`, and `labOk_of_mem_remaining` says that the labels of
all remaining rows are in range. Both are proved for the tables of the usual format (namespace
`Usual`) and for the wide format (namespace `Wide`).
-/

open Finset
open QED.FourLoop.GroupV.Relations (JoinTable columnRest NC LabOk unp dat closeOk labIn)

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-- The entries of the records of a table of closing rows. -/
def tableRecords (t : JoinTable) : ℕ → List Entry := tableRecord t.data.fam t.data.tree t.data.kinds

/-- A label of a table that is in range gives a label of the hosts that is in range. -/
theorem labOk_of_labIn {fam : List ℕ} (hf : ∀ k ∈ fam, k < 17) {L : ℕ} (h : labIn 11 fam L = true) :
    LabOk (unp fam L) := by
  obtain ⟨h1, h2⟩ := Relations.labIn_reads h
  refine ⟨hf _ (List.mem_of_getElem? h1), fun a ha h11 => ?_⟩
  simp only [labIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have h3 := (h.2 a ha).2
  rw [ite_eq_right (Nat.not_lt.2 h11)] at h3
  have h4 := h2 a ha
  omega

/-- All labels of a tested record of closing rows are in range. -/
theorem labIn_of_closeOk {fam : List ℕ} {c : ℕ} {a : Relations.Dat} {Ls : List ℕ}
    (h : closeOk 11 fam c a Ls = true) : ∀ L ∈ Ls, labIn 11 fam L = true := by
  simp only [closeOk, Bool.and_eq_true] at h
  exact List.all_eq_true.1 h.2

namespace Usual

variable {tables : List JoinTable} {tot : Fin tables.length → ℕ}

/-- The labels of all remaining rows are in range. -/
theorem labOk_of_mem_remaining (h : Relations.JoinTableProofs tables) (x : Fin tables.length × ℕ)
    (hx : x ∈ columnRest tot) :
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

/-- **The sum over the remaining rows** as a sum over the entries of the remaining records. -/
theorem sum_remaining_eq (h : Relations.JoinTableProofs tables)
    (hs : (tables.all fun t => Nat.ble t.stop NC) = true) (y k : ℕ) :
    ∑ x ∈ columnRest tot, ∑ r ∈ range 32,
      (if (((tables.get x.1).data.file.labs x.2)[r]?).map
          (unp (tables.get x.1).data.file.fam) = some y then
        Relations.zd ((dat (tables.get x.1).data.file.T x.2).v.sel r) k else 0) =
      ∑ x : Fin tables.length, ∑ i ∈ Ico (tot x) (tables.get x).stop,
        entrySum (fun v => Relations.zd v k) y (tableRecords (tables.get x) i) := by
  have hb (x : Fin tables.length) : (tables.get x).stop ≤ NC :=
    Nat.le_of_ble_eq_true (List.all_eq_true.1 hs _ (List.get_mem _ _))
  rw [Relations.sum_columnRest (J := fun x => (tables.get x).data.file) (fun x => (h.get x).1) hb
    (fun x => ∑ r ∈ range 32,
      (if (((tables.get x.1).data.file.labs x.2)[r]?).map
          (unp (tables.get x.1).data.file.fam) = some y then
        Relations.zd ((dat (tables.get x.1).data.file.T x.2).v.sel r) k else 0))
    (fun x c h0 => sum_eq_zero fun r _ => by dsimp only; rw [h0]; simp)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun c hc => ?_
  have h1 := (h.get x).1
  rw [tableRecords, entrySum_tableRecord, h1.labs c ((mem_Ico.1 hc).2.trans_le (hb x)), h1.fam,
    h1.tab]

end Usual

namespace Wide

variable {tables : List JoinTable} {tot : Fin tables.length → ℕ}

/-- The labels of all remaining rows are in range. -/
theorem labOk_of_mem_remaining (h : Relations.Wide.JoinTableProofs tables)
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

/-- **The sum over the remaining rows** as a sum over the entries of the remaining records. -/
theorem sum_remaining_eq (h : Relations.Wide.JoinTableProofs tables)
    (hs : (tables.all fun t => Nat.ble t.stop NC) = true) (y k : ℕ) :
    ∑ x ∈ columnRest tot, ∑ r ∈ range 32,
      (if (((tables.get x.1).data.file.labs x.2)[r]?).map
          (unp (tables.get x.1).data.file.fam) = some y then
        Relations.Wide.zd ((dat (tables.get x.1).data.file.T x.2).v.sel r) k else 0) =
      ∑ x : Fin tables.length, ∑ i ∈ Ico (tot x) (tables.get x).stop,
        entrySum (fun v => Relations.Wide.zd v k) y (tableRecords (tables.get x) i) := by
  have hb (x : Fin tables.length) : (tables.get x).stop ≤ NC :=
    Nat.le_of_ble_eq_true (List.all_eq_true.1 hs _ (List.get_mem _ _))
  rw [Relations.Wide.sum_columnRest (J := fun x => (tables.get x).data.file)
    (fun x => (h.get x).1) hb
    (fun x => ∑ r ∈ range 32,
      (if (((tables.get x.1).data.file.labs x.2)[r]?).map
          (unp (tables.get x.1).data.file.fam) = some y then
        Relations.Wide.zd ((dat (tables.get x.1).data.file.T x.2).v.sel r) k else 0))
    (fun x c h0 => sum_eq_zero fun r _ => by dsimp only; rw [h0]; simp)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun c hc => ?_
  have h1 := (h.get x).1
  rw [tableRecords, entrySum_tableRecord, h1.labs c ((mem_Ico.1 hc).2.trans_le (hb x)), h1.fam,
    h1.tab]

end Wide

end QED.FourLoop.GroupV.RemainingRows
