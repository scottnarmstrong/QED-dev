/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RGSharedGrids

/-! # Bounded field lookup for direct sector certificates -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.DirectRows

open FastC RowGen

noncomputable section

/-- A table with its length and a checked lookup function. -/
structure Lookup where
  table : Table
  count : Nat
  get : Nat → Field
  length_eq : table.length = count
  get_eq : ∀ i, get i = field table i

/-- A natural number equals itself. -/
theorem natEq (n : Nat) : n = n := rfl

/-- A checked table slice with its exact length. -/
def Lookup.slice (t : Table) (n : Nat) (h : t.length = n) : Lookup where
  table := t
  count := n
  get := field t
  length_eq := h
  get_eq := fun _ => rfl

/-- The lookup of the concatenated slices branches at the checked length. -/
def Lookup.join (l r : Lookup) : Lookup where
  table := l.table ++ r.table
  count := Nat.add l.count r.count
  get := fun i => bif Nat.blt i l.count then l.get i else r.get (Nat.sub i l.count)
  length_eq := by simp [l.length_eq, r.length_eq, Nat.add_eq]
  get_eq := fun i => by
    by_cases h : i < l.count
    · rw [show Nat.blt i l.count = true from Nat.blt_eq.mpr h]
      simp only [Bool.cond_true, l.get_eq, field, fetch_eq]
      rw [List.getElem?_append_left (by simpa [l.length_eq] using h)]
    · rw [show Nat.blt i l.count = false from Bool.eq_false_iff.mpr fun q =>
            h (Nat.blt_eq.mp q)]
      simp only [Bool.cond_false, r.get_eq, field, fetch_eq]
      rw [List.getElem?_append_right (by simp [l.length_eq]; omega), l.length_eq]
      rfl

/-- The table check holds for the concatenation of two checked table slices. -/
theorem tableJoin (A : Bank) (l r : Lookup) (hl : tableOK A l.table)
    (hr : tableOK A r.table) : tableOK A (l.join r).table := by
  unfold tableOK at *
  change (l.table ++ r.table).all (fieldTest A) = true
  rw [List.all_append, hl, hr]
  rfl

/-- The lower check using the bounded field lookup. -/
def verifySlot (A : Bank) (t : Lookup) (r : Nat) (s : Slot) : Bool :=
  Slot.rec (fun col data y src d q =>
    Term.rec (fun key x D =>
      Den.rec (fun k ids =>
        FastC.Field.rec (fun label H shape _ _ b z =>
          Grid.rec (fun w n Q =>
            let g : Grid := ⟨w, n, q⟩
            let h : Grid := ⟨w, n, Q⟩
            Nat.blt col t.count && fastFit D ⟨k,ids⟩ H &&
            Nat.ble (5 + r + H.pole) q &&
            g.equal (scaled g k (cofactorCode A g ids) (x.read g)) (y.read g) &&
            (Nat.beq key label && inside h b z y && Nat.beq (residue h y) data))
            shape) (t.get col)) d) src) s

/-- The bounded and original lower checks agree. -/
theorem verifySlot_eq (A : Bank) (t : Lookup) (r : Nat) (s : Slot) :
    verifySlot A t r s = RowsTwo.verifySlot A t.table r s := by
  rcases s with ⟨col,data,y,⟨key,x,D⟩,⟨k,ids⟩,q⟩
  simp only [verifySlot, RowsTwo.verifySlot, ← t.length_eq, t.get_eq]

/-- The bounded checks certify the original lower conditions. -/
theorem lower (A : Bank) (t : Lookup) (r : Nat) (ss : List Slot)
    (ht : tableOK A t.table) (h : ss.all (verifySlot A t r) = true) :
    lowerOK A t.table r ss := by
  apply RowsTwo.lower A t.table r ss ht
  exact List.all_eq_true.mpr fun s hs =>
    (verifySlot_eq A t r s) ▸ List.all_eq_true.mp h s hs

/-- The column check using the bounded field lookup. -/
def verifyColumn (t : Lookup) (K : Den) (xs : Strip) (o : Out) : Bool :=
  Out.rec (fun col q dst ps =>
    FastC.Field.rec (fun _ H shape b z c d =>
      Grid.rec (fun w n Q =>
        let g : Grid := ⟨w,n,q⟩
        let u : Grid := ⟨w,n,Q⟩
        Nat.blt 0 col && Nat.blt col t.count && Nat.ble q Q &&
          Nat.ble (5 + (K.pole + H.pole)) q && RowsTwo.agree xs col u b z ps &&
          g.equal ⟨ps.dot xs u, ps.count * (q * min z d * b * c), z + d - 1, true⟩
            (dst.read g)) shape) (t.get col)) o

/-- The bounded and original column checks agree. -/
theorem verifyColumn_eq (t : Lookup) (K : Den) (xs : Strip) (o : Out) :
    verifyColumn t K xs o = RowsTwo.verifyColumn t.table K xs o := by
  rcases o with ⟨col,q,dst,ps⟩
  simp only [verifyColumn, RowsTwo.verifyColumn, ← t.length_eq, t.get_eq]

/-- Successful bounded checks certify the original columns. -/
theorem columns (A : Bank) (t : Lookup) (K : Den) (xs : Strip) (os : List Out)
    (ht : tableOK A t.table) (hk : K.good A = true)
    (h : os.all (verifyColumn t K xs) = true) : columnOK A t.table K xs os := by
  apply RowsTwo.columns A t.table K xs os ht hk
  exact List.all_eq_true.mpr fun o ho =>
    (verifyColumn_eq t K xs o) ▸ List.all_eq_true.mp h o ho

/-- A failed bounded check implies the original negative column control. -/
theorem badColumn (t : Lookup) (K : Den) (xs : Strip) (o : Out)
    (h : verifyColumn t K xs o = false) : badCachedColumn t.table K xs o := by
  rw [verifyColumn_eq, RowsTwo.verifyColumn_eq] at h
  exact h

def cell (t : Lookup) (s : Slot) : Cell :=
  let f := t.get s.col
  ⟨⟨s.src, s.out, s.gap, short f.g s.q⟩, f.den⟩

theorem cell_eq (t : Lookup) (s : Slot) : cell t s = s.cell t.table := by
  simp only [cell, Slot.cell, t.get_eq]

def line (t : Lookup) (l : Lane) : Line := ⟨l.a, l.slots.map (cell t)⟩

theorem line_eq (t : Lookup) (l : Lane) : line t l = l.line t.table := by
  simp only [line, Lane.line, funext (cell_eq t)]

def out (t : Lookup) (K : Den) (xs : Strip) (o : Out) : Dot :=
  let f := t.get o.col
  ⟨⟨f.key, o.dst, K.times f.den⟩, short f.g o.q, o.ps.items xs⟩

theorem out_eq (t : Lookup) (K : Den) (xs : Strip) (o : Out) :
    out t K xs o = o.expr t.table K xs := by
  simp only [out, Out.expr, Out.dest, t.get_eq]

/-- The original witness with its fields obtained by the bounded lookup. -/
def witness (t : Lookup) (K : Den) (xs : Strip) (os : List Out) : Part :=
  ⟨K, xs.map (line t), os.map (out t K xs)⟩

theorem witness_eq (t : Lookup) (K : Den) (xs : Strip) (os : List Out) :
    witness t K xs os = FastC.witness t.table K xs os := by
  simp only [witness, FastC.witness, destination, funext (line_eq t), funext (out_eq t K xs)]

/-- Validity of the original witness gives validity of the bounded lookup witness. -/
theorem partFrom (A : Bank) (t : Lookup) (K : Den) (xs : Strip)
    (os : List Out) (n : Nat) (hx : staged A t.table K xs 0 n)
    (ho : RowGen.columns A t.table K xs os = true) (hc : complete xs os n = true)
    (hn : requires A xs) : partOK A (witness t K xs os) := by
  rw [witness_eq]
  exact RowGen.partFrom A t.table K xs os n hx ho hc hn

end

end QED.FourLoop.GroupV.Path.FormC.Trace.DirectRows

end
