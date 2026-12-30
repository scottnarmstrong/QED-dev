/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.DirectRowLookup

/-! # Bounded lane lookup and joined coverage checks for wide direct parts -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.DirectWide

open FastC RowGen

noncomputable section

/-- A strip with its checked length and lane lookup. -/
structure LaneLookup where
  lanes : Strip
  count : Nat
  get : Nat → Lane
  length_eq : lanes.length = count
  get_eq : ∀ i, get i = atLane lanes i

def LaneLookup.slice (xs : Strip) (n : Nat) (h : xs.length = n) : LaneLookup where
  lanes := xs
  count := n
  get := atLane xs
  length_eq := h
  get_eq := fun _ => rfl

def LaneLookup.join (l r : LaneLookup) : LaneLookup where
  lanes := l.lanes ++ r.lanes
  count := Nat.add l.count r.count
  get := fun i => bif Nat.blt i l.count then l.get i else r.get (Nat.sub i l.count)
  length_eq := by simp [l.length_eq, r.length_eq, Nat.add_eq]
  get_eq := fun i => by
    by_cases h : i < l.count
    · rw [show Nat.blt i l.count = true from Nat.blt_eq.mpr h]
      simp only [Bool.cond_true, l.get_eq, atLane, fetch_eq]
      rw [List.getElem?_append_left (by simpa [l.length_eq] using h)]
    · rw [show Nat.blt i l.count = false from Bool.eq_false_iff.mpr fun q =>
            h (Nat.blt_eq.mp q)]
      simp only [Bool.cond_false, r.get_eq, atLane, fetch_eq]
      rw [List.getElem?_append_right (by simp [l.length_eq]; omega), l.length_eq]
      rfl

def atSlot (t : LaneLookup) (i j : Nat) : Slot := fetch (default : Slot) (t.get i).slots j
def atX (t : LaneLookup) (i : Nat) : Num := (t.get i).a.out
def ordinal (t : LaneLookup) (i j : Nat) : Nat := Nat.add (t.get i).start j

theorem atSlot_eq (t : LaneLookup) (i j : Nat) : atSlot t i j = FastC.atSlot t.lanes i j := by
  simp only [atSlot, FastC.atSlot, t.get_eq]

theorem atX_eq (t : LaneLookup) (i : Nat) : atX t i = FastC.atX t.lanes i := by
  simp only [atX, FastC.atX, t.get_eq]

theorem ordinal_eq (t : LaneLookup) (i j : Nat) : ordinal t i j = FastC.ordinal t.lanes i j := by
  simp only [ordinal, FastC.ordinal, t.get_eq]

def agree (xs : LaneLookup) (col : Nat) (g : Grid) (b z : Nat) (ps : Picks) : Bool :=
  Picks.rec true (fun i j _ r =>
    Nat.beq (atSlot xs i j).col col && inside g b z (atX xs i) && r) ps

theorem agree_eq (xs : LaneLookup) (col : Nat) (g : Grid) (b z : Nat) (ps : Picks) :
    agree xs col g b z ps = RowsTwo.agree xs.lanes col g b z ps := by
  induction ps with
  | stop => rfl
  | pick i j ps ih =>
    simp only [agree, RowsTwo.agree, atSlot_eq, atX_eq] at ih ⊢

def dot (xs : LaneLookup) (g : Grid) (ps : Picks) : Nat :=
  Picks.rec 0 (fun i j _ r =>
    Nat.add (Nat.mul (residue g (atX xs i)) (atSlot xs i j).data) r) ps

theorem dot_eq (xs : LaneLookup) (g : Grid) (ps : Picks) : dot xs g ps = ps.dot xs.lanes g := by
  induction ps with
  | stop => rfl
  | pick i j ps ih =>
    simp only [dot, Picks.dot, atSlot_eq, atX_eq] at ih ⊢

def mask (xs : LaneLookup) (ps : Picks) : Nat :=
  Picks.rec 0 (fun i j _ r => Nat.add (Nat.shiftLeft 1 (ordinal xs i j)) r) ps

theorem mask_eq (xs : LaneLookup) (ps : Picks) : mask xs ps = ps.mask xs.lanes := by
  induction ps with
  | stop => rfl
  | pick i j ps ih =>
    simp only [mask, Picks.mask, ordinal_eq] at ih ⊢

/-- The column check uses the bounded field and lane lookups. -/
def verifyColumn (t : DirectRows.Lookup) (K : Den) (xs : LaneLookup) (o : Out) : Bool :=
  Out.rec (fun col q dst ps =>
    FastC.Field.rec (fun _ H shape b z c d =>
      Grid.rec (fun w n Q =>
        let g : Grid := ⟨w,n,q⟩
        let u : Grid := ⟨w,n,Q⟩
        Nat.blt 0 col && Nat.blt col t.count && Nat.ble q Q &&
          Nat.ble (5 + (K.pole + H.pole)) q && agree xs col u b z ps &&
          g.equal ⟨dot xs u ps, ps.count * (q * min z d * b * c), z + d - 1, true⟩
            (dst.read g)) shape) (t.get col)) o

theorem verifyColumn_eq (t : DirectRows.Lookup) (K : Den) (xs : LaneLookup) (o : Out) :
    verifyColumn t K xs o = DirectRows.verifyColumn t K xs.lanes o := by
  rcases o with ⟨col,q,dst,ps⟩
  simp only [verifyColumn, DirectRows.verifyColumn, agree_eq, dot_eq]

/-- The bounded checks certify the original columns. -/
theorem columns (A : Bank) (t : DirectRows.Lookup) (K : Den) (xs : LaneLookup)
    (os : List Out) (ht : tableOK A t.table) (hk : K.good A = true)
    (h : os.all (verifyColumn t K xs) = true) : columnOK A t.table K xs.lanes os := by
  apply DirectRows.columns A t K xs.lanes os ht hk
  exact List.all_eq_true.mpr fun o ho =>
    (verifyColumn_eq t K xs o) ▸ List.all_eq_true.mp h o ho

theorem columns_append (A : Bank) (t : Table) (K : Den) (xs : Strip) (a b : List Out) :
    RowGen.columns A t K xs (a ++ b) =
      (RowGen.columns A t K xs a && RowGen.columns A t K xs b) := by
  induction a with
  | nil => rfl
  | cons o a ih =>
    change (columnTest A t K xs o && RowGen.columns A t K xs (a ++ b)) = _
    rw [ih]
    simp only [RowGen.columns, Bool.and_assoc]

/-- Adjacent checked column lists have checked concatenation. -/
theorem columnsJoin (A : Bank) (t : Table) (K : Den) (xs : Strip) (a b : List Out)
    (ha : columnOK A t K xs a) (hb : columnOK A t K xs b) :
    columnOK A t K xs (a ++ b) := by
  unfold columnOK at *
  rw [columns_append, ha, hb]
  rfl

def weight (xs : LaneLookup) (os : List Out) : Nat :=
  List.rec 0 (fun o _ n => Nat.add (mask xs o.ps) n) os

theorem weight_eq (xs : LaneLookup) (os : List Out) : weight xs os = FastC.weight xs.lanes os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    change Nat.add (mask xs o.ps) (weight xs os) = _
    rw [mask_eq, ih]
    rfl

theorem count_append (a b : List Out) : countAll (a ++ b) = Nat.add (countAll a) (countAll b) := by
  induction a with
  | nil =>
    change countAll b = Nat.add 0 (countAll b)
    exact (Nat.zero_add _).symm
  | cons o a ih =>
    change Nat.add o.ps.count (countAll (a ++ b)) =
      Nat.add (Nat.add o.ps.count (countAll a)) (countAll b)
    rw [ih]
    exact (Nat.add_assoc _ _ _).symm

theorem weight_append (xs : Strip) (a b : List Out) :
    FastC.weight xs (a ++ b) = Nat.add (FastC.weight xs a) (FastC.weight xs b) := by
  induction a with
  | nil =>
    change FastC.weight xs b = Nat.add 0 (FastC.weight xs b)
    exact (Nat.zero_add _).symm
  | cons o a ih =>
    change Nat.add (o.ps.mask xs) (FastC.weight xs (a ++ b)) =
      Nat.add (Nat.add (o.ps.mask xs) (FastC.weight xs a)) (FastC.weight xs b)
    rw [ih]
    exact (Nat.add_assoc _ _ _).symm

/-- The count and bit mask of the selected positions in a list of outputs. -/
def stats (xs : Strip) (os : List Out) (n bits : Nat) : Prop :=
  countAll os = n ∧ FastC.weight xs os = bits

theorem checkedStats (xs : LaneLookup) (os : List Out) (n bits : Nat)
    (h : (Nat.beq (countAll os) n && Nat.beq (weight xs os) bits) = true) :
    stats xs.lanes os n bits := by
  simpa only [stats, weight_eq, Bool.and_eq_true, Nat.beq_eq] using h

theorem statsJoin (xs : Strip) (a b : List Out) (n m u v : Nat)
    (ha : stats xs a n u) (hb : stats xs b m v) :
    stats xs (a ++ b) (Nat.add n m) (Nat.add u v) := by
  unfold stats at *
  rw [count_append, weight_append, ha.1, ha.2, hb.1, hb.2]
  exact ⟨rfl, rfl⟩

def covered (xs : Strip) (os : List Out) (n : Nat) : Prop := complete xs os n = true

/-- The full count and mask imply the original coverage check. -/
theorem completeStats (xs : Strip) (os : List Out) (n bits : Nat)
    (h : stats xs os n bits) (maskOk : bits = Nat.sub (Nat.shiftLeft 1 n) 1) :
    complete xs os n = true := by
  unfold complete
  rw [h.1, h.2, maskOk]
  simp

end

end QED.FourLoop.GroupV.Path.FormC.Trace.DirectWide

end
