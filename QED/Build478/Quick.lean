/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Normal

/-! # Exposing common arithmetic arguments before the kernel checks a batch -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open Three
open QED.Algebra.RatCert.Replay

noncomputable section

def normLink (k : Nat) (v : StoredValue) (i : Nat) (E K gap : Den) (g : Grid) (x : Num) :=
  safe k && E.good bank && K.good bank && K.fits gap E &&
    Nat.ble (5 + E.pole) g.q && g.equal ((Num.slot v i).read g) (scale g bank gap (x.read g))

theorem link (k : Nat) (v : StoredValue) (i : Nat) (E K gap : Den) (g : Grid) (x : Num)
    (h : normLink k v i E K gap g x = true) :
    Link.up bank K ⟨numbered k v i E, x, gap, g⟩ = true := by
  simp only [Link.up, numbered, normLink, Bool.and_eq_true] at *
  exact ⟨⟨h.1.1, decide_eq_true (Nat.ble_eq.mp h.1.2)⟩, h.2⟩

def timesLocal (g : Grid) (u : Nat) (ids : List Nat) (x : Code) : Code :=
  List.rec (motive := fun _ => Code)
    ⟨g.low (Nat.mul u x.x), Nat.mul u x.B, x.z, x.ok⟩
    (fun i _ y => step g (bank.f (localIndex i)) y) ids

theorem timesLocal_eq (g : Grid) (u : Nat) (ids : List Nat) (x : Code) :
    timesLocal g u ids x = scale g bank ⟨u, ids.map localIndex⟩ x := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    change step g (bank.f (localIndex i)) (timesLocal g u ids x) = _
    rw [ih]
    rfl

def atGrid (v : StoredValue) (i r key hk u pole w n Q : Nat) (e : Entry) : Bool :=
  Entry.rec (fun _ data out k ids q =>
    let g : Grid := ⟨w, n, q⟩
    let h : Grid := ⟨w, n, Q⟩
    let f := columnAndPowers v.x i
    Nat.beq (Nat.mul (functionInteger v.x i) k) hk && extend (f / 2 ^ 64) u ids &&
      Nat.ble (5 + r + pole) q && Nat.beq (f % 2 ^ 64) key &&
      Nat.beq (residue h out) data &&
      g.equal (timesLocal g k ids ((Num.slot v i).read g)) (out.read g)) e

def fastEntry (hs : Heads) (r : Nat) (v : StoredValue) (i : Nat) (e : Entry) : Bool :=
  Nat.blt e.col hs.length &&
    Head.rec (fun key hk u _ pole g _ _ b z =>
      Grid.rec (fun w n q => inside ⟨w,n,q⟩ b z e.out &&
        atGrid v i r key hk u pole w n q e) g) (fetch (default : Head) hs e.col)

theorem fastEntry_ok {hs : Heads} {r : Nat} {v : StoredValue} {i : Nat} {e : Entry}
    (h : fastEntry hs r v i e = true) : e.check bank localIndex hs r v i = true := by
  obtain ⟨hi, hp⟩ := Bool.and_eq_true_iff.mp h
  have hmem : e.col < hs.length := Nat.blt_eq.mp hi
  let x := fetch (default : Head) hs e.col
  have ex : hs[e.col]? = some x := by simp [x, fetch_eq, List.getElem?_eq_getElem hmem]
  have ef : field (table localIndex hs) e.col = x.view localIndex := by
    simp [field, table, fetch_eq, List.getElem?_map, ex]
  generalize hx : fetch (default : Head) hs e.col = y at hp ⊢
  change field (table localIndex hs) e.col = (fetch (default : Head) hs e.col).view localIndex
    at ef
  rw [hx] at ef
  cases e with
  | mk col data out k ids q =>
    cases y with
    | mk key hk u ls pole g a b c d =>
      cases g with
      | mk w n Q =>
        simp only [Entry.check, Slot.cache, Entry.slot, Entry.gap, ef, Head.view,
          orig, short, Bool.and_eq_true, hi, true_and, hx]
        simp only [atGrid, Bool.and_eq_true, timesLocal_eq] at hp
        obtain ⟨ho, ⟨⟨⟨⟨⟨hk, hw⟩, hq⟩, hkey⟩, hb⟩, ha⟩⟩ := hp
        exact ⟨⟨⟨⟨hk, hw⟩, hq⟩, ⟨⟨hkey, ho⟩, hb⟩⟩, ha⟩

def quickChecks (hs : Heads) (r : Nat) (v : StoredValue) (es : List Entry) (i : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun e _ f j => fastEntry hs r v j e && f (Nat.succ j)) es i

theorem quick_valid {hs : Heads} {r : Nat} {v : StoredValue} {es : List Entry} {i : Nat}
    (ht : quickChecks hs r v es i = true) : checks bank localIndex hs r v es i = true := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    change (fastEntry hs r v i e && quickChecks hs r v es (i+1)) = true at ht
    obtain ⟨he, hr⟩ := Bool.and_eq_true_iff.mp ht
    exact Bool.and_eq_true_iff.mpr ⟨fastEntry_ok he, ih hr⟩

theorem prepareFast (hs : Heads) (r k : Nat) (v : StoredValue) (es : List Entry)
    (hh : headers hs) (hv : Known bank k (record localIndex unit v))
    (hn : Nat.beq es.length v.n = true) (ht : quickChecks hs r v es 0 = true) :
    certifiedLower (deck hs) r k (inOrder v es) :=
  assembled bank localIndex hs r k v es hh hv hn (quick_valid ht)

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
