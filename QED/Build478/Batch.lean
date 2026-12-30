/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Cofactor

/-! # Column checks with stored lengths and previously verified denominators -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open Three
open QED.Algebra.RatCert.Replay

noncomputable section

def measured (ss : List Slot) (n : Nat) : Prop := ss.length = n

theorem sameSize (v : StoredValue) (es : List Entry) (n : Nat)
    (h : Nat.beq es.length n = true) : measured (inOrder v es) n := by
  have e := congrArg List.length (slots_src localIndex v es 0)
  simp only [List.length_map, List.length_range'] at e
  exact e.trans (Nat.beq_eq.mp h)

theorem prependKnown (t : Table) (K : Den) (a : Link) (ss : List Slot)
    (xs : Strip) (i m n r length : Nat)
    (hu : a.up bank K = true) (hr : Nat.ble K.pole r = true)
    (hp : Ready bank t r a.src.key ss) (hl : measured ss length)
    (hm : Nat.beq (Nat.add i length) m = true) (ht : Valid bank t K xs m n) :
    Valid bank t K (⟨i, a, ss⟩ :: xs) i n := by
  unfold measured at hl
  exact prepend bank t K a ss xs i m n r hu hr hp (hl.symm ▸ hm) ht

def innerTest (xs : Strip) (k q d : Nat) (y : Num) (ps : Picks) (h : Head) : Bool :=
  Head.rec (fun _ _ _ _ p g a b c z =>
    Grid.rec (fun w n depth =>
      let full : Grid := ⟨w,n,depth⟩
      let cut : Grid := ⟨w,n,q⟩
      let small : Field := ⟨0, unit, full, a, b, 0, 0⟩
      Nat.ble q depth && Nat.ble (5 + (d + p)) q && ps.agree xs k small &&
        cut.equal ⟨ps.dot xs full, ps.count * (q * min b z * a * c), b + z - 1, true⟩
          (y.read cut)) g) h

def cheap (hs : Heads) (K : Den) (xs : Strip) (o : Out) :=
  Nat.blt 0 o.col && Nat.blt o.col hs.length &&
    innerTest xs o.col o.q K.pole o.dst o.ps (fetch (default : Head) hs o.col)

theorem cheap_sound {hs : Heads} {K : Den} {xs : Strip} {o : Out}
    (hh : headers hs) (hd : K.good bank = true) (ht : cheap hs K xs o = true) :
    o.test bank (deck hs) K xs = true := by
  obtain ⟨hi, he⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hpos, hlt⟩ := Bool.and_eq_true_iff.mp hi
  let h := fetch (default : Head) hs o.col
  have hx : hs[o.col]? = some h := by
    simp [h, fetch_eq, List.getElem?_eq_getElem (Nat.blt_eq.mp hlt)]
  have hf : field (deck hs) o.col = h.view localIndex := by
    simp [field, deck, table, fetch_eq, List.getElem?_map, hx]
  have hg : h.ok bank localIndex = true := List.all_eq_true.mp hh _ (List.mem_of_getElem? hx)
  simp only [Head.ok, Bool.and_eq_true, Nat.beq_eq] at hg
  simp only [Out.test, Out.dest, hf, Head.view, Bool.and_eq_true, times_pole, hg.2]
  refine ⟨⟨⟨⟨⟨⟨hpos, ?_⟩, hg.1.1.1⟩, times_good hd hg.1.1.2⟩, ?_⟩, ?_⟩, ?_⟩
  all_goals
    change innerTest xs o.col o.q K.pole o.dst o.ps h = true at he
    generalize h = t at he ⊢
    cases t with
    | mk key k u ids pole g a b c z =>
      cases g
      simp only [innerTest, Bool.and_eq_true] at he
      first | exact he.1.1.1 | exact he.1.1.2 | exact he.1.2 | exact he.2

def batchTest (hs : Heads) (K : Den) (xs : Strip) (os : List Out) : Bool :=
  List.rec true (fun o _ r => cheap hs K xs o && r) os

theorem batchValid (hs : Heads) (K : Den) (xs : Strip) (os : List Out)
    (hh : headers hs) (hd : K.good bank = true)
    (ht : batchTest hs K xs os = true) : validCols (deck hs) K xs os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    change (_ && batchTest hs K xs os) = true at ht
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ht
    exact Bool.and_eq_true_iff.mpr ⟨cheap_sound hh hd a, ih b⟩

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
