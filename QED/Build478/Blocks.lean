/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Batch

/-! # Simultaneous lower checks reusing the scale of a common list of factors -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open QED.Algebra.RatCert.Replay
open Three

noncomputable section

def localCode (g : Grid) (ids : List Nat) := timesLocal g 1 ids ⟨1,1,0,true⟩

theorem applyLocal (g : Grid) (k : Nat) (ids : List Nat) (x : Code) :
    scaled g k (localCode g ids) x = timesLocal g k ids x := by
  unfold localCode
  rw [timesLocal_eq, timesLocal_eq, ← directScale_eq, ← directScale_eq]
  exact scaled_eq _ _ _ _

def checkOne (hs : Heads) (r : Nat) (v : StoredValue) (i : Nat) (e : Entry) : Bool :=
  Entry.rec (fun col data out k ids q =>
    Nat.blt col hs.length &&
    Head.rec (fun key hk u _ pole shape _ _ b z =>
      Grid.rec (fun w n depth =>
        let g : Grid := ⟨w, n, q⟩
        let h : Grid := ⟨w, n, depth⟩
        let f := columnAndPowers v.x i
        inside h b z out &&
        (Nat.beq (Nat.mul (functionInteger v.x i) k) hk && extend (f / 2 ^ 64) u ids &&
          Nat.ble (5 + r + pole) q && Nat.beq (f % 2 ^ 64) key &&
          Nat.beq (residue h out) data &&
          g.equal (scaled g k (localCode g ids) ((Num.slot v i).read g)) (out.read g)))
        shape) (fetch (default : Head) hs col)) e

theorem checkOne_eq (hs : Heads) (r : Nat) (v : StoredValue) (i : Nat) (e : Entry) :
    checkOne hs r v i e = fastEntry hs r v i e := by
  cases e with
  | mk col data out k ids q =>
    simp only [checkOne, fastEntry]
    cases fetch (default : Head) hs col with
    | mk key hk u ls pole shape a b c d =>
      cases shape
      simp only [atGrid, applyLocal]

def allEntries (hs : Heads) (r : Nat) (v : StoredValue) (es : List Entry) (i : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun e _ f j => checkOne hs r v j e && f (Nat.succ j)) es i

structure Bundle where
  r : Nat
  v : StoredValue
  es : List Entry

def bundleOK (hs : Heads) (b : Bundle) : Bool :=
  Bundle.rec (fun r v es => allEntries hs r v es 0) b

def accepts (hs : Heads) (bs : List Bundle) := bs.all (bundleOK hs) = true

theorem accept (hs : Heads) (bs : List Bundle)
    (h : bs.all (bundleOK hs) = true) : accepts hs bs := h

theorem present (b : Bundle) : some b = some b := rfl

theorem useBundle (hs : Heads) (bs : List Bundle) (j r k : Nat) (v : StoredValue)
    (es : List Entry) (hh : headers hs) (hv : Known bank k (record localIndex unit v))
    (hn : Nat.beq es.length v.n = true)
    (ht : accepts hs bs) (he : bs[j]? = some ⟨r,v,es⟩) :
    certifiedLower (deck hs) r k (inOrder v es) := by
  apply prepareFast _ _ _ _ _ hh hv hn
  unfold accepts at ht
  have ha := List.all_eq_true.mp ht ⟨r,v,es⟩ (List.mem_of_getElem? he)
  change allEntries hs r v es 0 = true at ha
  simpa only [allEntries, checkOne_eq, quickChecks] using ha

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
