/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Combine

/-! # Indexed insertion with separately supplied exact source values -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.RowGen

open FastC
open QED.Algebra.RatCert.Replay
open QED.FourLoop.SetThree.Num (toFour)

noncomputable section

def lowerTest (A : Bank) (t : Table) (r : Nat) (ss : List Slot) :=
  ss.all fun s => (s.cell t).ok A r && s.cache t

def lowerOK (A : Bank) (t : Table) (r : Nat) (ss : List Slot) : Prop :=
  ∀ s ∈ ss, (s.cell t).ok A r = true ∧ s.cache t = true

theorem checkedLower (A : Bank) (t : Table) (r : Nat) (ss : List Slot)
    (h : lowerTest A t r ss = true) : lowerOK A t r ss :=
  fun s hs => Bool.and_eq_true_iff.mp (List.all_eq_true.mp h s hs)

def requires (A : Bank) (xs : Strip) : Prop :=
  ∀ l ∈ xs, Known A l.a.src.key (l.slots.map Slot.src)

theorem requireNil (A : Bank) : requires A [] := by simp [requires]

theorem requireCons (A : Bank) (l : Lane) (xs : Strip)
    (h : Known A l.a.src.key (l.slots.map Slot.src)) (hs : requires A xs) :
    requires A (l :: xs) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h
  · exact hs _ hb

def needsIf (P : Prop) (A : Bank) (xs : Strip) : Prop := P → requires A xs

theorem needsNil (P : Prop) (A : Bank) : needsIf P A [] :=
  fun _ => requireNil A

theorem needsCons (P : Prop) (A : Bank) (l : Lane) (xs : Strip)
    (h : P → Known A l.a.src.key (l.slots.map Slot.src))
    (hs : needsIf P A xs) : needsIf P A (l :: xs) :=
  fun hp => requireCons A l xs (h hp) (hs hp)

def staged (A : Bank) (t : Table) (K : Den) (xs : Strip) (start count : Nat) : Prop :=
  requires A xs → Valid A t K xs start count

theorem stagedNil (A : Bank) (t : Table) (K : Den) (n : Nat) : staged A t K [] n n :=
  fun _ => FastC.empty A t K n

theorem stagedCons (A : Bank) (t : Table) (K : Den) (a : Link) (ss : List Slot)
    (xs : Strip) (i m n r length : Nat)
    (hu : a.up A K = true) (hr : Nat.ble K.pole r = true)
    (hs : lowerOK A t r ss) (hl : ss.length = length)
    (hm : Nat.beq (Nat.add i length) m = true)
    (ht : staged A t K xs m n) : staged A t K (⟨i, a, ss⟩ :: xs) i n := by
  intro needs
  exact prepend A t K a ss xs i m n r hu hr
    ⟨needs _ (List.mem_cons_self), hs⟩ (hl.symm ▸ hm)
    (ht fun _ h => needs _ (List.mem_cons_of_mem _ h))

def size (ss : List Slot) (n : Nat) : Prop := ss.length = n

theorem sizeOf (ss : List Slot) (n : Nat) (h : Nat.beq ss.length n = true) : size ss n :=
  Nat.beq_eq.mp h

def columnTest (A : Bank) (t : Table) (K : Den) (xs : Strip) (o : Out) : Bool :=
  let f := field t o.col
  let d := o.dest t K
  let g := short f.g o.q
  Nat.blt 0 o.col && Nat.ble o.q f.g.q && safe d.key && d.den.good A &&
    Nat.ble (5 + d.den.pole) o.q && o.ps.agree xs o.col f &&
    g.equal ⟨Grid.rec (fun w n q => o.ps.dot xs ⟨w, n, q⟩) f.g,
      o.ps.count * magnitude o.q f, span f, true⟩ (d.num.read g)

theorem columnTest_eq (A : Bank) (t : Table) (K : Den) (xs : Strip) (o : Out) :
    columnTest A t K xs o = o.test A t K xs := by
  unfold columnTest Out.test
  cases (field t o.col).g
  rfl

def columns (A : Bank) (t : Table) (K : Den) (xs : Strip) (os : List Out) : Bool :=
  List.rec true (fun o _ b => columnTest A t K xs o && b) os

def partOK (A : Bank) (p : Part) : Prop := p.Valid A

def columnOK (A : Bank) (t : Table) (K : Den) (xs : Strip) (os : List Out) : Prop :=
  columns A t K xs os = true

theorem checkedColumns (A : Bank) (t : Table) (K : Den) (xs : Strip) (os : List Out)
    (h : columns A t K xs os = true) : columnOK A t K xs os := h

def badColumn (A : Bank) (t : Table) (K : Den) (xs : Strip) (o : Out) : Prop :=
  columnTest A t K xs o = false

def badCoverage (xs : Strip) (os : List Out) (n : Nat) : Prop :=
  complete xs os n = false

def slotSources (ss : List Slot) := ss.map Slot.src

/-- The checked indexed witness certifies the part if the original labels have their values. -/
theorem partOf (A : Bank) (t : Table) (K : Den) (xs : Strip) (os : List Out) (n : Nat)
    (hx : staged A t K xs 0 n) (ho : columns A t K xs os = true)
    (hc : complete xs os n = true) (h : requires A xs) : partOK A (witness t K xs os) := by
  apply sound A t K xs os n (hx h) _ hc
  simpa only [columns, allOK, columnTest_eq] using ho

def hasPart (A : Bank) (xs : Strip) (p : Part) : Prop :=
  requires A xs → partOK A p

theorem partFrom (A : Bank) (t : Table) (K : Den) (xs : Strip)
    (os : List Out) (n : Nat) (hx : staged A t K xs 0 n)
    (ho : columns A t K xs os = true) (hc : complete xs os n = true) :
    requires A xs → partOK A (witness t K xs os) :=
  partOf A t K xs os n hx ho hc

def partIf (P : Prop) (A : Bank) (p : Part) : Prop := P → partOK A p

theorem partUsing (P : Prop) (A : Bank) (t : Table) (K : Den) (xs : Strip)
    (os : List Out) (n : Nat) (hx : staged A t K xs 0 n)
    (ho : columns A t K xs os = true) (hc : complete xs os n = true)
    (hn : needsIf P A xs) : partIf P A (witness t K xs os) :=
  fun h => partFrom A t K xs os n hx ho hc (hn h)

def partsOK (A : Bank) (ps : List Part) : Prop := ∀ p ∈ ps, partOK A p

theorem noParts (A : Bank) : partsOK A [] := by simp [partsOK]

theorem addPart (A : Bank) (p : Part) (ps : List Part)
    (hp : partOK A p) (hs : partsOK A ps) : partsOK A (p :: ps) := by
  intro s h
  rcases List.mem_cons.mp h with rfl | h
  · exact hp
  · exact hs _ h

def sumsOK (A : Bank) (ms : List Merge) : Prop := ms.all (Merge.ok A) = true

theorem joinSums (A : Bank) (a b : List Merge)
    (ha : sumsOK A a) (hb : sumsOK A b) : sumsOK A (a ++ b) := by
  unfold sumsOK at *
  rw [List.all_append, ha, hb]
  rfl

/-- Exact upper evidence and the checked insertion and merge certify the stated target. -/
theorem closeRow (A : Bank) (S : QED.Algebra.RowCert.Side) (xs ys : List Term)
    (ps : List Part) (ms : List Merge) (hp : partsOK A ps) (hm : sumsOK A ms)
    (hi : xs.Perm (start ps))
    (hl : (finish ps).Perm (left ms)) (hr : ys.Perm (right ms))
    (origin : Origin A S xs) : Certified A S ys := by
  refine ⟨⟨ps, ms⟩, ?_, hp, hl, hr, List.all_eq_true.mp hm⟩
  refine origin.mono fun d z h => h.trans ?_
  exact (hi.map fun t : Term => Term.val A t d z).sum_eq

def closing (A : Bank) (S : QED.Algebra.RowCert.Side) (xs ys : List Term)
    (ps : List Part) : Prop :=
  partsOK A ps → Origin A S xs → Certified A S ys

theorem closePartial (A : Bank) (S : QED.Algebra.RowCert.Side) (xs ys : List Term)
    (ps : List Part) (ms : List Merge) (hm : sumsOK A ms) (hi : xs.Perm (start ps))
    (hl : (finish ps).Perm (left ms)) (hr : ys.Perm (right ms)) : closing A S xs ys ps :=
  fun hp ho => closeRow A S xs ys ps ms hp hm hi hl hr ho

theorem stockValue (vs : List (Nat × StoredValue)) (k : Nat) (v : StoredValue) (i : Nat)
    (hv : QED.FourLoop.GroupV.Path.HaveValues
      QED.FourLoop.GroupV.SetThree.Path.Common.factors
      QED.FourLoop.GroupV.SetThree.Path.Common.templates
      QED.FourLoop.GroupV.SetThree.Path.Common.changes
      QED.FourLoop.GroupV.SetThree.Path.Common.zeroSectors vs)
    (he : vs[i]? = some (k, v)) :
    QED.FourLoop.GroupV.Path.HasValue toFour
      QED.FourLoop.GroupV.SetThree.Path.Common.factors k v :=
  hv toFour (QED.FourLoop.GroupV.SetThree.pathAssumptions_toFour
    QED.FourLoop.GroupV.SetThree.Path.Common.factors_ok
    QED.FourLoop.GroupV.SetThree.Path.Common.trueSources) _ (List.mem_of_getElem? he)

theorem stockKnown (A : Bank) (c : Nat → Nat) (k : Nat) (v : StoredValue)
    (ss : List Slot)
    (chart : Chart A QED.FourLoop.GroupV.SetThree.Path.Common.factors c)
    (hv : QED.FourLoop.GroupV.Path.HasValue toFour
      QED.FourLoop.GroupV.SetThree.Path.Common.factors k v)
    (eq : record c unit v = slotSources ss) : Known A k (slotSources ss) :=
  eq ▸ known_of_value chart hv

def knownIf (P : Prop) (A : Bank) (k : Nat) (ss : List Slot) : Prop :=
  P → Known A k (slotSources ss)

theorem knownUsing (P : Prop) (A : Bank) (F : Nat → Factor) (c : Nat → Nat)
    (k : Nat) (v : StoredValue) (ss : List Slot)
    (chart : Chart A F c) (hv : P → QED.FourLoop.GroupV.Path.HasValue toFour F k v)
    (eq : record c unit v = slotSources ss) : knownIf P A k ss :=
  fun h => eq ▸ known_of_value chart (hv h)

theorem sameSources (c : Nat → Nat) (v : StoredValue) (ss : List Slot)
    (eq : record c unit v = ss.map Slot.src) : record c unit v = ss.map Slot.src := eq

theorem falseEq : false = false := rfl

theorem reindex {A : Bank} {F : Nat → Factor} {c : Nat → Nat}
    {v : StoredValue} {ss : List Slot} {k : Nat}
    (chart : Chart A F c) (hv : QED.FourLoop.GroupV.Path.HasValue toFour F k v)
    (eq : record c unit v = ss.map Slot.src) : Known A k (ss.map Slot.src) :=
  eq ▸ known_of_value chart hv

end

end QED.FourLoop.GroupV.Path.FormC.Trace.RowGen

end
