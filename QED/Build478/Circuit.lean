/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Scalar
public import QED.FourLoop.GroupV.Path.FormC.RowSound

/-!
# Indexed columns with reused lower residues

A positive column index determines the key, the lower denominator and the grid.
The zero index is reserved for failed lookups.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open QED.Algebra.RowCert (Pol2)
open QED.Algebra.RatCert.Replay

noncomputable section

structure Field where
  key : Nat
  den : Den
  g : Grid
  bx : Nat
  zx : Nat
  byy : Nat
  zy : Nat
  deriving Inhabited

abbrev Table := List Field

def field (t : Table) (k : Nat) := fetch (default : Field) t k

structure Slot where
  col : Nat
  data : Nat
  out : Num
  src : Term
  gap : Den
  q : Nat
  deriving Inhabited

def Slot.cell (t : Table) (s : Slot) : Cell :=
  let f := field t s.col
  ⟨⟨s.src, s.out, s.gap, short f.g s.q⟩, f.den⟩

def Slot.cache (t : Table) (s : Slot) : Bool :=
  let f := field t s.col
  Nat.beq s.src.key f.key && inside f.g f.byy f.zy s.out &&
    Nat.beq (residue f.g s.out) s.data

def Ready (A : Bank) (t : Table) (r k : Nat) (ss : List Slot) : Prop :=
  Known A k (ss.map Slot.src) ∧ ∀ s ∈ ss, (s.cell t).ok A r = true ∧ s.cache t = true

structure Lane where
  start : Nat
  a : Link
  slots : List Slot

def Lane.line (t : Table) (l : Lane) : Line := ⟨l.a, l.slots.map (Slot.cell t)⟩

def Lane.pairs (t : Table) (K : Den) (l : Lane) : List Pair := (l.line t).pairs K

abbrev Strip := List Lane

def baseLane : Lane := ⟨0, ⟨default, .one, unit, default⟩, []⟩

def atLane (xs : Strip) (i : Nat) : Lane := fetch baseLane xs i

def atSlot (xs : Strip) (i j : Nat) : Slot :=
  fetch (default : Slot) (atLane xs i).slots j

def atX (xs : Strip) (i : Nat) : Num := (atLane xs i).a.out

def ordinal (xs : Strip) (i j : Nat) : Nat := Nat.add (atLane xs i).start j

def Picks.items (xs : Strip) : Picks → List (Num × Num)
  | .stop => []
  | .pick i j p => (atX xs i, (atSlot xs i j).out) :: p.items xs

def Picks.count (ps : Picks) : Nat :=
  Picks.rec 0 (fun _ _ _ n => Nat.succ n) ps

def Picks.whereAt (xs : Strip) : Picks → List Nat
  | .stop => []
  | .pick i j p => ordinal xs i j :: p.whereAt xs

def Picks.mask (xs : Strip) (ps : Picks) : Nat :=
  Picks.rec 0 (fun i j _ r => Nat.add (Nat.shiftLeft 1 (ordinal xs i j)) r) ps

def Picks.agree (xs : Strip) (k : Nat) (f : Field) (ps : Picks) : Bool :=
  Picks.rec true (fun i j _ r =>
    Nat.beq (atSlot xs i j).col k && inside f.g f.bx f.zx (atX xs i) && r) ps

def Picks.dot (xs : Strip) (g : Grid) (ps : Picks) : Nat :=
  Picks.rec 0 (fun i j _ r =>
    Nat.add (Nat.mul (residue g (atX xs i)) (atSlot xs i j).data) r) ps

structure Out where
  col : Nat
  q : Nat
  dst : Num
  ps : Picks

def Out.dest (t : Table) (K : Den) (o : Out) : Term :=
  let f := field t o.col
  ⟨f.key, o.dst, K.times f.den⟩

def Out.expr (t : Table) (K : Den) (xs : Strip) (o : Out) : Dot :=
  ⟨o.dest t K, short (field t o.col).g o.q, o.ps.items xs⟩

def magnitude (q : Nat) (f : Field) : Nat := q * min f.zx f.zy * f.bx * f.byy

def span (f : Field) := f.zx + f.zy - 1

def Out.test (A : Bank) (t : Table) (K : Den) (xs : Strip) (o : Out) : Bool :=
  let f := field t o.col
  let g := short f.g o.q
  let d := o.dest t K
  Nat.blt 0 o.col && Nat.ble o.q f.g.q && safe d.key && d.den.good A &&
    Nat.ble (5 + d.den.pole) o.q && o.ps.agree xs o.col f &&
    g.equal ⟨o.ps.dot xs f.g, o.ps.count * magnitude o.q f, span f, true⟩ (d.num.read g)

def seq (t : Table) (K : Den) (xs : Strip) := xs.flatMap (Lane.pairs t K)

def destination (t : Table) (K : Den) (xs : Strip) (os : List Out) :=
  os.map (Out.expr t K xs)

def witness (t : Table) (K : Den) (xs : Strip) (os : List Out) : Part :=
  ⟨K, xs.map (Lane.line t), destination t K xs os⟩

def weight (xs : Strip) (os : List Out) : Nat :=
  List.rec 0 (fun o _ n => Nat.add (o.ps.mask xs) n) os

def countAll (os : List Out) : Nat :=
  List.rec 0 (fun o _ n => Nat.add o.ps.count n) os

def allOK (A : Bank) (t : Table) (K : Den) (xs : Strip) (os : List Out) : Bool :=
  List.rec true (fun o _ b => o.test A t K xs && b) os

theorem after_eq {α : Type} (xs : List α) (i : Nat) : after xs i = xs.drop i := by
  induction i with
  | zero => simp [after]
  | succ i ih =>
    change List.rec (motive := fun _ : List α => List α) [] (fun _ ts _ => ts)
      (after xs i) = xs.drop (i+1)
    rw [ih, ← List.drop_drop]
    cases xs.drop i <;> rfl

theorem fetch_eq {α : Type} (z : α) (xs : List α) (i : Nat) :
    fetch z xs i = xs[i]?.getD z := by
  unfold fetch
  rw [after_eq, ← List.head?_drop]
  cases xs.drop i <;> rfl

def Positioned (t : Table) (K : Den) (xs : Strip) (base : Nat) : Prop :=
  ∀ (i : Nat) (l : Lane), xs[i]? = some l → ∀ (j : Nat) (s : Slot), l.slots[j]? = some s →
  (seq t K xs)[l.start + j - base]? =
    some ⟨s.src.key, K.times (field t s.col).den, l.a.out, s.out⟩ ∧ base ≤ l.start

structure Valid (A : Bank) (t : Table) (K : Den) (xs : Strip) (base n : Nat) : Prop where
  lines : ∀ l ∈ xs, (l.line t).Valid A K
  caches : ∀ l ∈ xs, ∀ s ∈ l.slots, s.cache t = true
  pos : Positioned t K xs base
  size : base + (seq t K xs).length = n

theorem empty (A : Bank) (t : Table) (K : Den) (n : Nat) : Valid A t K [] n n := by
  constructor <;> simp [Positioned, seq]

theorem pair_length (t : Table) (K : Den) (l : Lane) :
    (l.pairs t K).length = l.slots.length := by simp [Lane.pairs, Lane.line, Line.pairs]

theorem prepend (A : Bank) (t : Table) (K : Den) (a : Link) (ss : List Slot)
    (xs : Strip) (i m n r : Nat)
    (hu : a.up A K = true) (hr : Nat.ble K.pole r = true)
    (hp : Ready A t r a.src.key ss) (hm : Nat.beq (Nat.add i ss.length) m = true)
    (ht : Valid A t K xs m n) : Valid A t K (⟨i, a, ss⟩ :: xs) i n := by
  have eq : i + ss.length = m := Nat.beq_eq.mp hm
  subst m
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | h
    · refine ⟨hu, ?_, ?_⟩
      · intro b hb
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
        exact Cell.weaken (hp.2 s hs).1 (Nat.ble_eq.mp hr)
      · simpa [Lane.line, Slot.cell, Function.comp_def] using hp.1
    · exact ht.lines l h
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | h
    · exact fun s hs => (hp.2 s hs).2
    · exact ht.caches l h
  · intro u l hl j s hs
    rw [seq, List.flatMap_cons]
    cases u with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
      subst l
      have hj : j < ss.length := (List.getElem?_eq_some_iff.mp hs).choose
      simp only [Nat.add_sub_cancel_left, le_refl, and_true]
      rw [List.getElem?_append_left (by rw [pair_length]; exact hj)]
      simp [Lane.pairs, Line.pairs, Lane.line, List.getElem?_map, hs, Slot.cell]
    | succ u =>
      have p := ht.pos u l hl j s hs
      have h : ss.length ≤ l.start + j - i := by omega
      rw [List.getElem?_append_right (by rw [pair_length]; exact h), pair_length]
      change (seq t K xs)[l.start + j - i - ss.length]? = _ ∧ _
      rw [Nat.sub_sub]
      exact ⟨p.1, by omega⟩
  · simpa [seq, pair_length, ← Nat.add_assoc] using ht.size

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
