/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Powers

/-! # Stored slots in order, with checked lower residues and complements -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open QED.Algebra.RatCert.Replay

noncomputable section

structure Head where
  key : Nat
  k : Nat
  u : Nat
  ids : List Nat
  pole : Nat
  g : Grid
  bx : Nat
  zx : Nat
  byy : Nat
  zy : Nat
  deriving Inhabited

abbrev Heads := List Head

def Head.d (c : Nat → Nat) (h : Head) : Den := ⟨h.k, h.ids.map c⟩

def Head.view (c : Nat → Nat) (h : Head) : Field :=
  ⟨h.key, h.d c, h.g, h.bx, h.zx, h.byy, h.zy⟩

def table (c : Nat → Nat) (hs : Heads) := hs.map (Head.view c)

def Head.ok (A : Bank) (c : Nat → Nat) (h : Head) : Bool :=
  safe h.key && (h.d c).good A && extend 0 h.u h.ids && Nat.beq (h.d c).pole h.pole

structure Entry where
  col : Nat
  data : Nat
  out : Num
  k : Nat
  ids : List Nat
  q : Nat

def orig (c : Nat → Nat) (v : StoredValue) (i : Nat) : Term :=
  let x := columnAndPowers v.x i
  ⟨x % 2 ^ 64, .slot v i, unit.times (fromWord c (functionInteger v.x i) (x / 2 ^ 64))⟩

def Entry.gap (c : Nat → Nat) (e : Entry) : Den := ⟨e.k, e.ids.map c⟩

def Entry.slot (c : Nat → Nat) (v : StoredValue) (i : Nat) (e : Entry) : Slot :=
  ⟨e.col, e.data, e.out, orig c v i, e.gap c, e.q⟩

def Entry.check (A : Bank) (c : Nat → Nat) (hs : Heads) (r : Nat) (v : StoredValue)
    (i : Nat) (e : Entry) : Bool :=
  let h := fetch (default : Head) hs e.col
  let g := short h.g e.q
  Nat.blt e.col hs.length && Nat.beq (Nat.mul (functionInteger v.x i) e.k) h.k &&
    extend (columnAndPowers v.x i / 2 ^ 64) h.u e.ids &&
    Nat.ble (5 + r + h.pole) e.q &&
    (e.slot c v i).cache (table c hs) &&
    g.equal (scale g A (e.gap c) ((Num.slot v i).read g)) (e.out.read g)

theorem Entry.sound {A : Bank} {c : Nat → Nat} {hs : Heads} {r : Nat} {v : StoredValue}
    {i : Nat} {e : Entry} (hh : hs.all (Head.ok A c) = true)
    (ht : e.check A c hs r v i = true) :
    ((e.slot c v i).cell (table c hs)).ok A r = true ∧
      (e.slot c v i).cache (table c hs) = true := by
  simp only [check, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at ht
  obtain ⟨⟨⟨⟨⟨hi, hk⟩, hw⟩, hq⟩, hc⟩, he⟩ := ht
  let h := fetch (default : Head) hs e.col
  have ex : hs[e.col]? = some h := by
    simp [h, fetch_eq, List.getElem?_eq_getElem hi]
  have ef : field (table c hs) e.col = h.view c := by
    simp [field, table, fetch_eq, List.getElem?_map, ex]
  have hy := List.all_eq_true.mp hh _ (List.mem_of_getElem? ex)
  change h.ok A c = true at hy
  simp only [Head.ok, Bool.and_eq_true, Nat.beq_eq] at hy
  obtain ⟨⟨⟨hsafe, hgood⟩, hup⟩, hpole⟩ := hy
  have ho : expand c 0 (List.range 64) = [] := by simp [expand, digit]
  have hh := extend_perm c hup
  rw [ho, List.nil_append] at hh
  have ke : (orig c v i).den.k * (e.gap c).k = (h.d c).k := by
    change (1 * functionInteger v.x i) * e.k = h.k
    rw [one_mul]
    exact hk
  have pe : ((orig c v i).den.ids ++ (e.gap c).ids).Perm (h.d c).ids :=
    (extend_perm c hw).trans hh.symm
  have ec : (orig c v i).key = h.key := by
    have hp := hc
    simp only [Slot.cache, slot, ef, Head.view, Bool.and_eq_true, Nat.beq_eq] at hp
    exact hp.1.1
  refine ⟨?_, hc⟩
  simp only [Slot.cell, slot, ef, Head.view, Cell.ok, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨ec.symm ▸ hsafe, good_left ke pe hgood⟩, hgood⟩,
    fit_of_perm ke pe⟩, hpole.symm ▸ hq⟩, he⟩

def slots (c : Nat → Nat) (v : StoredValue) (es : List Entry) (i : Nat) : List Slot :=
  List.rec (motive := fun _ => Nat → List Slot) (fun _ => [])
    (fun e _ f j => e.slot c v j :: f (Nat.succ j)) es i

def checks (A : Bank) (c : Nat → Nat) (hs : Heads) (r : Nat) (v : StoredValue)
    (es : List Entry) (i : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun e _ f j => e.check A c hs r v j && f (Nat.succ j)) es i

theorem slots_src (c : Nat → Nat) (v : StoredValue) (es : List Entry) (i : Nat) :
    (slots c v es i).map Slot.src = (List.range' i es.length).map (orig c v) := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    change orig c v i :: (slots c v es (i+1)).map Slot.src = _
    rw [ih, List.length_cons, List.range'_succ]
    rfl

theorem checks_sound {A : Bank} {c : Nat → Nat} {hs : Heads} {r : Nat} {v : StoredValue}
    (hh : hs.all (Head.ok A c) = true) (es : List Entry) (i : Nat)
    (ht : checks A c hs r v es i = true) :
    ∀ s ∈ slots c v es i, (s.cell (table c hs)).ok A r = true ∧
      s.cache (table c hs) = true := by
  induction es generalizing i with
  | nil => simp [slots]
  | cons e es ih =>
    change (e.check A c hs r v i && checks A c hs r v es (i+1)) = true at ht
    obtain ⟨he, hn⟩ := Bool.and_eq_true_iff.mp ht
    intro s h
    change s ∈ e.slot c v i :: slots c v es (i+1) at h
    rcases List.mem_cons.mp h with rfl | h
    · exact Entry.sound hh he
    · exact ih _ hn _ h

/-- The list supplies every stored position once, in the order of the record. -/
theorem assembled (A : Bank) (c : Nat → Nat) (hs : Heads) (r k : Nat) (v : StoredValue)
    (es : List Entry) (hh : hs.all (Head.ok A c) = true)
    (hv : Known A k (record c unit v)) (hn : Nat.beq es.length v.n = true)
    (ht : checks A c hs r v es 0 = true) :
    Ready A (table c hs) r k (slots c v es 0) := by
  refine ⟨?_, checks_sound hh es 0 ht⟩
  rw [slots_src, Nat.beq_eq.mp hn, ← List.range_eq_range']
  exact hv

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
