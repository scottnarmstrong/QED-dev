/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RowEngine
public import QED.Build478.Cofactor

/-! # Factor complements and one check per shared field -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.RowGen

open FastC

noncomputable section

def fieldTest (A : Bank) (f : Field) : Bool :=
  safe f.key && f.den.good A

def tableOK (A : Bank) (t : Table) : Prop :=
  t.all (fieldTest A) = true

theorem acceptTable (A : Bank) (t : Table) (h : t.all (fieldTest A) = true) :
    tableOK A t := h

theorem atField {A : Bank} {t : Table} (h : tableOK A t) {k : Nat} (hk : k < t.length) :
    fieldTest A (field t k) = true := by
  have e : t[k]? = some (field t k) := by
    simp [field, fetch_eq, List.getElem?_eq_getElem hk]
  exact List.all_eq_true.mp h _ (List.mem_of_getElem? e)

def foldScale (A : Bank) (g : Grid) (k : Nat) (ids : List Nat) (x : Code) : Code :=
  List.rec (motive := fun _ => Code)
    ⟨g.low (Nat.mul k x.x), Nat.mul k x.B, x.z, x.ok⟩
    (fun i _ y => step g (A.f i) y) ids

theorem foldScale_eq (A : Bank) (g : Grid) (k : Nat) (ids : List Nat) (x : Code) :
    foldScale A g k ids x = scale g A ⟨k,ids⟩ x := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    change step g (A.f i) (foldScale A g k ids x) = _
    rw [ih]
    rfl

def cofactorCode (A : Bank) (g : Grid) (ids : List Nat) : Code :=
  foldScale A g 1 ids ⟨1, 1, 0, true⟩

theorem cachedScale_eq (A : Bank) (g : Grid) (k : Nat) (ids : List Nat) (x : Code) :
    scaled g k (cofactorCode A g ids) x = scale g A ⟨k,ids⟩ x := by
  rw [← foldScale_eq]
  induction ids with
  | nil =>
    change scaled g k ⟨g.low (1*1), 1*1, 0, true⟩ x = ⟨g.low (k*x.x), k*x.B, x.z, x.ok⟩
    simp only [scaled, Nat.mul_eq, Nat.add_eq, mod_left, one_mul, zero_add, Bool.true_and]
  | cons i ids ih =>
    have step_assoc (f : Code) :
        scaled g k (step g (A.f i) f) x = step g (A.f i) (scaled g k f x) := by
      simp only [scaled, step, Nat.mul_eq, Nat.add_eq, mod_left, mod_right, Nat.mul_assoc,
        Nat.add_assoc, Bool.and_assoc]
    change scaled g k (step g (A.f i) (cofactorCode A g ids)) x =
      step g (A.f i) (foldScale A g k ids x)
    rw [step_assoc, ih]

def codeScale (A : Bank) (g : Grid) (d : Den) (x : Code) : Code :=
  scaled g d.k (cofactorCode A g d.ids) x

theorem codeScale_eq (A : Bank) (g : Grid) (d : Den) (x : Code) :
    codeScale A g d x = scale g A d x := by
  cases d with
  | mk k ids => exact cachedScale_eq A g k ids x

def slotTest (A : Bank) (t : Table) (r : Nat) (s : Slot) : Bool :=
  let f := field t s.col
  let g := short f.g s.q
  Nat.blt s.col t.length && fastFit s.src.den s.gap f.den &&
    Nat.ble (5 + r + f.den.pole) s.q &&
    g.equal (codeScale A g s.gap (s.src.num.read g)) (s.out.read g) && s.cache t

theorem slotTest_sound {A : Bank} {t : Table} {r : Nat} {s : Slot}
    (ht : tableOK A t) (hs : slotTest A t r s = true) :
    (s.cell t).ok A r = true ∧ s.cache t = true := by
  simp only [slotTest, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, codeScale_eq] at hs
  obtain ⟨⟨⟨⟨hc, hf⟩, hq⟩, he⟩, hcache⟩ := hs
  have h := atField ht hc
  simp only [fieldTest, Bool.and_eq_true] at h
  have hg := fastFit_sound h.2 hf
  have hk : s.src.key = (field t s.col).key := by
    have hc := hcache
    simp only [Slot.cache, Bool.and_eq_true, Nat.beq_eq] at hc
    exact hc.1.1
  refine ⟨?_, hcache⟩
  simp only [Slot.cell, Cell.ok, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hk.symm ▸ h.1, hg.1⟩, h.2⟩, hg.2⟩, decide_eq_true hq⟩, he⟩

def slotsTest (A : Bank) (t : Table) (r : Nat) (ss : List Slot) : Bool :=
  ss.all (slotTest A t r)

theorem acceptLower (A : Bank) (t : Table) (r : Nat) (ss : List Slot)
    (ht : tableOK A t) (h : slotsTest A t r ss = true) : lowerOK A t r ss :=
  fun s hs => slotTest_sound ht (List.all_eq_true.mp h s hs)

def cheapColumn (t : Table) (K : Den) (xs : Strip) (o : Out) : Bool :=
  let f := field t o.col
  let g := short f.g o.q
  Nat.blt 0 o.col && Nat.blt o.col t.length && Nat.ble o.q f.g.q &&
    Nat.ble (5 + (K.pole + f.den.pole)) o.q && o.ps.agree xs o.col f &&
    g.equal ⟨Grid.rec (fun w n q => o.ps.dot xs ⟨w, n, q⟩) f.g,
      o.ps.count * magnitude o.q f, span f, true⟩ (o.dst.read g)

theorem cheapColumn_sound {A : Bank} {t : Table} {K : Den}
    {xs : Strip} {o : Out}
    (ht : tableOK A t) (hk : K.good A = true) (h : cheapColumn t K xs o = true) :
    columnTest A t K xs o = true := by
  simp only [cheapColumn, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨hpos, hi⟩, hb⟩, hq⟩, hr⟩, he⟩ := h
  have hs := atField ht hi
  simp only [fieldTest, Bool.and_eq_true] at hs
  simp only [columnTest, Out.dest, times_pole, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨Nat.blt_eq.mpr hpos, hb⟩, hs.1⟩, times_good hk hs.2⟩, hq⟩,
    hr⟩, he⟩

def testColumns (t : Table) (K : Den) (xs : Strip) (os : List Out) : Bool :=
  os.all (cheapColumn t K xs)

def badCachedColumn (t : Table) (K : Den) (xs : Strip) (o : Out) : Prop :=
  cheapColumn t K xs o = false

theorem acceptColumns (A : Bank) (t : Table) (K : Den) (xs : Strip) (os : List Out)
    (ht : tableOK A t) (hk : K.good A = true) (h : testColumns t K xs os = true) :
    columnOK A t K xs os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    change (_ && testColumns t K xs os) = true at h
    obtain ⟨ho, hr⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨cheapColumn_sound ht hk ho, ih hr⟩

def upTest (A : Bank) (K : Den) (a : Link) : Bool :=
  safe a.src.key && a.src.den.good A && fastFit K a.gap a.src.den &&
    Nat.ble (5 + a.src.den.pole) a.g.q &&
    a.g.equal (a.src.num.read a.g) (codeScale A a.g a.gap (a.out.read a.g))

theorem acceptUp (A : Bank) (K : Den) (a : Link) (h : upTest A K a = true) :
    a.up A K = true := by
  simp only [upTest, Bool.and_eq_true, Nat.ble_eq, codeScale_eq] at h
  obtain ⟨⟨⟨⟨hk, hd⟩, hf⟩, hq⟩, he⟩ := h
  have hg := fastFit_sound hd hf
  simp only [Link.up, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hk, hd⟩, hg.1⟩, hg.2⟩, decide_eq_true hq⟩, he⟩

theorem fastLinks_ok {A : Bank} {m : Merge} {ts : List (Term × Den)}
    (hw : m.W.good A = true) (h : fastLinks m ts = true) :
    m.links A ts = true := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (_ && _ && fastLinks m ts) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨hd, hf⟩ := fastFit_sound hw h.1.2
    simp only [Merge.links, List.all_cons, Bool.and_eq_true]
    exact ⟨⟨⟨beq_iff_eq.mpr h.1.1, hd⟩, hf⟩, ih h.2⟩

def compactCode (A : Bank) (g : Grid) (ts : List (Term × Den)) : Code :=
  List.rec ⟨0, 0, 0, true⟩ (fun t _ x =>
    Code.add g (foldScale A g t.2.k t.2.ids (t.1.num.read g)) x) ts

theorem compactCode_eq (A : Bank) (m : Merge) (ts : List (Term × Den)) :
    compactCode A m.g ts = m.code A ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change Code.add m.g (foldScale A m.g t.2.k t.2.ids (t.1.num.read m.g))
      (compactCode A m.g ts) = _
    rw [foldScale_eq, ih]
    rfl

def sumTest (A : Bank) (m : Merge) : Bool :=
  safe m.key && m.W.good A && Nat.ble (5 + m.W.pole) m.g.q &&
    fastLinks m m.lhs && fastLinks m m.rhs &&
    m.g.equal (compactCode A m.g m.lhs) (compactCode A m.g m.rhs)

theorem sumTest_ok {A : Bank} {m : Merge} (h : sumTest A m = true) : m.ok A = true := by
  simp only [sumTest, Bool.and_eq_true, Nat.ble_eq, compactCode_eq] at h
  obtain ⟨⟨⟨⟨⟨hk, hw⟩, hq⟩, hl⟩, hr⟩, he⟩ := h
  simp only [Merge.ok, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hk, hw⟩, decide_eq_true hq⟩, fastLinks_ok hw hl⟩,
    fastLinks_ok hw hr⟩, he⟩

theorem acceptSums (A : Bank) (ms : List Merge) (h : ms.all (sumTest A) = true) :
    sumsOK A ms :=
  List.all_eq_true.mpr fun m hm => sumTest_ok (List.all_eq_true.mp h m hm)

end

end QED.FourLoop.GroupV.Path.FormC.Trace.RowGen

end
