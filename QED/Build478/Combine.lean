/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Quick

/-!
# Multiplicity and cofactor tests at the last sum

Each factor gets a field of sixteen bits. A length guard prevents any carry.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open Three
open QED.Algebra.RatCert.Replay

noncomputable section

def tally (ids : List Nat) : Nat :=
  List.rec 0 (fun i _ t => Nat.add (Nat.shiftLeft 1 (Nat.mul 16 i)) t) ids

def cellCount (w i : Nat) := w / 65536 ^ i % 65536

theorem cellCount_add {w i : Nat} (h : cellCount w i < 65535) (j : Nat) :
    cellCount (w + 65536 ^ i) j =
      if j = i then cellCount w j + 1 else cellCount w j := by
  unfold cellCount at *
  rcases lt_trichotomy j i with hj | hj | hj
  · have e : 65536 ^ i = 65536 ^ j * (65536 * 65536 ^ (i - (j+1))) := by
      rw [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le hj]
    rw [ite_eq_right hj.ne, e, Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_mul_mod_self_left]
  · subst j
    rw [ite_eq_left rfl, Nat.add_div_right _ (by positivity)]
    omega
  · have hx : (w + 65536 ^ i) / 65536 ^ (i+1) = w / 65536 ^ (i+1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_div_right _ (by positivity)]
      omega
    have e : 65536 ^ j = 65536 ^ (i+1) * 65536 ^ (j-(i+1)) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    rw [ite_eq_right (ne_of_gt hj), e, ← Nat.div_div_eq_div_mul, hx, Nat.div_div_eq_div_mul]

theorem tally_cons (i : Nat) (xs : List Nat) :
    tally (i :: xs) = tally xs + 65536 ^ i := by
  change (1 <<< (16 * i)) + tally xs = _
  rw [Nat.one_shiftLeft, add_comm, pow_mul]
  rfl

theorem tally_append (xs ys : List Nat) : tally (xs ++ ys) = tally xs + tally ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons i xs ih =>
    rw [List.cons_append, tally_cons, tally_cons, ih, add_right_comm]

theorem tally_count (xs : List Nat) (hs : xs.length < 65536) (i : Nat) :
    cellCount (tally xs) i = xs.count i := by
  induction xs generalizing i with
  | nil => simp [cellCount, tally]
  | cons j xs ih =>
    have hl : xs.length < 65535 := by simp only [List.length_cons] at hs; omega
    have h : cellCount (tally xs) j < 65535 := by
      rw [ih (by omega) j]
      exact List.count_le_length.trans_lt hl
    rw [tally_cons, cellCount_add h, ih (by omega) i, List.count_cons]
    by_cases e : i = j
    · subst j
      simp
    · simp [e, Ne.symm e]

def fastFit (d e w : Den) : Bool :=
  Nat.beq (Nat.mul d.k e.k) w.k &&
    Nat.blt (Nat.add d.ids.length e.ids.length) 65536 &&
    Nat.blt w.ids.length 65536 &&
    Nat.beq (Nat.add (tally d.ids) (tally e.ids)) (tally w.ids)

theorem fastFit_sound {d e w : Den} {A : Bank} (hw : w.good A = true)
    (h : fastFit d e w = true) : d.good A = true ∧ d.fits e w = true := by
  simp only [fastFit, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨hk, hl⟩, hm⟩, he⟩ := h
  have hp : (d.ids ++ e.ids).Perm w.ids := by
    apply List.perm_iff_count.mpr
    intro i
    rw [← tally_count _ (by rwa [List.length_append]) i, ← tally_count _ hm i,
      tally_append, he]
  exact ⟨good_left hk hp hw, fit_of_perm hk hp⟩

def fastLinks (m : Merge) (ts : List (Term × Den)) : Bool :=
  List.rec true (fun t _ r =>
    Nat.beq t.1.key m.key && fastFit t.1.den t.2 m.W && r) ts

theorem fastLinks_sound {m : Merge} {ts : List (Term × Den)}
    (hw : m.W.good bank = true) (h : fastLinks m ts = true) :
    m.links bank ts = true := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (_ && _ && fastLinks m ts) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨hd, hf⟩ := fastFit_sound hw h.1.2
    rw [Merge.links, List.all_cons, Bool.and_eq_true]
    exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h.1.1, hd⟩,
      hf⟩, ih h.2⟩

def directScale (g : Grid) (d : Den) (x : Code) : Code :=
  List.rec (motive := fun _ => Code)
    ⟨g.low (Nat.mul d.k x.x), Nat.mul d.k x.B, x.z, x.ok⟩
    (fun i _ y => step g (bank.f i) y) d.ids

theorem directScale_eq (g : Grid) (d : Den) (x : Code) :
    directScale g d x = scale g bank d x := by
  cases d with
  | mk k ids =>
    induction ids with
    | nil => rfl
    | cons i ids ih =>
      change step g (bank.f i) (directScale g ⟨k,ids⟩ x) = _
      rw [ih]
      rfl

def compactSum (g : Grid) (ts : List (Term × Den)) : Code :=
  List.rec (motive := fun _ => Code) ⟨0, 0, 0, true⟩ (fun t _ u =>
    Code.add g (directScale g t.2 (t.1.num.read g)) u) ts

theorem compactSum_eq (m : Merge) (ts : List (Term × Den)) :
    compactSum m.g ts = m.code bank ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change Code.add m.g (directScale m.g t.2 (t.1.num.read m.g)) (compactSum m.g ts) = _
    rw [directScale_eq, ih]
    rfl

def mergeTest (m : Merge) : Bool :=
  safe m.key && m.W.good bank && Nat.ble (5 + m.W.pole) m.g.q &&
    fastLinks m m.lhs && fastLinks m m.rhs &&
    m.g.equal (compactSum m.g m.lhs) (compactSum m.g m.rhs)

theorem mergeTest_sound {m : Merge} (h : mergeTest m = true) : m.ok bank = true := by
  simp only [mergeTest, Bool.and_eq_true, Nat.ble_eq, compactSum_eq] at h
  obtain ⟨⟨⟨⟨⟨hk, hw⟩, hq⟩, hl⟩, hr⟩, he⟩ := h
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hk, hw⟩, decide_eq_true hq⟩,
      fastLinks_sound hw hl⟩, fastLinks_sound hw hr⟩, he⟩

theorem merged (ms : List Merge) (h : ms.all mergeTest = true) : doneMerges ms :=
  List.all_eq_true.mpr fun m hm => mergeTest_sound (List.all_eq_true.mp h m hm)

def plainTest (v : StoredValue) : Bool :=
  (List.range v.n).all fun i =>
    Nat.beq (functionInteger v.x i) 1 && Nat.beq (columnAndPowers v.x i / 2 ^ 64) 0

def plain (d : Den) (v : StoredValue) :=
  (List.range v.n).map fun i => numbered (columnAndPowers v.x i % 2 ^ 64) v i d

theorem plain_eq {v : StoredValue} (d : Den) (h : plainTest v = true) :
    plain d v = record id d v := by
  apply List.map_congr_left
  intro i hi
  have hv := List.all_eq_true.mp h i hi
  simp only [Bool.and_eq_true, Nat.beq_eq] at hv
  have hu : fromWord id 1 0 = unit := by simp [fromWord, unit]
  dsimp only
  rw [hv.1, hv.2, hu]
  simp [numbered, Den.times, unit]

def corrected (d : Den) (J : Nat) (u : Nat → Nat → StoredValue) (g : Nat) :=
  (List.range J).flatMap fun j => plain d (u j g)

theorem corrected_origin (i : Nat) (d : Den) (J : Nat) (u : Nat → Nat → StoredValue) (g : Nat)
    (h : began i ((List.range J).flatMap fun j => record id d (u j g)))
    (e : (List.range J).all (fun j => plainTest (u j g)) = true) :
    began i (corrected d J u g) := by
  have eq : corrected d J u g =
      ((List.range J).flatMap fun j => record id d (u j g)) := by
    apply List.flatMap_congr
    exact fun j hj => plain_eq d (List.all_eq_true.mp e j hj)
  rwa [eq]

def lookup (xs : List Term) (i : Nat) : Option Term :=
  List.rec none (fun t _ _ => some t) (after xs i)

theorem lookup_eq (xs : List Term) (i : Nat) : lookup xs i = xs[i]? := by
  unfold lookup
  rw [after_eq, ← List.head?_drop]
  cases xs.drop i <;> rfl

theorem order (xs ys : List Term) (p : List Nat) (ht : positions xs.length p = true)
    (he : p.map (lookup xs) = ys.map some) : termPerm xs ys := by
  apply order_sound ht
  simpa only [funext (lookup_eq xs)] using he

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
