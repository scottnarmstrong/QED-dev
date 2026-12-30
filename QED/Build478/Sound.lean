/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Circuit

/-!
# From referenced products and a position count to complete parts
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open QED.Algebra.RowCert (Pol2)
open QED.Algebra.RatCert.Replay

noncomputable section

variable {A : Bank} {t : Table} {K : Den} {xs : Strip} {n : Nat}

theorem access {i j k : Nat} (hk : 0 < k) (e : (atSlot xs i j).col = k) :
    xs[i]? = some (atLane xs i) ∧ (atLane xs i).slots[j]? = some (atSlot xs i j) := by
  unfold atSlot at *
  unfold atLane at *
  simp only [fetch_eq] at *
  cases h : xs[i]? with
  | none =>
    rw [h] at e
    change 0 = k at e
    omega
  | some l =>
    rw [h] at e
    simp only [Option.getD_some] at *
    cases h' : l.slots[j]? with
    | none =>
      rw [h'] at e
      change 0 = k at e
      omega
    | some s => exact ⟨trivial, rfl⟩

theorem at_fit (h : Valid A t K xs 0 n) {i j k : Nat} (hk : 0 < k)
    (e : (atSlot xs i j).col = k) :
    Fits (field t k).g (atSlot xs i j).data (field t k).byy (field t k).zy
      (atSlot xs i j).out.pol := by
  obtain ⟨hi, hj⟩ := access hk e
  have hc := h.caches _ (List.mem_of_getElem? hi) _ (List.mem_of_getElem? hj)
  simp only [Slot.cache, e, Bool.and_eq_true, Nat.beq_eq] at hc
  rw [← hc.2]
  exact inside_fits hc.1.2

theorem at_pair (h : Valid A t K xs 0 n) {i j k : Nat} (hk : 0 < k)
    (e : (atSlot xs i j).col = k) :
    (seq t K xs)[ordinal xs i j]? = some
      ⟨(field t k).key, K.times (field t k).den, atX xs i, (atSlot xs i j).out⟩ := by
  obtain ⟨hi, hj⟩ := access hk e
  have hp := (h.pos _ _ hi _ _ hj).1
  have hc := h.caches _ (List.mem_of_getElem? hi) _ (List.mem_of_getElem? hj)
  simp only [Slot.cache, e, Bool.and_eq_true, Nat.beq_eq] at hc
  rw [hc.1.1, e] at hp
  exact hp

def poly (p : Num × Num) := p.1.pol * p.2.pol

theorem dot_fit (h : Valid A t K xs 0 n) {k q : Nat} (hk : 0 < k)
    (hq : q ≤ (field t k).g.q) (ps : Picks)
    (he : ps.agree xs k (field t k) = true) :
    let f := field t k
    Fits (short f.g q) (ps.dot xs f.g) (ps.count * magnitude q f) (span f)
      ((ps.items xs).map poly).sum := by
  induction ps with
  | stop =>
    dsimp only [Picks.count, Picks.dot, Picks.items, List.map_nil, List.sum_nil]
    rw [zero_mul]
    exact fits_zero _ _
  | pick i j p ih =>
    change (_ && _ && p.agree xs k (field t k)) = true at he
    simp only [Bool.and_eq_true, Nat.beq_eq] at he
    have hx := reduceDepth (inside_fits he.1.2) hq
    have hy := reduceDepth (at_fit h hk he.1.1) hq
    simp only [Picks.items, List.map_cons, List.sum_cons]
    have hm := fits_add (fits_mul hx hy) (ih he.2)
    rw [show (Picks.pick i j p).count = p.count + 1 from rfl, Nat.succ_mul, add_comm]
    exact hm

theorem dot_ok (h : Valid A t K xs 0 n) {o : Out} (ho : o.test A t K xs = true) :
    (o.expr t K xs).Shared A := by
  simp only [Out.test, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨hp, hq⟩, hk⟩, hd⟩, hn⟩, ha⟩, eq⟩ := ho
  exact ⟨hk, hd, hn, library.equal_sound (dot_fit h hp hq _ ha) (library.num_reads _ _) eq⟩

theorem pick_map (h : Valid A t K xs 0 n) {k : Nat} (hk : 0 < k) (p : Picks)
    (ha : p.agree xs k (field t k) = true) :
    (p.whereAt xs).map (fun i => (seq t K xs)[i]?) =
      ((p.items xs).map fun x => Pair.mk (field t k).key (K.times (field t k).den)
        x.1 x.2).map some := by
  induction p with
  | stop => rfl
  | pick i j ps ih =>
    change (_ && _ && ps.agree xs k (field t k)) = true at ha
    simp only [Bool.and_eq_true, Nat.beq_eq] at ha
    simp only [Picks.whereAt, Picks.items, List.map_cons, ih ha.2, at_pair h hk ha.1.1]

theorem mask_eq (xs : Strip) (p : Picks) :
    ((p.whereAt xs).map (fun i => Nat.shiftLeft 1 i)).sum = p.mask xs := by
  induction p with
  | stop => rfl
  | pick i j p ih =>
    rw [Picks.whereAt, List.map_cons, List.sum_cons, ih]
    rfl

theorem count_eq (xs : Strip) (p : Picks) : (p.whereAt xs).length = p.count := by
  induction p with
  | stop => rfl
  | pick i j p ih =>
    rw [Picks.whereAt, List.length_cons, ih]
    rfl

def indices (xs : Strip) (os : List Out) := os.flatMap fun o => o.ps.whereAt xs

theorem weight_eq (xs : Strip) (os : List Out) :
    ((indices xs os).map (fun i => Nat.shiftLeft 1 i)).sum = weight xs os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [indices, List.flatMap_cons, List.map_append, List.sum_append, mask_eq, ← indices, ih]
    rfl

theorem count_all (xs : Strip) (os : List Out) : (indices xs os).length = countAll os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [indices, List.flatMap_cons, List.length_append, count_eq, ← indices, ih]
    rfl

theorem link_map (h : Valid A t K xs 0 n) (os : List Out) (ha : allOK A t K xs os = true) :
    (indices xs os).map (fun i => (seq t K xs)[i]?) =
      ((destination t K xs os).flatMap Dot.pairs).map some := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    change (o.test A t K xs && allOK A t K xs os) = true at ha
    obtain ⟨ht, hr⟩ := Bool.and_eq_true_iff.mp ha
    simp only [Out.test, Bool.and_eq_true, Nat.blt_eq] at ht
    rw [indices, List.flatMap_cons, List.map_append, destination, List.map_cons,
      List.flatMap_cons, List.map_append]
    exact congrArg₂ List.append (pick_map h ht.1.1.1.1.1.1 _ ht.1.2) (ih hr)

theorem ok_of_mem {os : List Out} (h : allOK A t K xs os = true) :
    ∀ o ∈ os, o.test A t K xs = true := by
  induction os with
  | nil => simp
  | cons o os ih =>
    change (o.test A t K xs && allOK A t K xs os) = true at h
    obtain ⟨ht, hr⟩ := Bool.and_eq_true_iff.mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ht
    · exact ih hr x hx

def complete (xs : Strip) (os : List Out) (n : Nat) : Bool :=
  Nat.beq (countAll os) n && Nat.beq (weight xs os) (Nat.sub (Nat.shiftLeft 1 n) 1)

/-- Accepted lines, column tests and coverage give validity of the part on the original records. -/
theorem sound (A : Bank) (t : Table) (K : Den) (xs : Strip) (os : List Out) (n : Nat)
    (h : Valid A t K xs 0 n) (ha : allOK A t K xs os = true)
    (hc : complete xs os n = true) : (witness t K xs os).Valid A := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact h.lines m hm
  · have hh : (seq t K xs).length = n := by simpa using h.size
    have hp : positions (seq t K xs).length (indices xs os) = true := by
      rw [positions, hh, count_all, weight_eq]
      exact hc
    have p := order_sound hp (link_map h os ha)
    change ((xs.map (Lane.line t)).flatMap (Line.pairs K)).Perm _
    rw [List.flatMap_map]
    exact p
  · intro d hd
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hd
    exact Or.inr (dot_ok h (ok_of_mem ha o ho))

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
