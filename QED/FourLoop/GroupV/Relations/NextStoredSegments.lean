/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.FastRecords
public import QED.FourLoop.GroupV.Relations.LongMoveRows

/-!
# Records with a stored list of segments

The segments of a record depend only on its template: the relation with its sector, or the change of
the momenta with its numerators. The tables store the list of segments once for each template as
numbers. The kernel compares it once with the definition (`relS`, `movS`, or `longSegments` for a
move with more than 1,000 terms), and all records of the template use the stored list.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Next

/-- A record of relations with the stored segments `s`. -/
def relationRecord (S : StC) (s : List Sg) (q1 c n u : ℕ) (v : VR) : Dat :=
  datC S c n 0x6060606060606060606060606060000 (fun x => x) s
    (Nat.sub 0xfffffffffffffffffffffffffffffffff0000 (Nat.mul q1 0xff0000)) (Nat.mul q1 0xff0000)
    u v

/-- A record of moves with the stored segments `s`. -/
noncomputable def moveRecord (S : StC) (M : Mv) (s : List Sg) (c n u : ℕ) (v : VR) : Dat :=
  datC S c n 0 (imF S.st M.gb M.grp) s 0x1fffffffffffffffffffffffffffff0000 0 u v

/-- **Records of relations are right**: the tests of `rel_chunk`, if the stored segments are those
of the relation in the sector. -/
theorem relationRecord_rowsOk {fam : List ℕ} {S : StC} {R : RN} {k i j f s q1 c n u : ℕ} {v : VR}
    {a : List Sg} (ha : relS S.o R s = a) (hS : S.ok = true) (hR : RelOk k i j R)
    (hf : fam.getD f 0 = k) (hs : SecOk s q1) (h1 : Nat.beq S.st R.st = true)
    (h2 : Nat.ble c 8191 = true) (h3 : ltP u (Nat.mul 128 n) = true) (h4 : relU q1 f n u = true) :
    RowsOk fam c (relationRecord S a q1 c n u v) := by
  subst ha
  exact rel_chunk hS hR hf hs h1 h2 h3 h4

/-- **Records of moves are right**: the tests of `mov_chunk`, if the stored segments are those of
the change with these numerators. -/
theorem moveRecord_rowsOk {fam : List ℕ} {S : StC} {M : Mv} {f1 f0 c n u : ℕ} {is : List ℕ} {v : VR}
    {a : List Sg} (ha : movS S.o M.fs is 1 = a) (hS : S.ok = true) (hM : MvOk fam M f1 f0)
    (h2 : Nat.ble c 8191 = true) (h3 : ltP u (Nat.mul 128 n) = true)
    (h4 : movT M S.st f1 n is u = true) : RowsOk fam c (moveRecord S M a c n u v) := by
  subst ha
  exact mov_chunk hS hM h2 h3 h4

/-- **Records of moves with many terms are right**, if the stored segments are those of the change
with these numerators and the template passed its test. The test `h4` of the powers of a record does
not see the forms of the change, so the expansion is not computed again for each record. -/
theorem longMoveRecord_ok {fam : List ℕ} {S : StC} {M : Mv} {f1 f0 c n u b : ℕ} {is : List ℕ}
    {v : VR} {a : List Sg}
    (ha : longTemplateTest M b is = true ∧ longSegments S.o b (expT M.fs is) = a)
    (hS : S.ok = true) (hM : MvOk fam M f1 f0)
    (h1 : Nat.ble 20 S.st = true) (h2 : Nat.ble c 8191 = true)
    (h3 : ltP u (Nat.mul 128 n) = true) (h4 : movT (linesOnly M) S.st f1 n is u = true) :
    LongMoveOk fam c (moveRecord S M a c n u v) := by
  obtain ⟨hE, rfl⟩ := ha
  obtain ⟨hCheck, hm, hk, hk', hf, hf'⟩ := hM
  have hc : c < NC := by
    have := Nat.le_of_ble_eq_true h2
    unfold NC
    omega
  have hu : u < 2 ^ (128 * n) := by
    have hz : u >>> (128 * n) = 0 := Nat.eq_of_beq_eq_true h3
    rw [Nat.shiftRight_eq_div_pow] at hz
    exact (Nat.div_eq_zero_iff.mp hz).resolve_left (by positivity)
  obtain ⟨gs, h⟩ := longTemplate_of_tests hS hCheck (Nat.le_of_ble_eq_true h1) h4 hE
  exact ⟨M.m, wOf is, f1, f0, M.gb, M.grp, gs, ⟨hk, hk', hm, hf, hf'⟩, rfl, h,
    (movT_ok hS (linesOnly_ok hCheck) (v := v) hu hc h4).2⟩

end QED.FourLoop.GroupV.Relations.Next
