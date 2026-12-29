/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.FastRecords

/-!
# Records with a stored list of segments

The segments of a record depend only on its template: the relation with its sector, or the change of
the momenta with its numerators. The tables store the list of segments once for each template as
numbers. The kernel compares it once with the definition (`relS`, `movS`), and all records of the
template use the stored list.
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

end QED.FourLoop.GroupV.Relations.Next
