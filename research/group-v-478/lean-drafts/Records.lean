/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.FastRecords

/-!
# Storing the evaluated list of segments at a record

The stored list is a witness. The last premise of each rule checks it against the
original definition. Later tests may project the list directly from the data.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Records

noncomputable section

/-- A move whose precomputed constants can be projected without expanding the forms. -/
def moveData (S : StC) (M : Mv) (a : List Sg) (c n u : ℕ) (v : VR) : Dat :=
  datC S c n 0 (imF S.st M.gb M.grp) a 0x1fffffffffffffffffffffffffffff0000 0 u v

/-- The old move certificate with one extra equality, checked together with the seed. -/
theorem moveRows {fam : List ℕ} {S : StC} {M : Mv} {f1 f0 c n u : ℕ}
    {is : List ℕ} {v : VR} {a : List Sg}
    (hS : S.ok = true) (hM : MvOk fam M f1 f0) (h2 : Nat.ble c 8191 = true)
    (h3 : ltP u (Nat.mul 128 n) = true) (h4 : movT M S.st f1 n is u = true)
    (ha : movS S.o M.fs is 1 = a) : RowsOk fam c (moveData S M a c n u v) := by
  subst a
  exact mov_chunk hS hM h2 h3 h4

/-- A relation with precomputed constants for its sector. -/
def relData (S : StC) (a : List Sg) (q1 c n u : ℕ) (v : VR) : Dat :=
  datC S c n 0x6060606060606060606060606060000 (fun x => x) a
    (Nat.sub 0xfffffffffffffffffffffffffffffffff0000 (Nat.mul q1 0xff0000)) (Nat.mul q1 0xff0000)
    u v

/-- Check the sector-specific constants and use the original integration-by-parts rule. -/
theorem relRows {fam : List ℕ} {S : StC} {R : RN} {k i j f s q1 c n u : ℕ}
    {v : VR} {a : List Sg} (hS : S.ok = true) (hR : RelOk k i j R)
    (hf : fam.getD f 0 = k) (hs : SecOk s q1)
    (h1 : Nat.beq S.st R.st = true) (h2 : Nat.ble c 8191 = true)
    (h3 : ltP u (Nat.mul 128 n) = true) (h4 : relU q1 f n u = true)
    (ha : relS S.o R s = a) : RowsOk fam c (relData S a q1 c n u v) := by
  subst a
  exact rel_chunk hS hR hf hs h1 h2 h3 h4

end
end QED.FourLoop.GroupV.Relations.Records
