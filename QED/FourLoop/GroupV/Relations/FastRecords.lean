/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RecordKinds
public import QED.FourLoop.GroupV.Relations.FastRelationPowers
public import QED.FourLoop.GroupV.Relations.FastClosingRows
public import QED.FourLoop.GroupV.Relations.FastRelationTemplates
public import QED.FourLoop.GroupV.Relations.FastMoves

/-!
# Fast Records

Soundness of the fast checks for relation, change-of-variables, and closing records.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations

private theorem ltP_bound {u m : ℕ} (h : ltP u m = true) : u < 2 ^ m := by
  have hz : u >>> m = 0 := Nat.eq_of_beq_eq_true h
  rw [Nat.shiftRight_eq_div_pow] at hz
  exact (Nat.div_eq_zero_iff).mp hz |>.resolve_left (by positivity)

private theorem chunk_bound {c : ℕ} (h : Nat.ble c 8191 = true) : c < NC := by
  have := Nat.le_of_ble_eq_true h
  unfold NC
  omega

/-- The fast relation test certifies the decoded integration-by-parts record. -/
theorem rel_chunk {fam : List ℕ} {S : StC} {R : RN} {k i j f s q1 c n u : ℕ} {v : VR}
    (hS : S.ok = true) (hR : RelOk k i j R) (hf : fam.getD f 0 = k) (hs : SecOk s q1)
    (h1 : Nat.beq S.st R.st = true) (h2 : Nat.ble c 8191 = true)
    (h3 : ltP u (Nat.mul 128 n) = true) (h4 : relU q1 f n u = true) :
    RowsOk fam c (relD S R s q1 c n u v) := by
  rcases hR with ⟨host, rfl, hi, hj, A, B, C, hC⟩
  rcases hs with ⟨hs, rfl⟩
  have hst := Nat.eq_of_beq_eq_true h1
  have ho : S.o = ones (192 * S.st) 32 := by
    simp only [StC.ok, Bool.and_eq_true, decide_eq_true_eq] at hS
    exact hS.1.1.1.1.1.1.1.1.1.1.1.2
  have hSeed := relU_ok hS (R := R) (v := v) hs (ltP_bound h3) (chunk_bound h2) h4
  obtain ⟨hRel, hLab⟩ := relC_ok hC (sec_N host) hs
  refine ⟨.rel host i j A B s R.cE f (gsS C s), by intros; nofun, ?_⟩
  refine ⟨⟨hi, hj, hf⟩, ?_, hLab, hSeed⟩
  change relOk prob host (scal host) i j A B s S.st R.cE (gsS C s) (relS S.o R s) = true
  rwa [ho, hst]

/-- The fast move test certifies the decoded change-of-variables record. -/
theorem mov_chunk {fam : List ℕ} {S : StC} {M : Mv} {f1 f0 c n u : ℕ} {is : List ℕ} {v : VR}
    (hS : S.ok = true) (hM : MvOk fam M f1 f0) (h2 : Nat.ble c 8191 = true)
    (h3 : ltP u (Nat.mul 128 n) = true) (h4 : movT M S.st f1 n is u = true) :
    RowsOk fam c (movD S M is c n u v) := by
  rcases hM with ⟨hCheck, hChg, hk, hk', hf1, hf0⟩
  obtain ⟨⟨gs, hMove⟩, hSeed⟩ :=
    movT_ok hS hCheck (v := v) (ltP_bound h3) (chunk_bound h2) h4
  refine ⟨.move M.m (wOf is) 1 1 f1 f0 M.gb M.grp gs, by intros; nofun, ?_⟩
  exact ⟨⟨hk, hk', hChg, hf1, hf0⟩, rfl, hMove, hSeed⟩

/-- The fast closing test certifies the decoded closing record. -/
theorem close_chunk {fam : List ℕ} {S : StC} {F c n u : ℕ} {v : VR}
    (hS : S.ok = true) (hS2 : Nat.beq S.st 2 = true) (hF : fam.length = F)
    (h2 : Nat.ble c 8191 = true) (h3 : ltP u (Nat.mul 128 n) = true)
    (h4 : closeU F n u = true) :
    closeOk 11 fam c (closeD S c n u v) (labsU n u) = true := by
  subst F
  exact closeU_ok hS (Nat.eq_of_beq_eq_true hS2) (ltP_bound h3) (chunk_bound h2) h4

end QED.FourLoop.GroupV.Relations
