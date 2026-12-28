/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MoveRows
public import QED.FourLoop.LoopB.Certificate
public import QED.FourLoop.LoopB.Relations

/-!
# Tables of moves and symmetries for the eight families

A table `t : MTab` of changes of the loop momenta which passes the check `MTab.ok` satisfies the
conditions for reductions by rows:

* `moves_free`: for every `t > 0`, if the changes are good for the families themselves;
* `moves_one`: at `t = 1`, if the changes are good with the constants at `t = 1`. Such a change can
  send a line of the closed loop to an electron line, and then it holds only at `t = 1`.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

open QED.Algebra.RowCert
open QED.DimReg.GaussCert hiding Tab

variable {P : QED.Algebra.RowCert.Box} {ms : List Chg} {t : MTab}

/-- The families of a change which passes the check. -/
theorem fam_lt {m : Chg} {M : MoveMap} {fr : Bool} (h : M.ok 14 8 fr m = true) :
    m.k < 8 ∧ m.k' < 8 := by
  simp only [MoveMap.ok, Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨h.1, h.2.1⟩

/-- **Moves and symmetries for every `t > 0`.** -/
theorem moves_free (hm : ∀ m ∈ ms, prob.ChgOk m) (hP : P.D + 1 ≤ P.S)
    (h : t.ok 14 8 true ms = true) : (t.tab 56).All (OpFree P) := by
  refine MTab.all (fun m h1 M hM => ?_) h
  obtain ⟨hk, hk'⟩ := fam_lt hM
  let k : Fin 8 := ⟨m.k, hk⟩
  let k' : Fin 8 := ⟨m.k', hk'⟩
  refine MoveMap.all (Nl := 11) (hm m h1) (card_eq k) (card_eq k') (lines_eq k) (lines_eq k') hM
    (fun _ => hP) fun ok T h2 h3 h4 => ⟨h2, fun κ hκ => ⟨?_, (h3 κ hκ).2⟩, fun d t hd h0 ht =>
      h4 d t h0 ht.le (valued hd ht k) (valued hd ht k') _⟩
  rw [Nat.div_eq_of_lt (h3 κ hκ).1]
  norm_num

/-- **Moves and symmetries at `t = 1`.** -/
theorem moves_one (hm : ∀ m ∈ ms, prob.one.ChgOk m) (h : t.ok 14 8 false ms = true) :
    (t.tab 56).All (OpOne P) := by
  refine MTab.all (fun m h1 M hM => ?_) h
  obtain ⟨hk, hk'⟩ := fam_lt hM
  let k : Fin 8 := ⟨m.k, hk⟩
  let k' : Fin 8 := ⟨m.k', hk'⟩
  refine MoveMap.all (Nl := 11) (hm m h1) ((prob.one_K _).trans (card_eq k))
    ((prob.one_K _).trans (card_eq k')) (by rw [prob.one_sec]; exact lines_eq k)
    (by rw [prob.one_sec]; exact lines_eq k') hM (fun h => absurd h Bool.false_ne_true)
    fun ok T h2 h3 h4 => ⟨h2, fun κ hκ => ⟨?_, (h3 κ hκ).2⟩, fun d hd h0 => ?_⟩
  · rw [Nat.div_eq_of_lt (h3 κ hκ).1]
    norm_num
  · have h5 := h4 d 1 h0 zero_le_one (Prob.one_fine (valued hd one_pos k) 1)
      (Prob.one_fine (valued hd one_pos k') 1) ((d : ℂ) - 4)
    rwa [show prob.one.packVal 14 d 1 = prob.packVal 14 d 1 from
      funext fun κ => Prob.one_packVal _ _ _ _ _, Complex.ofReal_one] at h5

end QED.FourLoop.LoopB.Families
