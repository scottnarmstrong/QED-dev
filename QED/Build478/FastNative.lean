/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastReuse
public import QED.Algebra.RatCert.ReplaySound

/-! # Reading a change of columns directly from the signed product operands -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix.Direct

open QED.Algebra.RowCert (Pol2 co co_neg)
open QED.Algebra.RatCert (Bd)
open QED.Algebra.RatCert.Replay

noncomputable section

/-- A single lane, with all available h positions and only the prescribed z positions. -/
def params (g : Grid) (h z : Nat) : PackParams :=
  ⟨g.w,g.n,g.q,h,z,g.q,1,1⟩

def magnitude (t : Nat × Nat) : Nat := t.2 <<< (t.1 >>> 1)

/-- The coefficients in the lane are negated if the tag is odd. -/
def decode (g : Grid) (h z : Nat) (p : Nat × Nat) : Pol2 :=
  if p.2 = 0 then 0 else
    let u := lane (params g h z) 1 (magnitude p) 0
    if Nat.land p.1 1 = 0 then u else -u

def bias (P : PackParams) : Nat := cutLanes P (biasNumber P) 1

def mask (P : PackParams) : Nat := cutLanes P (maskNumber P) 1

/-- Only the shifted magnitudes at the populated tips have to be inspected. -/
def test (b m : Nat) (a : Tree) : Bool :=
  Tree.rec true
    (fun t y => fitsMask (Nat.shiftLeft y (Nat.shiftRight t 1)) b m)
    (fun _ _ x y => x && y) a

def valid (g : Grid) (h z : Nat) (a : Tree) : Bool :=
  let p := params g h z
  Nat.ble (Nat.succ h) g.w && Nat.ble z g.n && test (bias p) (mask p) a

def Good (g : Grid) (h z : Nat) (a : Tree) : Prop := valid g h z a = true

def Bad (g : Grid) (h z : Nat) (a : Tree) : Prop := valid g h z a = false

private theorem lookup {a : Tree} {b m : Nat} (ok : test b m a = true) (j : Nat) :
    get a j = (0,0) ∨ fitsMask (magnitude (get a j)) b m = true := by
  induction a generalizing j with
  | empty => exact Or.inl rfl
  | tip t x =>
    rw [get]
    split
    · exact Or.inr ok
    · exact Or.inl rfl
  | fork a c ha hc =>
    change (test b m a && test b m c) = true at ok
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp ok
    rw [get]
    split
    · exact Or.inl rfl
    split
    · exact ha hu _
    · exact hc hv _

private theorem negate {t : Pol2} {b z q : Nat} (ht : Bd t b z q) : Bd (-t) b z q := by
  refine ⟨fun i j => ?_,fun i j hi => ?_,fun i j hj => ?_⟩
  · rw [co_neg, abs_neg]; exact ht.abs i j
  · rw [co_neg, ht.degx i j hi, neg_zero]
  · rw [co_neg, ht.degy i j hj, neg_zero]

/-- Each right operand has the indicated reading, including every missing entry. -/
theorem sound {g : Grid} {h z : Nat} {a : Tree} (ok : Good g h z a) (j : Nat) :
    Reads g (Bound.code ⟨2^h,z⟩ (residue g (get a j))) (decode g h z (get a j)) := by
  simp only [Good, valid, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨hh,hz⟩,ht⟩ := ok
  rcases lookup ht j with hj|hj
  · rw [hj, decode, ite_eq_left rfl]
    exact read_missing g _
  let p := get a j
  let P := params g h z
  let u := lane P 1 (magnitude p) 0
  have fit : ParamsFit P := ⟨hh,hz,le_rfl⟩
  have hs : smallNumber P 1 (magnitude p) = true := hj
  obtain ⟨ev,bd⟩ := smallNumber_sound fit hs
  have hb : Bd u (2^h) z g.q := bd 0
  change (magnitude p : ℤ) = ∑ k ∈ Finset.range 1, _ at ev
  simp only [Finset.sum_range_one, mul_zero, pow_zero, mul_one] at ev
  have he : g.eval u = (magnitude p : ℤ) := ev.symm
  have H : Bd (decode g h z p) (2^h) z g.q ∧
      g.eval (decode g h z p) = Signed.value p.1 p.2 := by
    rw [decode, Signed.value]
    dsimp only
    split
    · rename_i h0
      simp [h0, Grid.eval]
      exact Bd.zero _ _ _
    split
    · exact ⟨hb,he⟩
    · refine ⟨negate hb, ?_⟩
      change g.eval (-u) = -(magnitude p : ℤ)
      rw [← he, Grid.eval, Grid.eval, map_neg]
  intro _ _
  refine ⟨decode g h z p,by simp [p],H.1,?_⟩
  rw [H.2]
  exact Int.modEq_iff_dvd.mp (Signed.residue_value g p.1 p.2)

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix.Direct

end
