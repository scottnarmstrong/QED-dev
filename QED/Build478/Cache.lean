/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Exact

/-!
# Check the polynomial values once and use them in every part of a leg

The equality test covers both exponents, order data, wide numbers, slopes and all internal
tree boundaries. A preparation can be split along any tree node.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsB

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

noncomputable section

/-- Check equality of two lists of wide numbers and their slopes. -/
def logEq (x y : Logs) : Bool :=
  listTest (fun a b => and (listTest Nat.beq a.1 b.1) (listTest Nat.beq a.2 b.2)) x y

/-- Check both exponents, the orders, the wide numbers and their slopes. -/
def leafEq (a b : Vals) : Bool :=
  and (Nat.beq a.a b.a) (and (Nat.beq a.q b.q) (and (listTest Nat.beq a.k b.k)
    (and (Nat.beq a.o b.o) (logEq a.u b.u))))

/-- Check corresponding nodes and leaves of two trees. -/
def treeEq (U : ITree Vals) : ITree Vals → Bool :=
  ITree.rec (motive := fun _ => ITree Vals → Bool)
    (fun a V => ITree.rec (leafEq a) (fun _ _ _ _ _ => false) V)
    (fun m _ _ l r V => ITree.rec (fun _ => false) (fun k a b _ _ =>
      and (Nat.beq m k) (and (l a) (r b))) V) U

private theorem nums_eq {x y : List ℕ} : listTest Nat.beq x y = true → x = y :=
  eq_of_listTest fun _ _ => Nat.eq_of_beq_eq_true

private theorem leafEq_sound : ∀ {a b : Vals}, leafEq a b = true → a = b
  | ⟨a,q,k,o,u⟩, ⟨a',q',k',o',u'⟩, h => by
    simp only [leafEq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl, hk, rfl, hu⟩ := h
    have hu' : u = u' := eq_of_listTest (fun a b h => by
      obtain ⟨h1,h2⟩ := (Bool.and_eq_true _ _).mp h
      exact Prod.ext (nums_eq h1) (nums_eq h2)) hu
    rw [nums_eq hk, hu']

private theorem treeEq_sound : ∀ {U V : ITree Vals}, treeEq U V = true → U = V
  | .leaf _, .leaf _, h => congrArg ITree.leaf (leafEq_sound h)
  | .leaf _, .node .., h => by cases h
  | .node .., .leaf _, h => by cases h
  | .node m l r, .node k a b, h => by
    change and (Nat.beq m k) (and (treeEq l a) (treeEq r b)) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, treeEq_sound h.2.1, treeEq_sound h.2.2]

/-- The allowed bits for a packed polynomial of this leg. -/
def limit (L : LegData) : ℕ := digSum L.w (fun _ => Nat.pred (Nat.pow 2 L.v)) L.M

/-- A proposed tree passes the original width test and has the original values and slopes. -/
def Ready (L : LegData) (X : ITree (Fn ℕ)) (V : ITree Vals) : Prop :=
  let W := X.map fun r => r.map fun x => withLogs L.pieces.1 r.o L.es.length x id
  let ms := masks L.w L.M L.T
  treeK ms (limit L) W (fun _ => true) = true ∧ W.map (Fn.map (valsOf ms)) = V

/-- Test a proposal for any subtree of the polynomials. -/
def checkTree (L : LegData) (X : ITree (Fn ℕ)) (V : ITree Vals) : Bool :=
  withPieces L.w L.σ 0 0 fun ps _ => withMasks L.w L.M L.T fun ms =>
  bindN (limit L) fun lim => wideMarked ps L.es.length X fun W =>
  masksMarked ms fun ms => treeMarked ms lim W fun U => treeEq (U.map dropMarksFn) V

/-- Passing the preparation check certifies the proposed subtree. -/
theorem checkTree_sound {L : LegData} {X : ITree (Fn ℕ)} {V : ITree Vals}
    (h : checkTree L X V = true) : Ready L X V := by
  unfold checkTree at h
  rw [withPieces_eq, withMasks_eq, bindN_eq, wideMarked_eq, withWide_eq, masksMarked_eq] at h
  have aux (ms : List ℕ) (lim : ℕ) (W : ITree (Fn (List (List ℕ)))) :
      treeMarked (ms.map (4294967296 * ·)) lim W (fun U => treeEq (U.map dropMarksFn) V) =
        treeK ms lim W (fun U => treeEq U V) :=
    treeMarked_eq ms lim W (fun U => treeEq U V)
  rw [aux, treeK_split, Bool.and_eq_true] at h
  exact ⟨h.1, treeEq_sound h.2⟩

/-- Two verified subtrees at a common boundary give a verified tree. -/
theorem Ready.node {L : LegData} {X Y : ITree (Fn ℕ)} {V W : ITree Vals}
    (m : ℕ) (hx : Ready L X V) (hy : Ready L Y W) :
    Ready L (.node m X Y) (.node m V W) := by
  unfold Ready at *
  dsimp only at *
  refine ⟨?_, congrArg₂ (ITree.node m) hx.2 hy.2⟩
  change treeK _ _ (X.map _) (fun _ => treeK _ _ (Y.map _) (fun _ => true)) = true
  rw [treeK_split, Bool.and_eq_true]
  exact ⟨hx.1, hy.1⟩

/-- Check the common offset as well as the proposed values. -/
def Prepared (L : LegData) (V : ITree Vals) : Prop :=
  Nat.beq (Nat.land L.pieces.2 (limit L)) L.pieces.2 = true ∧ Ready L L.U V

/-- The check with certified values has the same result on every list of columns. -/
theorem part_eq {L : LegData} {V : ITree Vals} (h : Prepared L V)
    (S : List Col) (bp bn : ℕ) (T : Kind) (g : ℕ → ℕ) (j : ℕ) :
    part V S L bp bn T g j = legPart S L bp bn T g j := by
  rw [legPart_eq]
  unfold legColumns part
  conv_lhs => rw [bindN_eq, bindN_eq, withPieces_eq, withMasks_eq, slopeK_eq, withFun_eq, many_eq]
  conv_rhs =>
    rw [bindN_eq, bindN_eq, withPieces_eq, withMasks_eq, bindN_eq, slopeK_eq, withFun_eq,
      withWide_eq, treeK_split]
  rcases h with ⟨hl, ht, rfl⟩
  unfold LegData.pieces limit at *
  rw [hl, Bool.true_and, ht, Bool.true_and]

/-- The finite leg test agrees on every part when the values are certified. -/
theorem finite_eq {L : LegData} {V : ITree Vals} (h : Prepared L V)
    (S : List Col) (j : ℕ) : finite V S L j = finPart S L j := by
  unfold finite finPart
  simp only [part_eq h]

/-- The test at infinity agrees on every part when the values are certified. -/
theorem far_eq {L : LegData} {V : ITree Vals} (h : Prepared L V)
    (S : List Col) (j : ℕ) : far V S L j = farPart S L j := by
  unfold far farPart
  simp only [part_eq h]

end

end QED.FourLoop.GroupV.LegsB
