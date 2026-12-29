/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.FastRowTests

/-!
# Record Kinds

Predicates for checked certificate records and the tree that records their kinds.
-/

@[expose] public section

/-! From the packed chunks of a file to `File.Good`, and from ranges of chunks to `Joined`. -/
open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert Finset
namespace QED.FourLoop.GroupV.Relations
/-! ### 1. Chunks -/
/-- The chunk consists of relations of integration by parts or of moves, and all tests accept. -/
def RowsOk (fam : List ℕ) (c : ℕ) (a : Dat) : Prop :=
  ∃ x : Info, (∀ Ls, x ≠ .close Ls) ∧ ChunkOk fam c a x

/-- The prepared relation `(i, j)` of the host `k` passed its test. -/
def RelOk (k i j : ℕ) (R : RN) : Prop :=
  ∃ k' : Fin 17, k = k' ∧ i < 4 ∧ j ≤ 4 ∧ ∃ A B C, relC prob k' (scal k') i j A B C R = true

/-- the prepared change passed its tests; `f1`, `f0` are the numbers of its families in the list
`fam` -/
def MvOk (fam : List ℕ) (M : Mv) (f1 f0 : ℕ) : Prop :=
  M.ok f0 = true ∧ prob.ChgOk M.m ∧ M.m.k < 17 ∧ M.m.k' < 17 ∧
    fam.getD f1 0 = M.m.k ∧ fam.getD f0 0 = M.m.k'

/-- the mask of a sector and of its complement -/
def SecOk (s q1 : ℕ) : Prop := s < 2 ^ 11 ∧ q1 = notS s
/-- a number below `2^m` -/
noncomputable def ltP (u m : ℕ) : Bool := Nat.beq (Nat.shiftRight u m) 0

/-! ### 2. The tree of the kinds of the chunks -/
/-- the kinds of the chunks, a binary tree like the table -/
inductive KT where
  | no
  | rows
  | close (n u : ℕ)
  | nd (l r : KT)
/-- Returns the left child of a branch or the empty tree. -/
def KT.left : KT → KT | .nd l _ => l | _ => .no
/-- Returns the right child of a branch or the empty tree. -/
def KT.right : KT → KT | .nd _ r => r | _ => .no
/-- the node with the number `p` on the level `k` -/
def KT.node (K : KT) : ℕ → ℕ → KT
  | 0, _ => K
  | k + 1, p => if p % 2 = 0 then (K.node k (p / 2)).left else (K.node k (p / 2)).right
/-- Decodes the host labels stored at a closing leaf. -/
def KT.labs : KT → List ℕ | .close n u => labsU n u | _ => []
/-- **All chunks below the node `t` with the number `p`, `k` levels above the leaves, passed their
tests.** -/
def AllK (fam : List ℕ) : ℕ → ℕ → Tr → KT → Prop
  | k + 1, p, t, .nd l r => AllK fam k (2 * p) t.left l ∧ AllK fam k (2 * p + 1) t.right r
  | 0, p, t, .rows => RowsOk fam p (leaf t)
  | 0, p, t, .close n u => closeOk 11 fam p (leaf t) (labsU n u) = true
  | _, _, t, _ => t = .nil
/-- The empty record tree checks against an empty data tree. -/
theorem AllK.no {fam : List ℕ} (k p : ℕ) : AllK fam k p .nil .no := by
  cases k <;> rfl
/-- A checked relation or move record gives a checked row leaf. -/
theorem AllK.rows {fam : List ℕ} {p : ℕ} {a : Dat} (h : RowsOk fam p a) :
    AllK fam 0 p (.lf a) .rows := h
/-- A checked closing record gives a checked closing leaf. -/
theorem AllK.close {fam : List ℕ} {p n u : ℕ} {a : Dat}
    (h : closeOk 11 fam p a (labsU n u) = true) :
    AllK fam 0 p (.lf a) (.close n u) := h
/-- Combines checked children into a checked branch. -/
theorem AllK.nd {fam : List ℕ} {k p : ℕ} {l r : Tr} {kl kr : KT}
    (h1 : AllK fam k (Nat.mul 2 p) l kl) (h2 : AllK fam k (Nat.succ (Nat.mul 2 p)) r kr) :
    AllK fam (Nat.succ k) p (.nd l r) (.nd kl kr) := ⟨h1, h2⟩
end QED.FourLoop.GroupV.Relations
