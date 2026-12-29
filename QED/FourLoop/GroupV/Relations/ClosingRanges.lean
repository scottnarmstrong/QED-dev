/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RecordKinds

/-!
# Closing Ranges

Ranges of closing rows and the checks used to match them across certificate files.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert Finset
namespace QED.FourLoop.GroupV.Relations
/-! ### 3. Closing rows of several files, in ranges of chunks -/
/-- closing rows are exactly in the chunks from `a` to `b - 1` (test on the tree, `k` levels above
the leaves) -/
noncomputable def KT.inR (a b : ℕ) (K : KT) : ℕ → ℕ → Bool :=
  KT.rec (fun _ _ => true) (fun _ _ => true)
    (fun _ _ _ p => Bool.rec false (Nat.ble (Nat.succ p) b) (Nat.ble a p))
    (fun _ _ ihl ihr k p =>
      Bool.rec false (ihr (Nat.pred k) (Nat.succ (Nat.mul 2 p))) (ihl (Nat.pred k) (Nat.mul 2 p))) K
/-- no chunk is of the kind `rows` -/
noncomputable def KT.noRows (K : KT) : Bool :=
  KT.rec true false (fun _ _ => true) (fun _ _ a b => Bool.rec false b a) K
/-- What is known of a file for the comparison of the closing rows: all closing rows are in the
chunks from `a` to `b - 1`. -/
structure Ends (F : File) (fam : List ℕ) (T : Tr) (K : KT) (a b : ℕ) : Prop where
  good : F.Good
  fam : F.fam = fam
  tab : F.T = T
  labs : ∀ c < NC, F.labs c = (K.node lev c).labs
  range : ∀ c < NC, F.labs c ≠ [] → a ≤ c ∧ c < b
/-- `len` chunks of the file `i` from `a` on are repeated in the table `x` from `b` on -/
structure Rg (ι κ : Type) where
  i : ι
  a : ℕ
  x : κ
  b : ℕ
  len : ℕ
/-- the chunks `a + j` of `F` and `b + j` of `J`, `lo ≤ j < hi`, have the same labels and
multipliers -/
def SameR (F J : File) (a b lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → Same F J (a + j) (b + j) ∧ F.labs (a + j) ≠ []
/-- Matching adjacent ranges concatenate to a matching range. -/
theorem SameR.cat {F J : File} {a b l m h : ℕ} (h1 : SameR F J a b l m) (h2 : SameR F J a b m h) :
    SameR F J a b l h := by
  intro j hj hj2
  rcases lt_or_ge j m with h3 | h3
  · exact h1 j hj h3
  · exact h2 j h3 hj2
/-- the test of a list of ranges for `ι = Fin nF`, `κ = Fin nJ`: the closing chunks `ea i .. eb i -
1` of each file are covered, no chunk of a table is used twice, all below 8192 -/
def rgOk {nF nJ : ℕ} (L : List (Rg (Fin nF) (Fin nJ))) (ea eb : Fin nF → ℕ) : Bool :=
  (L.all fun r =>
    decide (r.a + r.len ≤ NC) && decide (r.b + r.len ≤ NC) && decide (0 < r.len) &&
      decide (ea r.i ≤ r.a ∧ r.a + r.len ≤ eb r.i)) &&
  (List.finRange nF).all (fun i =>
    decide (((L.filter fun r => r.i == i).map Rg.len).sum = eb i - ea i)) &&
  decide (L.Pairwise fun r r' =>
    (r.i ≠ r'.i ∨ r.a + r.len ≤ r'.a ∨ r'.a + r'.len ≤ r.a) ∧
    (r.x ≠ r'.x ∨ r.b + r.len ≤ r'.b ∨ r'.b + r'.len ≤ r.b))
/-- the chunks of the tables `J` which are in no range: the target and the final integrals -/
def restR {nF nJ : ℕ} (L : List (Rg (Fin nF) (Fin nJ))) : Finset (Fin nJ × ℕ) :=
  (univ ×ˢ range NC).filter fun y => ∀ r ∈ L, ¬ (r.x = y.1 ∧ r.b ≤ y.2 ∧ y.2 < r.b + r.len)
end QED.FourLoop.GroupV.Relations
