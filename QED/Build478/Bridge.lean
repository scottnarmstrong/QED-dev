/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.SetThree
public import QED.FourLoop.SetThree.Num.AssemblyPairs
public import QED.FourLoop.GroupV.SetThree.Path.UpperOrigins

/-!
# Form C witnesses for the set 3 records

Each export keeps the original ordered list of slots. Each permutation is computed on
positions and checked on the full objects. The aligned tree is used only for lookup.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace

open Filter Topology Polynomial QED.DimReg
open QED.Algebra.RowCert (Side)
open QED.Algebra.RatCert.Replay
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)
open QED.FourLoop.GroupV.SetThree QED.FourLoop.GroupV.SetThree.Path
open Three

noncomputable section

theorem yes : true = true := rfl

def numbered (k : ℕ) (v : StoredValue) (i : ℕ) (d : Den) : Term :=
  ⟨k, .slot v i, d⟩

def block (b z a x : ℕ) : Num :=
  let l := Nat.log2 a + 1
  .box ⟨b, z, Nat.log2 z + 1 + l, l, x⟩ 0 a

def makeCell (v : StoredValue) (i k : ℕ) (d H gap : Den) (g : Grid) (y : Num) : Cell :=
  ⟨⟨numbered k v i d, y, gap, g⟩, H⟩

def computed (v : StoredValue) (i : ℕ) (gap : Den) (g : Grid) : Num :=
  repack g (scale g bank gap ((Num.slot v i).read g))

def Prepared (k r : ℕ) (cs : List Cell) : Prop :=
  Known bank k (cs.map fun c => c.src) ∧ cs.all (Cell.ok bank r) = true

theorem found (vs : List (ℕ × StoredValue)) (k : ℕ) (v : StoredValue) (i : ℕ)
    (hv : HaveValues Common.factors Common.templates Common.changes Common.zeroSectors vs)
    (he : vs[i]? = some (k, v)) : Known bank k (record localIndex unit v) :=
  known_of_value sectorChart (hv toFour
    (pathAssumptions_toFour Common.factors_ok Common.trueSources) _
    (List.mem_of_getElem? he))

theorem pairEq (k : ℕ) (v : StoredValue) : some (k, v) = some (k, v) := rfl

theorem termsEq (ts : List Term) : ts = ts := rfl

def sources (cs : List Cell) := cs.map fun c => c.src

theorem prepare (k r : ℕ) (v : StoredValue) (cs : List Cell)
    (hv : Known bank k (record localIndex unit v))
    (he : record localIndex unit v = sources cs)
    (ht : cs.all (Cell.ok bank r) = true) : Prepared k r cs := by
  rw [he] at hv
  exact ⟨hv, ht⟩

def singleton (k r : ℕ) : List Cell :=
  [⟨⟨⟨k, .one, unit⟩, .one, unit, ⟨4, 1, 5 + r⟩⟩, unit⟩]

theorem directReady (k r : ℕ) (ht : (singleton k r).all (Cell.ok bank r) = true) :
    Prepared k r (singleton k r) := ⟨known_unit bank k, ht⟩

def Lines (K : Den) (ls : List Line) := ∀ l ∈ ls, l.Valid bank K

theorem noLines (K : Den) : Lines K [] := by simp [Lines]

theorem addLine (K : Den) (a : Link) (cs : List Cell) (r : ℕ) (ls : List Line)
    (ha : a.up bank K = true) (hb : Prepared a.src.key r cs)
    (hr : Nat.ble K.pole r = true) (hs : Lines K ls) : Lines K (⟨a, cs⟩ :: ls) := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ⟨ha, fun b h => Cell.weaken (List.all_eq_true.mp hb.2 b h) (Nat.ble_eq.mp hr), hb.1⟩
  · exact hs l hl

def Tests (ds : List Dot) := ds.all (Dot.ok bank) = true

theorem tested (ds : List Dot) (h : ds.all (Dot.ok bank) = true) : Tests ds := h

theorem moreTests (a b : List Dot) (ha : Tests a) (hb : Tests b) : Tests (a ++ b) := by
  unfold Tests at *
  rw [List.all_append, ha, hb]
  rfl

def productList (K : Den) (ls : List Line) := ls.flatMap (Line.pairs K)
def dotList (ds : List Dot) := ds.flatMap Dot.pairs
def isPart (s : Part) := s.Valid bank

theorem makePart (K : Den) (ls : List Line) (ds : List Dot) (hl : Lines K ls)
    (hc : (productList K ls).Perm (dotList ds)) (ht : Tests ds) :
    isPart ⟨K, ls, ds⟩ :=
  ⟨hl, hc, fun t h => Or.inl (List.all_eq_true.mp ht t h)⟩

def doneParts (ps : List Part) := ∀ s ∈ ps, isPart s

theorem partsNil : doneParts [] := by simp [doneParts]

theorem partsCons (s : Part) (ps : List Part) (hs : isPart s) (hp : doneParts ps) :
    doneParts (s :: ps) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  · exact hp x hx

def doneMerges (ms : List Merge) := ms.all (Merge.ok bank) = true

theorem mergesOk (ms : List Merge) (h : ms.all (Merge.ok bank) = true) : doneMerges ms := h

theorem mergesJoin (a b : List Merge) (ha : doneMerges a) (hb : doneMerges b) :
    doneMerges (a ++ b) := by
  unfold doneMerges at *
  rw [List.all_append, ha, hb]
  rfl

def start (ps : List Part) := ps.flatMap Part.input
def finish (ps : List Part) := ps.flatMap Part.output
def left (ms : List Merge) := ms.flatMap fun m => m.lhs.map Prod.fst
def right (ms : List Merge) := ms.flatMap fun m => m.rhs.map Prod.fst
def goal (i : ℕ) := Certified bank (pathRow i) (target i)
def began (i : ℕ) (ts : List Term) := Origin bank (pathRow i) ts

theorem close (i : ℕ) (xs : List Term) (ps : List Part) (ms : List Merge)
    (ho : began i xs) (hp : doneParts ps) (hm : doneMerges ms)
    (he : xs.Perm (start ps)) (hl : (finish ps).Perm (left ms))
    (hr : (target i).Perm (right ms)) : goal i := by
  refine ⟨⟨ps, ms⟩, ?_, hp, hl, hr, List.all_eq_true.mp hm⟩
  refine ho.mono fun d z h => h.trans ?_
  exact (he.map fun t : Term => Term.val bank t d z).sum_eq

/-- Obtain the exact multiplier and all the record parts before any approximation. -/
theorem raw {label vector : ℕ → Label} {relation : ℕ → Relation} {R a b N G J : ℕ}
    {P : ℕ → PackParams} {row : ℕ → UpperRow} {part : ℕ → List (List UpperColumn)}
    {V : ℕ → ℕ → StoredValue} {low start used used' : ℕ → ℕ}
    (hU : UpperTest label vector relation R a b N P G row J part V low start used used')
    {K : ℕ} {Q : ℕ → List (List RelationSource)} {first : ℕ → ℕ} (h0 : first 0 = 0)
    (hK : first K = R)
    (hR : ∀ k < K, RelationsTest Common.templates UpperCommon.changes Common.zeroSectors
      label relation (Q k) (first k) (first (k + 1)))
    {g : ℕ} (hg : g < G) {i : ℕ} (hs : sidesAgree (P g) (pathRow i) (row g).side = true)
    (p : PackParams) (f : Cofactor) (D : Den)
    (hf : checkProductForm RowFactors.factors p f (row g).factor = true)
    (hd : D.good bank = true) (he : fromWord id (cofactorInteger f) (cofactorPowers f) = D) :
    began i ((List.range J).flatMap fun j => record id D (V j g)) := by
  have hx := pathAssumptions_toFour Common.factors_ok UpperCommon.trueSources
  have h1 : ∀ k ≤ K, ∀ r < first k, Gen toFour fun d z => (((relation r).rel id).map fun u =>
      Path.pv u.2 d z * prob.packVal 14 d z (label u.1).key).sum = 0 := by
    intro k
    induction k with
    | zero => intro _ r hr; omega
    | succ k ih =>
      intro hk r hr
      rcases lt_or_ge r (first k) with h | h
      exacts [ih (Nat.le_of_succ_le hk) r h, (hR k hk).relation_true hx h hr]
  have hu := hU.mul_sideVal_eq (hK ▸ h1 K le_rfl) hg RowFactors.factors
  refine origin_of_general rowChart hs (D := D) (fun d z => ?_) hd hu (List.Perm.refl _)
  rw [← he, word_eval rowChart]
  exact pv_eq_of_checkProductForm hf d z

def factorStep (c : DigitClass) (i m b : ℕ) (rest : Cofactor) : Cofactor :=
  let f := RowFactors.factors i
  .c ⟨i, m, (shortPolyValue c f.p - shortPolyValue c f.n) ^ m, b⟩ rest

end

end QED.FourLoop.GroupV.Path.FormC.Trace

end
