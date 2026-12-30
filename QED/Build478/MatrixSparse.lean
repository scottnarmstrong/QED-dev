/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Tables
import Std.Data.TreeMap.Lemmas

/-! # Sparse product certificates for the path matrix -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.MatrixCheck

/-- Index the column positions by their labels. -/
def keyIndex {N : ℕ} (keys : Fin N → ℕ) : Std.TreeMap ℕ (Fin N) :=
  (List.finRange N).foldl (fun t j => t.insert (keys j) j) ∅

/-- Check that looking up each label gives back its position. -/
def checkKeys {N : ℕ} (keys : Fin N → ℕ) : Bool :=
  let t := keyIndex keys
  (List.finRange N).all fun j => t[keys j]? == some j

/-- A checked key index gives an injective labelling of the columns. -/
theorem injective_of_checkKeys {N : ℕ} {keys : Fin N → ℕ} (h : checkKeys keys = true) :
    Function.Injective keys := by
  simp only [checkKeys, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq] at h
  intro i j hij
  exact Option.some.inj ((h i).symm.trans (hij ▸ h j))

/-- Check that every term's label occurs at the position returned by the index. -/
def checkSupport {N : ℕ} (keys : Fin N → ℕ) (t : Std.TreeMap ℕ (Fin N))
    (ts : List Term) : Bool :=
  ts.all fun a => match t[a.key]? with
    | some j => keys j == a.key
    | none => false

/-- Passing the support check gives a column for every term in the row. -/
theorem supported_of_checkSupport {N : ℕ} {keys : Fin N → ℕ} {t : Std.TreeMap ℕ (Fin N)}
    {ts : List Term} (h : checkSupport keys t ts = true) : Supported keys ts := by
  intro a ha
  have hh := List.all_eq_true.mp h a ha
  split at hh
  · exact ⟨_, beq_iff_eq.mp hh⟩
  · contradiction

/-- Index all terms of a column by their labels, keeping the order and repeated occurrences. -/
def buckets : List Term → Std.TreeMap ℕ (List Term)
  | [] => ∅
  | v :: vs =>
    let t := buckets vs
    t.insert v.key (v :: t.getD v.key [])

/-- Looking up a label in the index gives exactly the column terms with that label. -/
theorem getD_buckets (vs : List Term) (k : ℕ) :
    (buckets vs).getD k [] = vs.filter (fun v => k == v.key) := by
  induction vs with
  | nil => simp [buckets]
  | cons v vs ih =>
    rw [buckets, Std.TreeMap.getD_insert]
    by_cases h : k = v.key
    · subst k
      simp [ih]
    · have hc : compare v.key k ≠ .eq := by intro he; exact h (compare_eq_iff_eq.mp he).symm
      simp [hc, h, ih]

/-- Read the exact cross product using the index of the column. -/
def indexedCross (ts : List Term) (vs : Std.TreeMap ℕ (List Term)) : List Pair :=
  ts.flatMap fun a => (vs.getD a.key []).map fun b =>
    ⟨a.key, a.den.times b.den, a.num, b.num⟩

/-- The indexed cross product has the same terms in the same order as the definition. -/
theorem indexedCross_eq (ts vs : List Term) : indexedCross ts (buckets vs) = cross ts vs := by
  simp only [indexedCross, cross, getD_buckets]

/-- Use the given gap when present and the unit gap after the list ends. -/
def withGaps : List Pair → List Den → List (Pair × Den)
  | [], _ => []
  | p :: ps, [] => (p, unit) :: withGaps ps []
  | p :: ps, g :: gs => (p, g) :: withGaps ps gs

/-- Attaching gaps leaves every pair in place. -/
theorem withGaps_pairs (ps : List Pair) (gs : List Den) : (withGaps ps gs).map Prod.fst = ps := by
  induction ps generalizing gs with
  | nil => rfl
  | cons p ps ih => cases gs <;> simp [withGaps, ih]

/-- The supplied data for clearing one product entry. -/
structure ProductWitness where
  W : Den
  g : Grid
  gaps : List Den
  gap : Den

/-- Construct a product test from the indexed pairs and the denominator gaps. -/
def ProductWitness.test (w : ProductWitness) (ps : List Pair) : Product :=
  ⟨w.W, w.g, withGaps ps w.gaps, w.gap⟩

/-- Check the number of gaps and the cleared polynomial for one cell. -/
noncomputable def ProductWitness.check (w : ProductWitness) (A : Bank) (D : Den) (Y : Num)
    (ps : List Pair) : Bool :=
  w.gaps.length == ps.length && (w.test ps).ok A D Y

/-- The constructed product contains precisely the cross product, with multiplicity. -/
theorem ProductWitness.pairs (w : ProductWitness) (ts vs : List Term) :
    (cross ts vs).Perm (((w.test (indexedCross ts (buckets vs))).terms).map Prod.fst) := by
  rw [ProductWitness.test, withGaps_pairs, indexedCross_eq]

/-- A successful cell check supplies the product test required by the matrix. -/
theorem ProductWitness.products {w : ProductWitness} {A : Bank} {D : Den} {Y : Num}
    {ps : List Pair} (h : w.check A D Y ps = true) : (w.test ps).ok A D Y = true :=
  (Bool.and_eq_true_iff.mp h).2

end QED.FourLoop.GroupV.Path.FormC.MatrixCheck

end
