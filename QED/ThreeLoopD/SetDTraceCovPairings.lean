/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.DiracTraceContractions
public import QED.Algebra.DiracTraceExpand
public import QED.ThreeLoopD.SetDTraceCovGram
public import QED.Algebra.IBPCertPoly

/-!
# Integer coefficient computation for the set (d) trace words

Momentum slash atoms are numbered first, followed by the five contracted
indices. Each Gram factor is encoded by its ordered endpoints. The final
coefficient lists are sixteen times the projected traces before the common
factor 1/48, clearing the powers of two in the family Gram map.
-/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.DiracTrace QED.Algebra.IBPCert

/-- The open word followed by either order of the commutator indices.
The final external spin sum has been moved to the front of the trace. -/
@[expose] def sdTraceOpenFactors (reverseCommutator : Bool) : List (TraceFactor ℕ) :=
  [.unitAddSlash (-1) 0, .slash 8, .unitAddSlash (-1) 2, .slash 7,
    .unitAddSlash (-1) 1, .slash 6, .unitAddSlash (-1) 0] ++
    if reverseCommutator then [.slash 10, .slash 9] else [.slash 9, .slash 10]

/-- Integer sign of the closed momentum routing. -/
@[expose] def sdTraceRouteSignInt (σ : Fin 6) : ℤ := ![1, -1, -1, 1, 1, -1] σ

/-- The closed word with an additional gamma at insertion slot j. -/
@[expose] def sdTraceClosedFactors (σ : Fin 6) (j : Fin 4) : List (TraceFactor ℕ) :=
  let fuel := fun i => TraceFactor.unitAddSlash (-sdTraceRouteSignInt σ)
    (3 + (sdTraceLoopOrder σ i).val)
  let line := fun i => if i = j then [fuel i, .slash 10, fuel i] else [fuel i]
  let photon := fun i => TraceFactor.slash (6 + (sdTracePhotonOrder σ i).val)
  [.slash 9] ++ line 0 ++ [photon 0] ++ line 1 ++ [photon 1] ++ line 2 ++ [photon 2] ++ line 3

/-- Insert an edge code into an ordered list. -/
@[expose] def sdTraceInsertEdge (a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | b :: bs => match intCmp a b with
    | .gt => b :: sdTraceInsertEdge a bs
    | _ => a :: b :: bs

/-- Order the few edge codes of a trace pairing by insertion. -/
@[expose] def sdTraceSortEdges : List ℤ → List ℤ
  | [] => []
  | a :: as => sdTraceInsertEdge a (sdTraceSortEdges as)

/-- Encode a trace pairing with the fixed eleven atoms as a sparse term. -/
@[expose] def sdTraceEncodeTerm (t : TracePairing ℕ) : List ℤ × Poly :=
  (sdTraceSortEdges (t.2.map fun (a,b) => Int.ofNat (11 * min a b + max a b)), [t.1])

/-- Decode the edge part of a sparse term. -/
@[expose] def sdTraceDecodeEdges (l : List ℤ) : List (ℕ × ℕ) :=
  l.map fun i => (i.toNat / 11, i.toNat % 11)

/-- Combine the signed pairing expansions for the two commutator words. -/
@[expose] def sdTraceOpenPairings : LinComb :=
  let first := (traceFactorPairings (sdTraceOpenFactors false)).map sdTraceEncodeTerm
  let second := (traceFactorPairings (sdTraceOpenFactors true)).map fun t =>
    sdTraceEncodeTerm (-t.1, t.2)
  LinComb.sumTree 14 ((first ++ second).map fun t => [t])

/-- The closed trace pairings, sorted and collected. -/
@[expose] def sdTraceClosedPairings (σ : Fin 6) (j : Fin 4) : LinComb :=
  LinComb.sumTree 14 ((traceFactorPairings (sdTraceClosedFactors σ j)).map fun t =>
    [sdTraceEncodeTerm t])

/-- Contract a product of an open and closed pairing. -/
@[expose] def sdTraceContractedPair (a b : List ℤ × Poly) : Option (List ℤ × Poly) :=
  (eliminateTraceIndices [10, 9, 8, 7, 6] (sdTraceDecodeEdges (a.1 ++ b.1))).map fun t =>
    sdTraceEncodeTerm (a.2.getD 0 0 * b.2.getD 0 0 * t.1, t.2)

/-- Collect the contractions of a block of the open pairings with all closed pairings.
A block is valid only when all its products have the required incidence counts. -/
@[expose] def sdTraceContractedBlock (l r : LinComb) : Option LinComb := do
  let rows ← l.mapM fun a => do
    let row ← r.mapM (sdTraceContractedPair a)
    some (LinComb.sumTree 12 (row.map fun t => [t]))
  some (LinComb.sumTree 12 rows)

/-- Coefficients of each momentum slash atom in the basis p,k₁,k₂,L. -/
@[expose] def sdTraceMomentumCoeffs : Fin 6 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![1, -1, 0, 0], ![1, -1, -1, 0],
    ![0, 0, 0, 1], ![0, 1, 0, 1], ![0, 1, 1, 1]]

/-- Twice a Gram entry for the six momentum atoms, as an affine function of D. -/
@[expose] def sdTraceAtomGramTwice (D : Fin 9 → ℤ) (i j : Nat) : ℤ :=
  let ci := sdTraceMomentumCoeffs (Fin.ofNat 6 i)
  let cj := sdTraceMomentumCoeffs (Fin.ofNat 6 j)
  (List.ofFn fun a : Fin 4 =>
    (List.ofFn fun b : Fin 4 => ci a * cj b * sdTraceGramTwice D a b).sum).sum

/-- Affine recipe for an atom Gram entry, using the zero selector for its constant. -/
@[expose] def sdTraceAtomRecipe (i j : Nat) : List (Option (Fin 9) × ℤ) :=
  let f := fun D => sdTraceAtomGramTwice D i j
  let c := f (fun _ => 0)
  ((none, c) :: List.ofFn (fun k : Fin 9 =>
    (some k, f (fun x => if x = k then 1 else 0) - c))).filter (fun t => t.2 != 0)

/-- Substitute the affine Gram recipes, distributing factors into labels. -/
@[expose] def sdTraceExpandLabel (l : List ℤ) (c : ℤ) :
    List (ℕ × ℕ) → List (List ℤ × Poly)
  | [] => [(l, [c])]
  | (i,j) :: es => (sdTraceAtomRecipe i j).flatMap fun (k, a) =>
    sdTraceExpandLabel (match k with
      | none => l
      | some x => l.modify x.val (· - 1)) (c * a) es

/-- The base denominator label of the insertion in slot j. -/
@[expose] def sdTraceInsertionLabel (σ : Fin 6) (j : Fin 4) : List ℤ :=
  [1, 1, 1, 1, 1] ++ (List.ofFn (fun k : Fin 3 =>
    ((List.ofFn (sdTraceLoopOrder σ)).count k : ℤ) +
      if sdTraceLoopOrder σ j = k then 1 else 0)).concat 0

/-- Specialize an evaluated contraction block to the set (d) labels. -/
@[expose] def sdTraceLabelBlock (σ : Fin 6) (j : Fin 4) (l : LinComb) : LinComb :=
  let label := sdTraceInsertionLabel σ j
  let ts := l.flatMap fun t =>
    sdTraceExpandLabel label (t.2.getD 0 0 * 2 ^ (4 - t.1.length)) (sdTraceDecodeEdges t.1)
  LinComb.sumTree 14 (ts.map fun t => [t])

end QED.ThreeLoopD.SetDTrace

end
