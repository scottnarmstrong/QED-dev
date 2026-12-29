/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.MatchingTrace

/-!
# A hard block without loose points, 4: its contribution

`limitIntegrand_block_of_closed`: **a hard block without loose points** in the limit of the
integrand is `(b - a)` times a unit point and `a` times two unit points with a line of length zero
between them. Here `b` and `a` are the numbers `scalarCoeffSum` and `vectorCoeffSum` of the block.

The limit is a sum over charts (`Chart`): the open line `e` of the block, a matching `U` of the
other lines of the block, and a matching `V` of the lines outside together with one more line `none`
that stands for `e`, with the hard edges `K`.

* `matchingWeight_chart`, `traceIn_chart`: the weight and the trace of one term.
* `outerSum_traceOneUnit`, `outerSum_traceTwoUnits`: the sums over `V` and `K`.
* `block_sums`: the sums over `e` and `U`.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF)
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical Matrix

namespace QED.FourLoop.GroupV.Word.Matching

noncomputable section

/-- `P`, a unit point, `Q`. This is the term `P ++ [.unit] ++ Q`, which elaborates slowly if it is
written out. -/
local notation:65 P:65 " ++₁ " Q:66 => HAppend.hAppend (HAppend.hAppend P [Point.unit]) Q

/-- `P`, two unit points, `Q`. -/
local notation:65 P:65 " ++₂ " Q:66 =>
  HAppend.hAppend (HAppend.hAppend P [Point.unit, Point.unit]) Q

/-! ### The two words, and the weights of a matching -/

/-- The word with one unit point in place of the block. -/
abbrev withUnit (P Q : PhotonWord) : PhotonWord := P ++₁ Q

/-- The word with two unit points in place of the block. -/
abbrev withTwoUnits (P Q : PhotonWord) : PhotonWord := P ++₂ Q

/-- The lengths in the word with two unit points: the new line has length zero. -/
def lengthsTwoUnits (P Q : PhotonWord) (r : ℕ → ℝ) : Fin (lineCount (withTwoUnits P Q)) → ℝ :=
  fun a => insertZeroLine P.length r a

/-- The means in the word with two unit points. -/
def meansTwoUnits (S : Finset Photon) (P Q : PhotonWord) (t : Times) (r : ℕ → ℝ) : ℕ → ℝ :=
  leadingMean S (withTwoUnits P Q) t (lengthsTwoUnits P Q r)

/-- The weight of a hard edge. -/
def hardEdgeWeight (S : Finset Photon) (v : PhotonWord) (t : Times) (r : Fin (lineCount v) → ℝ) :
    Sym2 (Fin (lineCount v)) → ℝ :=
  edgeWeight (fun a b : Fin (lineCount v) => innerPairing S v t r a b)
    (fun a b => leadingPairing_comm S v t r (hardPart S v a) (hardPart S v b))

/-- The weight of an edge that is not hard. -/
def slowEdgeWeight (S : Finset Photon) (v : PhotonWord) (t : Times) (r : Fin (lineCount v) → ℝ) :
    Sym2 (Fin (lineCount v)) → ℝ :=
  edgeWeight (fun a b : Fin (lineCount v) => outerPairing S v t r a b)
    (fun a b => leadingPairing_comm S v t r (slowLine S v t r a) (slowLine S v t r b))

/-- The weight of an edge in the block. -/
def blockEdgeWeight (B : PhotonWord) (t : Times) (h : Fin (lineCount B) → ℝ) :
    Sym2 (Fin (lineCount B)) → ℝ :=
  edgeWeight (fun a b : Fin (lineCount B) => gramInv B t h (lineVector B a) (lineVector B b))
    (fun a b => gramInv_comm B t h (lineVector B a) (lineVector B b))

/-- The weight of a matching `E` with the hard edges `H`. -/
def matchingWeight (S : Finset Photon) (v : PhotonWord) (t : Times) (r : Fin (lineCount v) → ℝ)
    (E H : Finset (Sym2 (Fin (lineCount v)))) : ℝ :=
  (∏ u ∈ H, hardEdgeWeight S v t r u) * ∏ u ∈ E \ H, slowEdgeWeight S v t r u

/-- The weight of a matching in the block. -/
def blockWeight (B : PhotonWord) (t : Times) (h : Fin (lineCount B) → ℝ)
    (U : Finset (Sym2 (Fin (lineCount B)))) : ℝ :=
  ∏ u ∈ U, blockEdgeWeight B t h u

/-- The momentum of line `e` of the block is this number times the momentum outside. -/
def openLineCoeff (B : PhotonWord) (t : Times) (h : Fin (lineCount B) → ℝ) (e : Fin (lineCount B)) :
    ℝ :=
  1 - ∑ g, h g * gramInv B t h (lineVector B e) (lineVector B g)

/-- The factor in front of the sum over the matchings in `limitIntegrand`. -/
def limitPrefactor (S : Finset Photon) (v : PhotonWord) (t : Times) (d : ℝ)
    (r : Fin (lineCount v) → ℝ) : ℝ :=
  timeProduct t v * (-1) ^ lineCount v *
    ((leadingGram S v t r).det ^ (-d / 2) * Real.exp (-leadingExponent S v t r))

/-! ### The traces of one term -/

/-- The edges outside of the block as edges of the word with two unit points: `none` stands for the
open line of the block, and here for the new line. -/
def doubleOpenLine (P Q : PhotonWord)
    (V : Finset (Sym2 (Option (Fin (lineCount (withUnit P Q)))))) :
    Finset (Sym2 (Fin (lineCount (withTwoUnits P Q)))) :=
  V.map (doubledLineEquiv P Q).symm.toEmbedding.sym2Map

/-- The trace of the word with two unit points for the matching `V`. -/
def traceTwoUnits (S : Finset Photon) (P Q : PhotonWord) (d : ℝ) (t : Times) (r : ℕ → ℝ)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (V : Finset (Sym2 (Option (Fin (lineCount (withUnit P Q)))))) : ℝ :=
  traceIn d (F ++ matchedWordFactors (withTwoUnits P Q) (doubleOpenLine P Q V) pairIndex
    (meansTwoUnits S P Q t r) pr ki)

/-- The same trace without a factor at the new line; zero if the new line has a partner. -/
def traceOneUnit (S : Finset Photon) (P Q : PhotonWord) (d : ℝ) (t : Times) (r : ℕ → ℝ)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (V : Finset (Sym2 (Option (Fin (lineCount (withUnit P Q)))))) : ℝ :=
  if none ∈ matchedLines V then 0 else
    traceIn d (F ++ factorsWithLines pr ki
      (fun j => if j = P.length then [] else factorsOfLine (withTwoUnits P Q) (doubleOpenLine P Q V)
        pairIndex (meansTwoUnits S P Q t r) j) 0 (withTwoUnits P Q))

/-- The number of the block without an external factor. -/
def scalarNumber (d : ℝ) (B : PhotonWord) (U : Finset (Sym2 (Fin (lineCount B))))
    (e : Fin (lineCount B)) : ℝ :=
  traceIn d ((factorsAround B U pairIndex e).1 ++ (factorsAround B U pairIndex e).2) / 4

/-- The number of the block with one external factor at the open line. -/
def vectorNumber (d : ℝ) (B : PhotonWord) (U : Finset (Sym2 (Fin (lineCount B))))
    (e : Fin (lineCount B)) : ℝ :=
  traceIn d ([externalFactor] ++ (factorsAround B U pairIndex e).1 ++
    externalFactor :: (factorsAround B U pairIndex e).2) / (-(4 * d))

/-! ### The charts of the matchings -/

/-- The assumptions on the word `v`, the block `B` and the lengths `s`. -/
structure IsClosedBlock (S : Finset Photon) (v : PhotonWord) (bp : List PhotonWord) (B : PhotonWord)
    (bq : List PhotonWord) (t : Times) (s : ℕ → ℝ) : Prop where
  covered : IsClosedCovered v
  blocks_eq : hardBlocks S v = bp ++ B :: bq
  length_ne_one : B.length ≠ 1
  loosePoints_eq : loosePoints S B = []
  mem_orth : t ∈ orth Photon
  nonneg : ∀ e, 0 ≤ s e
  lineCount_eq : lineCount v = lineCount B + lineCount (withUnit bp.flatten bq.flatten)

/-- A line of the word belongs to the block or to the lines outside. -/
theorem mem_range_innerLine_iff {k m N : ℕ} (p : ℕ) (hp : p ≤ m) (h : N = k + m) (a : Fin N) :
    a ∈ Set.range (innerLine p hp h) ↔ a ∉ Set.range (outerLine p h) := by
  rw [mem_range_innerLine p hp h, mem_range_outerLine p hp h]
  omega

/-- A chart: the open line of the block, a matching of the other lines of the block, and a matching
of the lines outside and the open line, with its hard edges. -/
abbrev Chart (B P Q : PhotonWord) := Fin (lineCount B) × Finset (Sym2 (Fin (lineCount B))) ×
  Finset (Sym2 (Option (Fin (lineCount (withUnit P Q))))) ×
  Finset (Sym2 (Option (Fin (lineCount (withUnit P Q)))))

/-- The matching of the word that belongs to a chart. -/
def chartEdges {v B P Q : PhotonWord} (h : lineCount v = lineCount B + lineCount (withUnit P Q))
    (x : Chart B P Q) : Finset (Sym2 (Fin (lineCount v))) :=
  let hp : P.length ≤ lineCount (withUnit P Q) := by simp [lineCount]
  let y := matchingOfChart (innerLine P.length hp h) (outerLine P.length h)
    (mem_range_innerLine_iff P.length hp h) x
  y.2.1 ∪ y.2.2.1

/-- The hard edges of the matching that belongs to a chart. -/
def chartHardEdges {v B P Q : PhotonWord}
    (h : lineCount v = lineCount B + lineCount (withUnit P Q)) (x : Chart B P Q) :
    Finset (Sym2 (Fin (lineCount v))) :=
  let hp : P.length ≤ lineCount (withUnit P Q) := by simp [lineCount]
  let y := matchingOfChart (innerLine P.length hp h) (outerLine P.length h)
    (mem_range_innerLine_iff P.length hp h) x
  y.2.1 ∪ y.2.2.2

/-- The sum over the matchings outside with their hard edges. -/
def outerSum (S : Finset Photon) (P Q : PhotonWord) (t : Times) (r : ℕ → ℝ)
    (f : Finset (Sym2 (Option (Fin (lineCount (withUnit P Q))))) → ℝ) : ℝ :=
  ∑ V ∈ Finset.univ.filter IsMatching,
    ∑ K ∈ V.powerset.filter (fun K => none ∉ matchedLines K ∧
      K.card + hardPhotonCount S (withUnit P Q) = hardLineCount S (withUnit P Q)),
      matchingWeight S (withTwoUnits P Q) t (lengthsTwoUnits P Q r) (doubleOpenLine P Q V)
        (doubleOpenLine P Q K) * f V

/-- The open line is the only line without a partner. -/
private theorem matchedLines_eq_erase_iff {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Sym2 α)) (e : α) :
    matchedLines E = Finset.univ.erase e ↔ ∀ a, a ∉ matchedLines E ↔ a = e := by
  constructor
  · intro h a
    simp [h]
  · intro h
    ext a
    simpa using (not_congr (h a))

/-- **The numbers of the block** as sums over the open line and the matchings of the other lines. -/
theorem block_sums (B : PhotonWord) (hp : ∀ x ∈ B, ∃ i : Photon, x = .photon i)
    (hc : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2) (d : ℝ) (t : Times) (r : ℕ → ℝ) :
    let h : Fin (lineCount B) → ℝ := fun a => r a
    let m := timeProduct t B * (-1) ^ lineCount B * (gram B t h).det ^ (-d / 2)
    m * (∑ e,
      ∑ U ∈ Finset.univ.filter (fun U => IsMatching U ∧ matchedLines U = Finset.univ.erase e),
        blockWeight B t h U * scalarNumber d B U e) = scalarCoeffSum d t B r ∧
    m * (∑ e,
      ∑ U ∈ Finset.univ.filter (fun U => IsMatching U ∧ matchedLines U = Finset.univ.erase e),
        blockWeight B t h U * (openLineCoeff B t h e * vectorNumber d B U e)) =
        vectorCoeffSum d t B r := by
  intro h m
  have hset (e : Fin (lineCount B)) :
      Finset.univ.filter (fun E => IsMatching E ∧ matchedLines E = Finset.univ.erase e) =
      Finset.univ.filter (fun E => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a = e) := by
    ext E
    simp only [Finset.mem_filter, matchedLines_eq_erase_iff]
  have hm : m = timeProduct t B * ((-1 : ℝ) ^ lineCount B * (gram B t h).det ^ (-d / 2)) :=
      mul_assoc _ _ _
  rw [hm, vectorCoeffSum_eq]
  constructor <;> rw [mul_assoc]
  · unfold scalarCoeffSum
    apply congrArg (timeProduct t B * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hset e]
    exact (scalarCoeff_eq_sum_traces B d e t h hp hc).symm
  · apply congrArg (timeProduct t B * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    let D := (-1 : ℝ) ^ lineCount B * (gram B t h).det ^ (-d / 2)
    change D * _ = openLineCoeff B t h e * vectorPart B d e t h
    rw [hset e, vectorPart_eq_sum_traces B d e t h hp hc, mul_left_comm (openLineCoeff B t h e)]
    apply congrArg (D * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    exact mul_left_comm _ _ _

/-- **The full terms** give the word with two unit points. It has one line more, and so the other
sign. -/
theorem outerSum_traceTwoUnits (S : Finset Photon) (bp bq : List PhotonWord)
    (hb : hardBlocks S (withUnit bp.flatten bq.flatten) = bp ++ [.unit] :: bq) (d : ℝ) (t : Times)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (r : ℕ → ℝ) :
    limitPrefactor S (withUnit bp.flatten bq.flatten) t d (fun a => r a) *
        outerSum S bp.flatten bq.flatten t r (traceTwoUnits S bp.flatten bq.flatten d t r F pr ki) =
      -limitIntegrand S (withTwoUnits bp.flatten bq.flatten) d t F pr ki
          (fun a => insertZeroLine bp.flatten.length r a) := by
  let P := bp.flatten
  let Q := bq.flatten
  have hlim := limitIntegrand_doubled S bp bq hb d t r F pr ki
  rw [hlim, prefactor_doubled S P Q r t d, neg_mul, neg_neg]
  apply congrArg (limitPrefactor S (withUnit P Q) t d (fun a => r a) * ·)
  unfold outerSum
  refine Finset.sum_congr rfl fun V _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext K
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => and_comm

/-! ### Sums over matchings that do not use the open line -/

/-- The weight of the image of a matching under an embedding of the lines. -/
private theorem matchingWeight_map {α : Type*} [DecidableEq α] (S : Finset Photon) (w : PhotonWord)
    (t : Times) (r : Fin (lineCount w) → ℝ) (i : α ↪ Fin (lineCount w)) (V K : Finset (Sym2 α)) :
    matchingWeight S w t r (V.map i.sym2Map) (K.map i.sym2Map) =
      (∏ u ∈ K, hardEdgeWeight S w t r (i.sym2Map u)) *
        ∏ u ∈ V \ K, slowEdgeWeight S w t r (i.sym2Map u) := by
  unfold matchingWeight
  rw [← Finset.map_sdiff, Finset.prod_map, Finset.prod_map]

/-- A matching of the old lines has no edge at `none`. -/
private theorem none_notMem_matchedLines_map {α : Type*} (E : Finset (Sym2 α)) :
    none ∉ matchedLines (E.map (Function.Embedding.some (α := α)).sym2Map) := by
  rw [matchedLines_map]
  rintro h
  obtain ⟨a, _, he⟩ := Finset.mem_map.mp h
  change some a = none at he
  cases he

/-- If the terms with an edge at `none` are zero, the sum is a sum over the matchings of the old
lines. -/
private theorem sum_matchings_option {α : Type*} [Fintype α] [DecidableEq α] (n m : ℕ)
    (T : Finset (Sym2 (Option α)) → Finset (Sym2 (Option α)) → ℝ)
    (hz : ∀ V K, none ∈ matchedLines V → T V K = 0) :
    (∑ V ∈ Finset.univ.filter IsMatching,
      ∑ K ∈ V.powerset.filter (fun K => none ∉ matchedLines K ∧ K.card + n = m), T V K) =
    ∑ E ∈ Finset.univ.filter IsMatching,
      ∑ H ∈ E.powerset.filter (fun H => H.card + n = m),
        T (E.map (Function.Embedding.some (α := α)).sym2Map)
        (H.map (Function.Embedding.some (α := α)).sym2Map) := by
  let i : α ↪ Option α := Function.Embedding.some
  let W := Finset.univ.filter (fun V : Finset (Sym2 (Option α)) =>
    IsMatching V ∧ none ∉ matchedLines V)
  let G (V : Finset (Sym2 (Option α))) :=
    ∑ K ∈ V.powerset.filter (fun K => none ∉ matchedLines K ∧ K.card + n = m), T V K
  refine Eq.trans (b := ∑ V ∈ W, G V) ?_ ?_
  · symm
    refine Finset.sum_subset (fun V hV => ?_) ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hV).2.1⟩
    · intro V hv hV
      have hh : none ∈ matchedLines V := by
        by_contra ha
        exact hV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2, ha⟩)
      exact Finset.sum_eq_zero fun K _ => hz V K hh
  symm
  refine Finset.sum_bij (fun E _ => E.map i.sym2Map) ?_ ?_ ?_ ?_
  · intro E he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isMatching_map i E).mpr
      (Finset.mem_filter.mp he).2, none_notMem_matchedLines_map E⟩
  · intro E _ E' _ he
    exact Finset.map_injective i.sym2Map he
  · intro V hV
    obtain ⟨_, hv, hn⟩ := Finset.mem_filter.mp hV
    have hr (u : Sym2 (Option α)) (hu : u ∈ V) (x : Option α) (hx : x ∈ u) :
        x ∈ Set.range i := by
      cases x with
      | some a => exact ⟨a, rfl⟩
      | none =>
        obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hx
        exact (hn (mem_matchedLines.mpr ⟨b, hu⟩)).elim
    obtain ⟨E, rfl⟩ := exists_map_eq i V hr
    exact ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isMatching_map _ E).mp hv⟩, rfl⟩
  · intro E _
    have hm := sum_powerset_map i E (fun k => k + n = m) (T (E.map i.sym2Map))
    refine Eq.trans ?_ (hm.symm.trans ?_)
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext H
      simp only [Finset.mem_filter]
    · unfold G
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext H
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact and_congr_right fun hs =>
        (and_iff_right (fun h => none_notMem_matchedLines_map E (matchedLines_mono hs h))).symm

/-- A matching of the old lines, in the word with two unit points. -/
private theorem doubleOpenLine_map_some (P Q : PhotonWord)
    (E : Finset (Sym2 (Fin (lineCount (withUnit P Q))))) :
    doubleOpenLine P Q (E.map Function.Embedding.some.sym2Map) = E.map (oldLine P Q).sym2Map := by
  unfold doubleOpenLine
  rw [Finset.map_map]
  refine congrArg (fun i => E.map i) ?_
  ext u
  induction u using Sym2.ind with
  | _ a b => rfl

/-- The old lines have the same vectors in the word with two unit points. -/
private theorem lineVector_oldLine (P Q : PhotonWord) (a : Fin (lineCount (withUnit P Q))) :
    lineVector (withTwoUnits P Q) (oldLine P Q a) = lineVector (withUnit P Q) a := by
  have h : (oldLine P Q a).val = lineAfterInsert P.length 1 a := doubledLineEquiv_symm_some P Q a
  have hc : photonsOver (withTwoUnits P Q) (lineAfterInsert P.length 1 a) =
      photonsOver (withUnit P Q) a := by
    simpa only [withUnit, withTwoUnits, List.append_assoc, List.cons_append, List.nil_append] using
      photonsOver_insert_old P (.unit :: Q) .unit (by simp) a
  unfold lineVector
  rw [h, hc]

/-- The weight of a matching of the old lines is the same in both words. -/
private theorem matchingWeight_oldLine (S : Finset Photon) (P Q : PhotonWord) (t : Times)
    (r : ℕ → ℝ) (E H : Finset (Sym2 (Fin (lineCount (withUnit P Q))))) :
    matchingWeight S (withTwoUnits P Q) t (lengthsTwoUnits P Q r) (E.map (oldLine P Q).sym2Map)
      (H.map (oldLine P Q).sym2Map) = matchingWeight S (withUnit P Q) t (fun a => r a) E H := by
  have h := (pairings_doubled S P Q t r).2.2
  rw [matchingWeight_map]
  unfold matchingWeight
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (Finset.prod_congr rfl ?_)
  · intro u _
    induction u using Sym2.ind with
    | _ a b =>
      exact congrArg (· / 2) (h _ _ _ _ (lineVector_oldLine P Q a) (lineVector_oldLine P Q b)).1
  · intro u _
    induction u using Sym2.ind with
    | _ a b =>
      exact congrArg (· / 2) (h _ _ _ _ (lineVector_oldLine P Q a) (lineVector_oldLine P Q b)).2

/-- **The terms without the slashed momentum** give the word with one unit point. -/
theorem outerSum_traceOneUnit (S : Finset Photon) (bp bq : List PhotonWord) (d : ℝ) (t : Times)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (hF : HasClosedIndices F pr ki (withUnit bp.flatten bq.flatten)) (r : ℕ → ℝ) :
    limitPrefactor S (withUnit bp.flatten bq.flatten) t d (fun a => r a) *
        outerSum S bp.flatten bq.flatten t r (traceOneUnit S bp.flatten bq.flatten d t r F pr ki) =
      limitIntegrand S (withUnit bp.flatten bq.flatten) d t F pr ki (fun a => r a) := by
  let P := bp.flatten
  let Q := bq.flatten
  let w := withUnit P Q
  let T (V K : Finset (Sym2 (Option (Fin (lineCount w))))) :=
    matchingWeight S (withTwoUnits P Q) t (lengthsTwoUnits P Q r) (doubleOpenLine P Q V)
        (doubleOpenLine P Q K) * traceOneUnit S P Q d t r F pr ki V
  have hz (V K) (h : none ∈ matchedLines V) : T V K = 0 := by
    unfold T traceOneUnit
    rw [ite_eq_left h, mul_zero]
  rw [limitIntegrand_eq_sum_matchings]
  apply congrArg (limitPrefactor S w t d (fun a => r a) * ·)
  refine (sum_matchings_option (hardPhotonCount S w) (hardLineCount S w) T hz).trans ?_
  refine Finset.sum_congr rfl fun E he => Finset.sum_congr rfl fun H _ => ?_
  unfold T traceOneUnit
  rw [ite_eq_right (none_notMem_matchedLines_map E), doubleOpenLine_map_some,
      doubleOpenLine_map_some, matchingWeight_oldLine]
  exact congrArg (matchingWeight S w t (fun a => r a) E H * ·)
    (traceIn_skip_new_line S P Q t r F pr ki d hF E (Finset.mem_filter.mp he).2)

/-! ### The weight of one term -/

/-- If the weights of two words agree for all pairs of lines, up to a factor `c` at `none`, they
agree for the edges of a matching. -/
private theorem edges_of_endpoints {α : Type*} [DecidableEq α] (V K : Finset (Sym2 (Option α)))
    (hv : IsMatching V) (hk : none ∉ matchedLines K)
    (Ci Ci₂ Co Co₂ : Sym2 (Option α) → ℝ) (c : ℝ)
    (h : ∀ a b, Ci s(some a, some b) = Ci₂ s(some a, some b) ∧
                 Co s(some a, some b) = Co₂ s(some a, some b))
    (ho : ∀ b, Co s(none, some b) = c * Co₂ s(none, some b)) :
    (∀ u ∈ K, Ci u = Ci₂ u) ∧
    ∀ u ∈ V \ K, Co u = if none ∈ u then c * Co₂ u else Co₂ u := by
  constructor
  · intro u hu
    induction u using Sym2.ind with
    | _ a b =>
      cases a with
      | none => exact (hk (mem_matchedLines.mpr ⟨b, hu⟩)).elim
      | some a =>
        cases b with
        | none => exact (hk (mem_matchedLines.mpr ⟨some a, Sym2.eq_swap ▸ hu⟩)).elim
        | some b => exact (h a b).1
  · intro u hu
    by_cases hm : none ∈ u
    · rw [ite_eq_left hm]
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hm
      cases b with
      | none => exact (hv.1 none (Finset.mem_sdiff.mp hu).1).elim
      | some b => exact ho b
    · rw [ite_eq_right hm]
      induction u using Sym2.ind with
      | _ a b =>
        cases a with
        | none => exact (hm (Sym2.mem_mk_left _ _)).elim
        | some a =>
          cases b with
          | none => exact (hm (Sym2.mem_mk_right _ _)).elim
          | some b => exact (h a b).2

/-- The weight of a hard edge in the block does not depend on the rest of the word. -/
private theorem hardEdgeWeight_innerLine {S : Finset Photon} {v : PhotonWord} {bp : List PhotonWord}
    {B : PhotonWord} {bq : List PhotonWord} {t : Times} {s : ℕ → ℝ}
    (h : IsClosedBlock S v bp B bq t s)
    (hp : bp.flatten.length ≤ lineCount (withUnit bp.flatten bq.flatten))
    (u : Sym2 (Fin (lineCount B))) :
    hardEdgeWeight S v t (fun a => s a)
        ((innerLine bp.flatten.length hp h.lineCount_eq).sym2Map u) =
      blockEdgeWeight B t (fun a => s (bp.flatten.length + a)) u := by
  obtain ⟨_, _, _, hi, _⟩ :=
    gaussian_of_block S v h.covered bp B bq h.blocks_eq h.length_ne_one .unit
        (Or.inr ⟨h.loosePoints_eq, rfl⟩) t h.mem_orth s h.nonneg
  induction u using Sym2.ind with
  | _ a b =>
    let C (W : PhotonWord) :=
      gramInv W t (fun j => s (bp.flatten.length + j)) (lineVector W a) (lineVector W b)
    have he := (hi a a.isLt b b.isLt).trans
        (congrArg C (eq_of_loosePoints_nil h.loosePoints_eq).2.1)
    exact congrArg (· / 2) he

/-- **The weight of one term** is a product. If the open line has a partner outside, there is one
more factor `openLineCoeff`. -/
theorem matchingWeight_chart {S : Finset Photon} {v : PhotonWord} {bp : List PhotonWord}
    {B : PhotonWord} {bq : List PhotonWord} {t : Times} {s : ℕ → ℝ}
    (h : IsClosedBlock S v bp B bq t s) (e : Fin (lineCount B))
    (U : Finset (Sym2 (Fin (lineCount B))))
    (V K : Finset (Sym2 (Option (Fin (lineCount (withUnit bp.flatten bq.flatten))))))
    (hx : IsChart e U V K) :
    matchingWeight S v t (fun a => s a) (chartEdges h.lineCount_eq (e, U, V, K))
        (chartHardEdges h.lineCount_eq (e, U, V, K)) =
      blockWeight B t (fun a => s (bp.flatten.length + a)) U *
        matchingWeight (S \ photonsOf B) (withTwoUnits bp.flatten bq.flatten) t
          (lengthsTwoUnits bp.flatten bq.flatten (removeLines bp.flatten.length (lineCount B) s))
          (doubleOpenLine bp.flatten bq.flatten V) (doubleOpenLine bp.flatten bq.flatten K) *
        if none ∈ matchedLines V then
          openLineCoeff B t (fun a => s (bp.flatten.length + a)) e
        else 1 := by
  let P := bp.flatten
  let Q := bq.flatten
  let p := P.length
  let r := removeLines p (lineCount B) s
  let c := openLineCoeff B t (fun a => s (p + a)) e
  let S' := S \ photonsOf B
  have hp : p ≤ lineCount (withUnit P Q) := by simp [p, withUnit, lineCount]
  let i := innerLine p hp h.lineCount_eq
  let o := outerLine p h.lineCount_eq
  have hr := mem_range_innerLine_iff p hp h.lineCount_eq
  let j := withOpenLine o (i e) ((hr (i e)).mp ⟨e, rfl⟩)
  let D := (doubledLineEquiv P Q).symm.toEmbedding
  let Ci := hardEdgeWeight S v t (fun a => s a)
  let Co := slowEdgeWeight S v t (fun a => s a)
  let Ci₂ := hardEdgeWeight S' (withTwoUnits P Q) t (lengthsTwoUnits P Q r)
  let Co₂ := slowEdgeWeight S' (withTwoUnits P Q) t (lengthsTwoUnits P Q r)
  obtain ⟨_, hpair, hoff⟩ :=
    pairings_open_line S v h.covered bp B bq h.blocks_eq h.length_ne_one h.loosePoints_eq t
        h.mem_orth s h.nonneg
  have hd (a : Fin (lineCount (withUnit P Q))) : (D (some a)).val = lineAfterInsert p 1 a :=
      doubledLineEquiv_symm_some P Q a
  have hn : (D none).val = p := congrArg Fin.val (doubledLineEquiv_symm_none P Q)
  have hsame (a b : Fin (lineCount (withUnit P Q))) :
      Ci (j.sym2Map s(some a, some b)) = Ci₂ (D.sym2Map s(some a, some b)) ∧
      Co (j.sym2Map s(some a, some b)) = Co₂ (D.sym2Map s(some a, some b)) := by
    change innerPairing S v t _ (lineAfterInsert p (lineCount B) a)
        (lineAfterInsert p (lineCount B) b) / 2 =
        innerPairing S' (withTwoUnits P Q) t (lengthsTwoUnits P Q r) (D (some a)) (D (some b)) / 2 ∧
      outerPairing S v t _ (lineAfterInsert p (lineCount B) a) (lineAfterInsert p (lineCount B) b) /
          2 =
        outerPairing S' (withTwoUnits P Q) t (lengthsTwoUnits P Q r) (D (some a)) (D (some b)) / 2
    rw [hd, hd]
    have ha := hpair a a.isLt b b.isLt
    exact ⟨congrArg (· / 2) ha.1, congrArg (· / 2) ha.2⟩
  have hmark (a : Fin (lineCount (withUnit P Q))) :
      Co (j.sym2Map s(none, some a)) = c * Co₂ (D.sym2Map s(none, some a)) := by
    change outerPairing S v t (fun b => s b) (p + e) (lineAfterInsert p (lineCount B) a) / 2 =
      c * (outerPairing S' (withTwoUnits P Q) t (lengthsTwoUnits P Q r) (D none) (D (some a)) / 2)
    rw [hn, hd, ← mul_div_assoc]
    exact congrArg (· / 2) ((hoff e e.isLt).2 a a.isLt).1
  obtain ⟨hk, hv⟩ := edges_of_endpoints V K hx.2.1 hx.2.2.2.2
    (fun u => Ci (j.sym2Map u)) (fun u => Ci₂ (D.sym2Map u))
    (fun u => Co (j.sym2Map u)) (fun u => Co₂ (D.sym2Map u)) c hsame hmark
  have hs := (isSplitAt_map_iff i o hr e U V K).mpr hx
  have hdj := disjoint_of_disjoint_matchedLines (IsSplitAt.disjoint_matchedLines hs)
  unfold doubleOpenLine
  rw [matchingWeight_map]
  exact prod_weights_split i j none U V K hx.2.1 hx.2.2.2.2 hdj Ci Co
    (blockEdgeWeight B t (fun a => s (p + a))) (fun u => Ci₂ (D.sym2Map u))
    (fun u => Co₂ (D.sym2Map u)) c (fun u _ => hardEdgeWeight_innerLine h hp u) hk hv hx.2.2.1

/-! ### The trace of one term -/

/-- The indices of the edges are at least 6. -/
private theorem six_le_pairIndex {n : ℕ} (u : Sym2 (Fin n)) :
    6 ≤ pairIndex u := Nat.le_add_right _ _

/-- A list `slot` in place of the factor of the new line changes the word only at this line. -/
private theorem factorsWithLines_new_line (P Q : PhotonWord) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (g : ℕ → List (Factor ℝ)) (slot : List (Factor ℝ)) :
    F ++ factorsWithLines pr ki (fun j => if j = P.length then slot else g j) 0 (withTwoUnits P Q) =
      F ++ factorsWithLines pr ki g (P.length + 2) Q ++ g (P.length + 1) ++ slot ++
        factorsWithLines pr ki g 0 P := by
  let f := fun j => if j = P.length then slot else g j
  have hl : factorsWithLines pr ki f 0 P = factorsWithLines pr ki g 0 P :=
    factorsWithLines_congr pr ki f g 0 P fun j _ hj => ite_eq_right (by omega)
  have hr : factorsWithLines pr ki f (P.length + 2) Q = factorsWithLines pr ki g (P.length + 2) Q :=
    factorsWithLines_congr pr ki f g _ Q fun j hj _ => ite_eq_right (by omega)
  have hm : factorsWithLines pr ki f P.length [.unit, .unit] = g (P.length + 1) ++ slot := by
    simp [factorsWithLines_cons, pointFactors, f]
  change F ++ factorsWithLines pr ki f 0 (withTwoUnits P Q) = _
  simp only [withTwoUnits, factorsWithLines_append, List.length_cons, List.length_nil,
    Nat.zero_add, hl, hr, hm, List.append_assoc]

/-- If the new line is open and has mean zero, its factor is `prop 0`. -/
private theorem matchedWordFactors_new_line (P Q : PhotonWord) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (E : Finset (Sym2 (Fin (lineCount (withTwoUnits P Q)))))
    (he : partner E (newLine P Q) = newLine P Q) (l : Sym2 (Fin (lineCount (withTwoUnits P Q))) → ℕ)
    (m : ℕ → ℝ) :
    let g := factorsOfLine (withTwoUnits P Q) E l m
    let m₀ := fun j => if j = P.length then 0 else m j
    F ++ matchedWordFactors (withTwoUnits P Q) E l m₀ pr ki =
      (F ++ factorsWithLines pr ki g (P.length + 2) Q ++ g (P.length + 1)) ++
        .prop 0 :: factorsWithLines pr ki g 0 P := by
  intro g m₀
  have hg : factorsOfLine (withTwoUnits P Q) E l m₀ =
      fun j => if j = P.length then [.prop 0] else g j := by
    funext j
    by_cases hj : j = P.length
    · subst j
      rw [ite_eq_left rfl]
      have hu := factorsOfLine_val (withTwoUnits P Q) E l m₀ (newLine P Q)
      rw [matchedLineFactor, ite_eq_left he] at hu
      simpa only [newLine, m₀, ite_true] using hu
    · rw [ite_eq_right hj]
      unfold g factorsOfLine
      split
      · simp only [matchedLineFactor, m₀, ite_eq_right hj]
      · rfl
  change F ++ factorsWithLines pr ki (factorsOfLine (withTwoUnits P Q) E l m₀) 0
      (withTwoUnits P Q) = _
  rw [hg, factorsWithLines_new_line, List.append_assoc _ [_], List.singleton_append]

/-- If the new line is open, the trace without its factor is the trace with mean zero there. -/
private theorem traceIn_new_line (P Q : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (hF : HasClosedIndices F pr ki (withTwoUnits P Q))
    (E : Finset (Sym2 (Fin (lineCount (withTwoUnits P Q))))) (hE : IsMatching E)
    (he : partner E (newLine P Q) = newLine P Q) (l : Sym2 (Fin (lineCount (withTwoUnits P Q))) → ℕ)
    (hi : Set.InjOn l E) (hn : ∀ u ∈ E, 6 ≤ l u) (d : ℝ) (m : ℕ → ℝ) :
    let g := factorsOfLine (withTwoUnits P Q) E l m
    let m₀ := fun j => if j = P.length then 0 else m j
    traceIn d (F ++ factorsWithLines pr ki g (P.length + 2) Q ++ g (P.length + 1) ++
      factorsWithLines pr ki g 0 P) =
          traceIn d (F ++ matchedWordFactors (withTwoUnits P Q) E l m₀ pr ki) := by
  intro g m₀
  have hp := pairedF_matchedWordFactors _ E hE l hi hn m₀ pr ki F hF
  have h := matchedWordFactors_new_line P Q F pr ki E he l m
  rw [h] at hp ⊢
  symm
  apply traceIn_prop_zero
  intro q
  simpa only [QED.DimReg.FormalTrace.countF_append, QED.DimReg.FormalTrace.countF_prop] using hp q

/-- This trace does not depend on the indices of the edges. -/
private theorem traceIn_new_line_indices (P Q : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (hF : HasClosedIndices F pr ki (withTwoUnits P Q))
    (E : Finset (Sym2 (Fin (lineCount (withTwoUnits P Q))))) (hE : IsMatching E)
    (he : partner E (newLine P Q) = newLine P Q) (l : Sym2 (Fin (lineCount (withTwoUnits P Q))) → ℕ)
    (hi : Set.InjOn l E) (hn : ∀ u ∈ E, 6 ≤ l u) (d : ℝ) (m : ℕ → ℝ) :
    let g := factorsOfLine (withTwoUnits P Q) E l m
    traceIn d (F ++ factorsWithLines pr ki g (P.length + 2) Q ++ g (P.length + 1) ++
      factorsWithLines pr ki g 0 P) =
      traceIn d (F ++ factorsWithLines pr ki
        (fun j => if j = P.length then [] else factorsOfLine (withTwoUnits P Q) E pairIndex m j) 0
          (withTwoUnits P Q)) := by
  intro g
  rw [factorsWithLines_new_line, List.append_nil]
  refine (traceIn_new_line P Q F pr ki hF E hE he l hi hn d m).trans ?_
  refine Eq.trans ?_ (traceIn_new_line P Q F pr ki hF E hE he pairIndex (pairIndex_injOn hE)
    (fun u _ => six_le_pairIndex u) d m).symm
  exact traceIn_change_indices _ E hE l pairIndex hi (pairIndex_injOn hE) hn
    (fun u _ => six_le_pairIndex u) d _ F pr ki hF

/-- The list of a line of the word, by the factor of the matching. -/
private theorem factorsOfLine_eq_matchedFactor (w : PhotonWord)
    (E : Finset (Sym2 (Fin (lineCount w)))) (l : Sym2 (Fin (lineCount w)) → ℕ) (m : ℕ → ℝ)
    (a : Fin (lineCount w)) :
    factorsOfLine w E l m a = [matchedFactor E l (fun b => m b) a] := by
  rw [factorsOfLine_val]
  by_cases h : partner E a = a <;> simp only [matchedFactor, matchedLineFactor, h, ite_true,
      ite_false]

/-- The list of a line of the word for a matching that comes from an embedding. -/
private theorem factorsOfLine_liftIndex {α : Type*} (w : PhotonWord) (i : α ↪ Fin (lineCount w))
    (V : Finset (Sym2 α)) (hv : IsMatching V) (l : Sym2 α → ℕ) (m : ℕ → ℝ) (a : α) :
    factorsOfLine w (V.map i.sym2Map) (liftIndex i.sym2Map l) m (i a) =
      [matchedFactor V l (fun b => m (i b)) a] := by
  have hl : liftIndex i.sym2Map l s(i a, i (partner V a)) = l s(a, partner V a) :=
    liftIndex_apply i.sym2Map l s(a, partner V a)
  rw [factorsOfLine_eq_matchedFactor]
  simp only [matchedFactor, partner_map i V hv, i.injective.eq_iff, hl]

/-- **The factors of the lines of the word** for a chart: outside of the block they are those of the
word with two unit points, in the block those with means zero, and at the open line that of the new
line with its mean times `c`. -/
private theorem factorsOfLine_chart (v P B Q : PhotonWord)
    (hp : P.length ≤ lineCount (withUnit P Q))
    (hN : lineCount v = lineCount B + lineCount (withUnit P Q)) (e : Fin (lineCount B))
    (U : Finset (Sym2 (Fin (lineCount B))))
    (V K : Finset (Sym2 (Option (Fin (lineCount (withUnit P Q)))))) (hx : IsChart e U V K)
    (M m : ℕ → ℝ) (c : ℝ)
    (hm : ∀ j < lineCount (withUnit P Q), M (lineAfterInsert P.length (lineCount B) j) =
      m (lineAfterInsert P.length 1 j))
    (ho : M (P.length + e) = c * m P.length) :
    let i := innerLine P.length hp hN
    let o := outerLine P.length hN
    let j := withOpenLine o (i e) ((mem_range_innerLine_iff P.length hp hN (i e)).mp ⟨e, rfl⟩)
    let D := (doubledLineEquiv P Q).symm.toEmbedding
    let nU := fun u => pairIndex (i.sym2Map u)
    let nV := fun u => pairIndex (j.sym2Map u)
    let f := factorsOfLine v (U.map i.sym2Map ∪ V.map j.sym2Map) pairIndex M
    let g := factorsOfLine (withTwoUnits P Q) (doubleOpenLine P Q V) (liftIndex D.sym2Map nV) m
    let z := matchedFactor V nV (fun a => m (D a)) none
    (∀ a < lineCount (withUnit P Q), f (lineAfterInsert P.length (lineCount B) a) =
      g (lineAfterInsert P.length 1 a)) ∧
    g P.length = [z] ∧
    ∀ a < lineCount B, f (P.length + a) =
      if a = e.val then [scaleMean c z] else masslessLineFactor B U nU a := by
  intro i o j D nU nV f g z
  let E := U.map i.sym2Map ∪ V.map j.sym2Map
  let M' := fun a : Fin (lineCount v) => M a
  let m' := fun a => m (D a)
  have hd (a : Fin (lineCount (withUnit P Q))) : (D (some a)).val = lineAfterInsert P.length 1 a :=
      doubledLineEquiv_symm_some P Q a
  have hn : (D none).val = P.length := congrArg Fin.val (doubledLineEquiv_symm_none P Q)
  have hs (a) : M' (o a) = m' (some a) := by
    unfold m'
    rw [hd]
    exact hm a a.isLt
  have he : M' (i e) = c * m' none := by
    unfold m'
    rw [hn]
    exact ho
  obtain ⟨hU, hV, hz⟩ := matchedFactor_of_isChart i o (mem_range_innerLine_iff P.length hp hN)
    e U V K hx M' m' c hs he
  have hf (a) : f a.val = [matchedFactor E pairIndex M' a] :=
    factorsOfLine_eq_matchedFactor v E pairIndex M a
  have hg (a) : g (D a) = [matchedFactor V nV m' a] :=
    factorsOfLine_liftIndex (withTwoUnits P Q) D V hx.2.1 nV m a
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    let b : Fin (lineCount (withUnit P Q)) := ⟨a, ha⟩
    rw [← hd b]
    exact (hf (o b)).trans ((congrArg (fun z => [z]) (hV b)).trans (hg (some b)).symm)
  · rw [← hn]
    exact hg none
  · intro a ha
    by_cases h : a = e.val
    · subst a
      rw [ite_eq_left rfl]
      exact (hf (i e)).trans (congrArg (fun z => [z]) hz)
    · let b : Fin (lineCount B) := ⟨a, ha⟩
      have hb : b ≠ e := fun heq => h (congrArg Fin.val heq)
      rw [ite_eq_right h]
      have htest : masslessLineFactor B U nU a = [matchedFactor U nU (fun _ => 0) b] :=
        factorsOfLine_eq_matchedFactor B U nU (fun _ => 0) b
      exact (hf (i b)).trans ((congrArg (fun z => [z]) (hU b hb)).trans htest.symm)

/-- The factor `c` belongs to the weight if the open line has a partner. -/
private def openWeight (c : ℝ) : Factor ℝ → ℝ
  | .prop _ => 1
  | .site _ => c

/-- Only an open line gives the term without the slashed momentum. -/
private def scalarTerm (z : Factor ℝ) (x : ℝ) : ℝ :=
  match z with
  | .prop _ => x
  | .site _ => 0

/-- The traces of the word with two unit points, and the weight of the open line, for any indices of
the edges. -/
private theorem traces_outside (S : Finset Photon) (P Q : PhotonWord) (t : Times) (r : ℕ → ℝ)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (hF : HasClosedIndices F pr ki (withTwoUnits P Q))
    (V : Finset (Sym2 (Option (Fin (lineCount (withUnit P Q)))))) (hv : IsMatching V)
    (l : Sym2 (Option (Fin (lineCount (withUnit P Q)))) → ℕ) (hi : Set.InjOn l V)
    (hn : ∀ u ∈ V, 6 ≤ l u) (d c : ℝ) :
    let D := (doubledLineEquiv P Q).symm.toEmbedding
    let name := liftIndex D.sym2Map l
    let m := meansTwoUnits S P Q t r
    let g := factorsOfLine (withTwoUnits P Q) (doubleOpenLine P Q V) name m
    let z := matchedFactor V l (fun a => m (D a)) none
    traceIn d (F ++ factorsWithLines pr ki g 0 (withTwoUnits P Q)) =
        traceTwoUnits S P Q d t r F pr ki V ∧
    openWeight c z = (if none ∈ matchedLines V then c else 1) ∧
    scalarTerm z (traceIn d (F ++ factorsWithLines pr ki g (P.length + 2) Q ++ g (P.length + 1) ++
      factorsWithLines pr ki g 0 P)) = traceOneUnit S P Q d t r F pr ki V := by
  intro D name m g z
  have hV : IsMatching (doubleOpenLine P Q V) := (isMatching_map D V).mpr hv
  obtain ⟨hi', hn'⟩ := liftIndex_injOn D.sym2Map l V hi hn
  constructor
  · exact traceIn_change_indices _ _ hV name pairIndex hi' (pairIndex_injOn hV) hn'
      (fun u _ => six_le_pairIndex u) d m F pr ki hF
  by_cases h : none ∈ matchedLines V
  · have hh : partner V none ≠ none := fun he => (partner_eq_self_iff hv _).mp he h
    unfold z matchedFactor traceOneUnit
    rw [ite_eq_right hh, ite_eq_left h, ite_eq_left h]
    exact ⟨rfl, rfl⟩
  · have he := (partner_eq_self_iff hv none).mpr h
    have hh := partner_map D V hv none
    rw [he, show D none = newLine P Q from doubledLineEquiv_symm_none P Q] at hh
    unfold z matchedFactor traceOneUnit
    rw [ite_eq_left he, ite_eq_right h, ite_eq_right h]
    exact ⟨rfl, traceIn_new_line_indices P Q F pr ki hF _ hV hh name hi' hn' d m⟩

/-- The numbers of the block for any indices of the edges. -/
private theorem numbers_of_block (d : ℝ) (B : PhotonWord) (e : Fin (lineCount B))
    (U : Finset (Sym2 (Fin (lineCount B)))) (hu : IsMatching U) (he : partner U e = e)
    (l : Sym2 (Fin (lineCount B)) → ℕ) (hi : Set.InjOn l U) (hn : ∀ u ∈ U, 6 ≤ l u)
    (hp : ∀ x ∈ B, ∃ i : Photon, x = .photon i)
    (hc : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2) :
    let a := (factorsAround B U l e).1
    let b := (factorsAround B U l e).2
    traceIn d (a ++ b) / 4 = scalarNumber d B U e ∧
    traceIn d ([externalFactor] ++ a ++ externalFactor :: b) / (-(4 * d)) =
      vectorNumber d B U e := by
  have h0 := (traceIn_massless B U hu l hi hn e he d hp hc).symm.trans
    (traceIn_massless B U hu pairIndex (pairIndex_injOn hu) (fun u _ => six_le_pairIndex u) e he d
      hp hc)
  have h1 := (traceIn_external B U hu l hi hn e he d hp hc).symm.trans
    (traceIn_external B U hu pairIndex (pairIndex_injOn hu) (fun u _ => six_le_pairIndex u) e he d
      hp hc)
  exact ⟨congrArg (· / 4) h0, congrArg (· / (-(4 * d))) h1⟩

/-- **The trace of the word** by the numbers of the block and the traces outside. -/
private theorem traceIn_word (d : ℝ) (hd : d ≠ 0) (P B Q : PhotonWord) (e : Fin (lineCount B))
    (U : Finset (Sym2 (Fin (lineCount B)))) (hu : IsMatching U)
    (he : matchedLines U = Finset.univ.erase e) (l : Sym2 (Fin (lineCount B)) → ℕ)
    (hi : Set.InjOn l U) (hn : ∀ u ∈ U, 6 ≤ l u) (hp : ∀ x ∈ B, ∃ i : Photon, x = .photon i)
    (hc : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2) (F : List (Factor ℝ))
    (pr ki : Letter ℝ) (f g : ℕ → List (Factor ℝ)) (c : ℝ) (z : Factor ℝ)
    (hf : ∀ j ≥ lineCount (P ++ B ++ Q), f j = [])
    (hg : ∀ j ≥ lineCount (withTwoUnits P Q), g j = [])
    (ho : ∀ j < lineCount (withUnit P Q), f (lineAfterInsert P.length (lineCount B) j) =
      g (lineAfterInsert P.length 1 j))
    (hz : g P.length = [z])
    (hb : ∀ j < lineCount B,
      f (P.length + j) = if j = e.val then [scaleMean c z] else masslessLineFactor B U l j)
    (hall : PairedF (F ++ factorsWithLines pr ki f 0 (P ++ B ++ Q))) :
    let scalar := scalarTerm z (traceIn d (F ++ factorsWithLines pr ki g (P.length + 2) Q ++
      g (P.length + 1) ++ factorsWithLines pr ki g 0 P))
    openWeight c z * traceIn d (F ++ factorsWithLines pr ki f 0 (P ++ B ++ Q)) =
      scalarNumber d B U e * scalar +
      c * vectorNumber d B U e * (traceIn d (F ++ factorsWithLines pr ki g 0 (withTwoUnits P Q)) -
          scalar) := by
  have hne : B ≠ [] := by
    rintro rfl
    exact Fin.elim0 e
  have hmiss := (matchedLines_eq_erase_iff U e).mp he
  have hfix := (partner_eq_self_iff hu e).mpr ((hmiss e).mpr rfl)
  obtain ⟨hL, hR, hlast⟩ := outer_factors_eq P B Q hne f g hf hg ho
  have hfold := traceIn_block d hd P B Q U hu l hi hn e hmiss hp hc F pr ki
    f g c z hL hR hlast hz hb hall
  obtain ⟨h0, h1⟩ := numbers_of_block d B e U hu hfix l hi hn hp hc
  rw [← h0, ← h1]
  cases z <;> exact hfold

/-- **The trace of one term**: the block gives one number times the trace without a factor at the
new line, and another number times the slashed momentum there. -/
theorem traceIn_chart {S : Finset Photon} {v : PhotonWord} {bp : List PhotonWord} {B : PhotonWord}
    {bq : List PhotonWord} {t : Times} {s : ℕ → ℝ} (h : IsClosedBlock S v bp B bq t s) (d : ℝ)
    (hd : d ∈ dimBand) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (hF : HasClosedIndices F pr ki v)
    (e : Fin (lineCount B)) (U : Finset (Sym2 (Fin (lineCount B))))
    (V K : Finset (Sym2 (Option (Fin (lineCount (withUnit bp.flatten bq.flatten))))))
    (hx : IsChart e U V K) :
    let c := openLineCoeff B t (fun a => s (bp.flatten.length + a)) e
    let S' := S \ photonsOf B
    let r := removeLines bp.flatten.length (lineCount B) s
    (if none ∈ matchedLines V then c else 1) *
        traceIn d (F ++ matchedWordFactors v (chartEdges h.lineCount_eq (e, U, V, K)) pairIndex
          (leadingMean S v t (fun a => s a)) pr ki) =
      scalarNumber d B U e * traceOneUnit S' bp.flatten bq.flatten d t r F pr ki V +
        c * vectorNumber d B U e * (traceTwoUnits S' bp.flatten bq.flatten d t r F pr ki V -
          traceOneUnit S' bp.flatten bq.flatten d t r F pr ki V) := by
  intro c S' r
  obtain ⟨⟨hword, _, hw, _⟩, _⟩ :=
    gaussian_of_block S v h.covered bp B bq h.blocks_eq h.length_ne_one .unit
        (Or.inr ⟨h.loosePoints_eq, rfl⟩) t h.mem_orth s h.nonneg
  subst v
  let P := bp.flatten
  let Q := bq.flatten
  let v := P ++ B ++ Q
  have hcount := count_photon_block h.covered hw
  have hbare : ∀ x ∈ B, ∃ i : Photon, x = .photon i := by
    intro x hx'
    obtain ⟨i, _, he⟩ := (eq_of_loosePoints_nil h.loosePoints_eq).2.2 x hx'
    exact ⟨i, he⟩
  have hF' := (hasClosedIndices_without_block hF h.loosePoints_eq hcount).2
  have hd' : d ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hd.1)
  have hp : P.length ≤ lineCount (withUnit P Q) := by simp [withUnit, lineCount]
  let i := innerLine P.length hp h.lineCount_eq
  let o := outerLine P.length h.lineCount_eq
  have hr := mem_range_innerLine_iff P.length hp h.lineCount_eq
  let j := withOpenLine o (i e) ((hr (i e)).mp ⟨e, rfl⟩)
  let E := U.map i.sym2Map ∪ V.map j.sym2Map
  have hE : IsMatching E := (IsSplitAt.isSaturatedOn ((isSplitAt_map_iff i o hr e U V K).mpr hx)).1
  let nU := fun u => pairIndex (i.sym2Map u)
  let nV := fun u => pairIndex (j.sym2Map u)
  obtain ⟨hiU, hnU⟩ := pairIndex_map_injOn i U E hE (Finset.subset_union_left)
  obtain ⟨hiV, hnV⟩ := pairIndex_map_injOn j V E hE (Finset.subset_union_right)
  let D := (doubledLineEquiv P Q).symm.toEmbedding
  let M := leadingMean S v t (fun a => s a)
  let m := meansTwoUnits S' P Q t r
  let f := factorsOfLine v E pairIndex M
  let g := factorsOfLine (withTwoUnits P Q) (doubleOpenLine P Q V) (liftIndex D.sym2Map nV) m
  let z := matchedFactor V nV (fun a => m (D a)) none
  obtain ⟨hm, _, hopen⟩ := pairings_open_line S v h.covered bp B bq h.blocks_eq h.length_ne_one
      h.loosePoints_eq t h.mem_orth s h.nonneg
  obtain ⟨ho, hz, hb⟩ := factorsOfLine_chart v P B Q hp h.lineCount_eq e U V K hx M m c hm
      (hopen e e.isLt).1
  have hf (a : ℕ) (ha : lineCount v ≤ a) : f a = [] := dite_eq_right (Nat.not_lt.mpr ha)
  have hg (a : ℕ) (ha : lineCount (withTwoUnits P Q) ≤ a) : g a = [] :=
      dite_eq_right (Nat.not_lt.mpr ha)
  have hall := pairedF_matchedWordFactors v E hE pairIndex (pairIndex_injOn hE)
      (fun u _ => six_le_pairIndex u) M pr ki F hF
  obtain ⟨hD, hW, hS⟩ := traces_outside S' P Q t r F pr ki hF' V hx.2.1 nV hiV hnV d c
  rw [← hD, ← hW, ← hS]
  exact traceIn_word d hd' P B Q e U hx.1 hx.2.2.2.1 nU hiU hnU hbare hcount F pr ki
    f g c z hf hg ho hz hb hall

/-! ### The sum over the charts -/

/-- The sum over the charts as an iterated sum. -/
private theorem sum_charts_eq {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α]
    (ok : Finset (Sym2 (Option γ)) → Prop) [DecidablePred ok]
    (f : α × Finset (Sym2 α) × Finset (Sym2 (Option γ)) × Finset (Sym2 (Option γ)) → ℝ) :
    (∑ x ∈ Finset.univ.filter
      (fun x : α × Finset (Sym2 α) × Finset (Sym2 (Option γ)) × Finset (Sym2 (Option γ)) =>
        IsChart x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ ok x.2.2.2), f x) =
      ∑ e, ∑ U ∈ Finset.univ.filter (fun U => IsMatching U ∧ matchedLines U = Finset.univ.erase e),
        ∑ V ∈ Finset.univ.filter IsMatching,
          ∑ K ∈ V.powerset.filter (fun K => none ∉ matchedLines K ∧ ok K), f (e, U, V, K) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hU : IsMatching U ∧ matchedLines U = Finset.univ.erase e
  · rw [ite_eq_left hU, Finset.sum_filter]
    refine Finset.sum_congr rfl fun V _ => ?_
    by_cases hV : IsMatching V
    · rw [ite_eq_left hV, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext K
      constructor
      · intro h
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1.2.2.1, h1.2.2.2.2, h2⟩
      · intro h
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨hU.1, hV, Finset.mem_powerset.mp h1, hU.2, h2⟩, h3⟩
    · rw [ite_eq_right hV]
      exact Finset.sum_eq_zero fun K _ => ite_eq_right fun h => hV h.1.2.1
  · rw [ite_eq_right hU]
    exact Finset.sum_eq_zero fun V _ => Finset.sum_eq_zero fun K _ => ite_eq_right fun h =>
        hU ⟨h.1.1, h.1.2.2.2.1⟩

/-- **A hard block without loose points.** Let `q` be the momentum of the two lines next to it. The
block gives `b - a slash(q) = (b - a) + a (1 - slash(q))`: a unit point, or a line of length zero
between two unit points, which has the sign `-1`. -/
theorem limitIntegrand_block_of_closed (S : Finset Photon) (v : PhotonWord) (hv : IsClosedCovered v)
    (bp : List PhotonWord) (B : PhotonWord) (bq : List PhotonWord)
    (hb : hardBlocks S v = bp ++ B :: bq) (hB : B.length ≠ 1) (hl : loosePoints S B = []) (d : ℝ)
    (hd : d ∈ dimBand) (t : Times) (ht : t ∈ orth Photon) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (hF : HasClosedIndices F pr ki v) (s : ℕ → ℝ) (hs : ∀ e, 0 ≤ s e) :
    let p := bp.flatten.length
    let h := fun e => s (p + e)
    let r := removeLines p (lineCount B) s
    limitIntegrand S v d t F pr ki (fun e => s e) =
      (scalarCoeffSum d t B h - vectorCoeffSum d t B h) *
          limitIntegrand (S \ photonsOf B) (bp.flatten ++ [.unit] ++ bq.flatten) d t F pr ki
            (fun e => r e) -
        vectorCoeffSum d t B h *
          limitIntegrand (S \ photonsOf B) (bp.flatten ++ [.unit, .unit] ++ bq.flatten) d t F pr ki
            (fun e => insertZeroLine p r e) := by
  intro p h r
  obtain ⟨⟨hword, hN, hw, hblk, _⟩, _⟩ :=
      gaussian_of_block S v hv bp B bq hb hB .unit (Or.inr ⟨hl, rfl⟩) t ht s hs
  have hcount : ∀ i, B.count (.photon i) = 0 ∨ B.count (.photon i) = 2 :=
      count_photon_block (hword ▸ hv) hw
  have hbare : ∀ x ∈ B, ∃ i : Photon, x = .photon i := fun x hx =>
    ((eq_of_loosePoints_nil hl).2.2 x hx).imp fun _ h => h.2
  have hc : IsClosedBlock S v bp B bq t s := ⟨hv, hb, hB, hl, ht, hs, hN⟩
  have hF' : HasClosedIndices F pr ki (withUnit bp.flatten bq.flatten) :=
      (hasClosedIndices_without_block (S := S) (hword ▸ hF) hl hcount).1
  obtain ⟨hB0, hA0⟩ := block_sums B hbare hcount d t h
  have h2 := outerSum_traceOneUnit (S \ photonsOf B) bp bq d t F pr ki hF' r
  have h3 := outerSum_traceTwoUnits (S \ photonsOf B) bp bq hblk d t F pr ki r
  have hpre : limitPrefactor S v t d (fun a => s a) =
      (timeProduct t B * (-1 : ℝ) ^ lineCount B * (gram B t (fun a => h a)).det ^ (-d / 2)) *
        limitPrefactor (S \ photonsOf B) (withUnit bp.flatten bq.flatten) t d (fun a => r a) :=
    prefactor_without_block S v hv bp B bq hb hB hl d t ht s hs
  have hsum := sum_matchings_eq_sum_charts S v hv bp B bq hb hB hl t ht s hs
    (limitEdgeTerm S v d t (fun a => s a) F pr ki) (fun E H a b hab h0 => by
      have h1 : innerPairing S v t (fun e => s e) a b / 2 = 0 := by rw [h0, zero_div]
      unfold limitEdgeTerm
      rw [Finset.prod_eq_zero hab h1, zero_mul, zero_mul]) hN
  have hlim : limitIntegrand S v d t F pr ki (fun e => s e) =
      limitPrefactor S v t d (fun a => s a) *
        ∑ E ∈ Finset.univ.filter IsMatching,
          ∑ H ∈ E.powerset.filter (fun H => H.card + hardPhotonCount S v = hardLineCount S v),
            limitEdgeTerm S v d t (fun a => s a) F pr ki E H :=
    limitIntegrand_eq_sum_matchings S v d t F pr ki _
  let P := bp.flatten
  let Q := bq.flatten
  let S' := S \ photonsOf B
  let c := openLineCoeff B t (fun a => h a)
  let E₁ (x : Chart B P Q) := chartEdges hc.lineCount_eq x
  let H₁ (x : Chart B P Q) := chartHardEdges hc.lineCount_eq x
  let W (V K : Finset (Sym2 (Option (Fin (lineCount (withUnit P Q)))))) :=
    matchingWeight S' (withTwoUnits P Q) t (lengthsTwoUnits P Q r) (doubleOpenLine P Q V)
      (doubleOpenLine P Q K)
  have hterm (e : Fin (lineCount B)) (U : Finset (Sym2 (Fin (lineCount B))))
      (V K : Finset (Sym2 (Option (Fin (lineCount (withUnit P Q))))))
      (hx : IsChart e U V K) :
      limitEdgeTerm S v d t (fun a => s a) F pr ki (E₁ (e, U, V, K)) (H₁ (e, U, V, K)) =
        blockWeight B t (fun a => h a) U * scalarNumber d B U e *
            (W V K * traceOneUnit S' P Q d t r F pr ki V) +
          blockWeight B t (fun a => h a) U * (c e * vectorNumber d B U e) *
            (W V K * traceTwoUnits S' P Q d t r F pr ki V -
              W V K * traceOneUnit S' P Q d t r F pr ki V) := by
    have hw' := matchingWeight_chart hc e U V K hx
    have ht' := traceIn_chart hc d hd F pr ki hF e U V K hx
    change matchingWeight S v t (fun a => s a) (E₁ (e, U, V, K)) (H₁ (e, U, V, K)) *
      traceIn d (F ++ matchedWordFactors v (E₁ (e, U, V, K)) pairIndex
        (leadingMean S v t (fun a => s a)) pr ki) = _
    rw [hw', mul_assoc]
    refine (congrArg _ ht').trans ?_
    ring
  have hall : (∑ E ∈ Finset.univ.filter IsMatching,
      ∑ H ∈ E.powerset.filter (fun H => H.card + hardPhotonCount S v = hardLineCount S v),
        limitEdgeTerm S v d t (fun a => s a) F pr ki E H) =
      (∑ e, ∑ U ∈ Finset.univ.filter (fun U => IsMatching U ∧ matchedLines U = Finset.univ.erase e),
        blockWeight B t (fun a => h a) U * scalarNumber d B U e) *
          outerSum S' P Q t r (traceOneUnit S' P Q d t r F pr ki) +
      (∑ e, ∑ U ∈ Finset.univ.filter (fun U => IsMatching U ∧ matchedLines U = Finset.univ.erase e),
        blockWeight B t (fun a => h a) U * (c e * vectorNumber d B U e)) *
          (outerSum S' P Q t r (traceTwoUnits S' P Q d t r F pr ki) -
            outerSum S' P Q t r (traceOneUnit S' P Q d t r F pr ki)) := by
    refine hsum.trans ?_
    refine Eq.trans ?_ ((sum_charts_eq (α := Fin (lineCount B))
      (γ := Fin (lineCount (withUnit P Q)))
      (fun K => K.card + hardPhotonCount S' (withUnit P Q) = hardLineCount S' (withUnit P Q))
      (fun x => limitEdgeTerm S v d t (fun a => s a) F pr ki (E₁ x) (H₁ x))).trans ?_)
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      constructor <;> intro h <;> exact Finset.mem_filter.mpr (Finset.mem_filter.mp h)
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U hU => ?_
    unfold outerSum
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun K hK => ?_
    obtain ⟨hK1, hK2, _⟩ := Finset.mem_filter.mp hK
    obtain ⟨hU1, hU2⟩ := (Finset.mem_filter.mp hU).2
    exact hterm e U V K ⟨hU1, (Finset.mem_filter.mp hV).2, Finset.mem_powerset.mp hK1, hU2, hK2⟩
  rw [hlim, hall, hpre, ← hB0, ← hA0]
  change _ = (_ - _) * limitIntegrand S' (withUnit P Q) d t F pr ki (fun a => r a) -
      _ * limitIntegrand S' (withTwoUnits P Q) d t F pr ki (fun a => insertZeroLine P.length r a)
  rw [← h2, ← neg_eq_iff_eq_neg.mpr h3]
  ring

end

end QED.FourLoop.GroupV.Word.Matching

end
