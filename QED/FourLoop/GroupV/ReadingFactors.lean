/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordRename
public import QED.FourLoop.GroupV.WordInsertions
public import QED.FourLoop.GroupV.LoopTrace
public import QED.DimReg.FormalTraceInner

/-!
# The factors of a reading and their words

The renormalized reading of a set is a polynomial in self-energies and vertices. Here such a factor
(`ReadingFactor`) is written as a sum over a list of words with unit points and a transfer point.

* `applyReading` describes what is read off a word as a combination of traces with outer factors;
  `readings_eq` says that these are the four readings of a word.
* `ReadingFactor.words` is the list of the words of a factor; `ReadingFactor.val_eq_weightedSum`:
  the factor is the sum of the readings of its words.
* `ReadingFactor.isReadable_of_mem_words`: these words have both ends of each photon, a photon over
  each line, and the vertices that the reading needs.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.DilVal
open QED.DimReg.F3cJet (insPow)
open QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The Pauli projection at transfer zero, its first order in the transfer, the charge, the
eigenvalue of a self-energy. -/
inductive ReadingKind
  | rest
  | transfer
  | charge
  | mass
  deriving DecidableEq

/-- The reading as a combination of the values `f F pr ki`, without the factor `ReadingKind.unit`.
The
coefficients are polynomials in `d`. -/
def applyReading {X : Type} [AddCommGroup X] [Module ℝ X] (d : ℝ) (f : List (Factor ℝ) → Letter ℝ →
    Letter ℝ → X) : ReadingKind → X
  | .rest =>
    let g := fun a : Letter ℝ => (1/2 : ℝ) •
      (f [restFactor, externalFactor, .site a, .site a] (.idx 0) a - f [restFactor, .site a,
          externalFactor, .site a] (.idx 0) a -
        f [.site a, externalFactor, .site a, restFactor] (.idx 0) a + f [.site a, .site a,
            externalFactor, restFactor] (.idx 0) a)
    g (.idx 1) + g (.vec 1) + ((d - 1) ^ 2) • f [restFactor, externalFactor,
        restFactor] (.idx 0) (.idx 1)
  | .transfer =>
    let g := fun a : Letter ℝ => f [restFactor, .site a, externalFactor, restFactor] (.idx 0) a -
        f [restFactor, externalFactor, .site a, restFactor] (.idx 0) a
    g (.idx 1) + g (.vec 1)
  | .charge => -f [restFactor] (.vec 1) (.idx 1)
  | .mass => f [restFactor] (.idx 0) (.idx 1)

/-- The factor in front of a reading. -/
def ReadingKind.unit (d : ℝ) : ReadingKind → ℝ
  | .rest | .transfer => (8 * (d - 1) * (d - 2))⁻¹
  | .charge | .mass => 1/4

/-- The number of external vertices that belong to a reading. -/
def ReadingKind.externals : ReadingKind → ℕ
  | .mass => 0
  | _ => 1

/-- The number of transfer points that belong to a reading. -/
def ReadingKind.transfers : ReadingKind → ℕ
  | .transfer => 1
  | _ => 0

/-- The value of the reading `k` of the word `v`, without `ReadingKind.unit`. -/
def readingValue {n : ℕ} (v : List (Point n)) (k : ReadingKind) (d : ℝ) (t : Fin n → ℝ) : ℝ :=
    applyReading d (wordIntegral v d t 1) k

/-- The same as a polynomial in the variables of a host, without the sign of the word. -/
def readingPoly {L K : ℕ} (D : Fin (L + 1) → Fin (L + 1) → MvPolynomial (Fin K) ℝ) (v :
    List (Point L)) (k : ReadingKind) (d : ℝ) :
    MvPolynomial (Fin K) ℝ := applyReading d (loopTrace D d v) k

/-- The word is one for the reading `k`: photons with both ends or none, every line under a photon,
external vertex and transfer point. -/
structure IsReadable {n : ℕ} (k : ReadingKind) (v : List (Point n)) : Prop where
  ends : ∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2
  covered : ∀ e < lineCount v, (photonsOver v e).Nonempty
  external : v.count .external = k.externals
  transfer : v.count .transfer = k.transfers

/-- The outer factors and the letters of the external vertex and of the transfer point that occur in
a reading. -/
def readingFrames : ReadingKind → List (List (Factor ℝ) × Letter ℝ × Letter ℝ)
  | .rest => ([.idx 1, .vec 1] : List (Letter ℝ)).flatMap (fun a =>
      [([restFactor, externalFactor, .site a, .site a], .idx 0, a), ([restFactor, .site a,
          externalFactor, .site a], .idx 0, a),
        ([.site a, externalFactor, .site a, restFactor], .idx 0, a), ([.site a, .site a,
            externalFactor, restFactor], .idx 0, a)]) ++ [([restFactor, externalFactor, restFactor],
                .idx 0, .idx 1)]
  | .transfer => ([.idx 1, .vec 1] : List (Letter ℝ)).flatMap fun a =>
      [([restFactor, .site a, externalFactor, restFactor], .idx 0, a), ([restFactor, externalFactor,
          .site a, restFactor], .idx 0, a)]
  | .charge => [([restFactor], .vec 1, .idx 1)]
  | .mass => [([restFactor], .idx 0, .idx 1)]

/-! ### 2. The factors of the reading -/

/-- **A factor of the reading** of a set: a self-energy `W.selfEnergy d t w j` or a vertex
`W.vertex mag d t w p j k`. -/
inductive ReadingFactor
  | mass (w : List Photon) (j : ℕ)
  | vertex (mag : Bool) (w : List Photon) (p j k : ℕ)
  deriving DecidableEq

/-- The value of a factor for given values of the words. -/
def ReadingFactor.val (W : WordValues) (d : ℝ) (t : Times) : ReadingFactor → ℂ
  | .mass w j => W.selfEnergy d t w j
  | .vertex mag w p j k => W.vertex mag d t w p j k

/-- The word of a factor. -/
def ReadingFactor.word : ReadingFactor → List Photon
  | .mass w _ => w
  | .vertex _ w _ _ _ => w

/-- New names of the photons. -/
def ReadingFactor.rename (f : Photon → Photon) : ReadingFactor → ReadingFactor
  | .mass w j => .mass (w.map f) j
  | .vertex mag w p j k => .vertex mag (w.map f) p j k

/-- The word read backwards. -/
def ReadingFactor.mirror : ReadingFactor → ReadingFactor
  | .mass w j => .mass w.reverse j
  | .vertex mag w p j k => .vertex mag w.reverse (w.length - p) k j

/-- The factor in front of the reading. -/
def ReadingFactor.unit (d : ℝ) : ReadingFactor → ℝ
  | .vertex true _ _ _ _ => (8 * (d - 1) * (d - 2))⁻¹
  | _ => 1/4

/-- The part of `unit` that does not depend on `d`. -/
def ReadingFactor.ratUnit : ReadingFactor → ℚ
  | .vertex true _ _ _ _ => 1
  | _ => 1/4

/-- Whether the factor is a vertex with the Pauli reading. -/
def ReadingFactor.isPauli : ReadingFactor → Bool
  | .vertex true _ _ _ _ => true
  | _ => false

/-- An irreducible word, an interior place of the external vertex, not more than four unit points on
each side. -/
def ReadingFactor.IsProper : ReadingFactor → Prop
  | .mass w j => IsIrreducibleWord w.toFinset w ∧ j ≤ 4
  | .vertex _ w p j k => IsIrreducibleWord w.toFinset w ∧ 0 < p ∧ p < w.length ∧ j ≤ 4 ∧ k ≤ 4

/-- All ways to put `n` unit points behind the letters; not behind the last one if `last`. -/
def unitWords (last : Bool) : List (Option Photon) → ℕ → List (List (Point 4))
  | [], n => if n = 0 then [[]] else []
  | x :: xs, n =>
    if last && xs.isEmpty then (if n = 0 then [[Point.ofMark x]] else [])
    else (List.range (n + 1)).flatMap fun m =>
      (unitWords last xs (n - m)).map fun u => (Point.ofMark x :: List.replicate m .unit) ++ u

/-- The words of `Reference.massOrders` as a list. -/
def insertedWords (v : List (Option Photon)) (p j k : ℕ) : List (List (Point 4)) :=
  if p < v.length then (unitWords false (v.take p) j).flatMap fun a =>
      (unitWords true (v.drop p) k).map fun b => a ++ b
  else if k = 0 then unitWords true v j else []

/-- One word of a factor: its coefficient, what is read off it, and its points. -/
abbrev WeightedWord := ℚ × ReadingKind × List (Point 4)

/-- The words with a transfer point: `-1/2` before the external vertex, `1/2` behind it. -/
def transferWords (v : List (Point 4)) : List WeightedWord :=
    (List.range (lineCount v)).map fun g =>
  (if Point.external ∈ v.take (g + 1) then 1/2 else -1/2, .transfer, v.insertIdx (g + 1) .transfer)

/-- **The words of a factor.** -/
def ReadingFactor.words : ReadingFactor → List WeightedWord
  | .mass w j => (insertedWords (markedWord w none) (markedWord w none).length j 0).map fun v => (1,
      .mass, v)
  | .vertex false w p j k => (insertedWords (markedWord w (some p)) p j k).map fun v => (1, .charge,
      v)
  | .vertex true w p j k => (insertedWords (markedWord w (some p)) p j k).flatMap fun v => (1,
      .rest, v) :: transferWords v

/-- The weighted sum of the readings of a list of words. -/
def weightedSum (l : List WeightedWord) (d : ℝ) (t : Times) : ℝ := (l.map fun x => (x.1 : ℝ) *
    readingValue x.2.2 x.2.1 d t).sum

/-- The four readings of a word are combinations of its integrals. -/
theorem readings_eq {n : ℕ} (v : List (Point n)) (d : ℝ) (t : Fin n → ℝ) :
    pauliRest v d t = readingValue v .rest d t ∧ pauliTransfer v d t =
        readingValue v .transfer d t ∧
      chargeReading v d t = 1 / 4 * readingValue v .charge d t ∧ massReading v d t 1 = 1 / 4 *
          readingValue v .mass d t := by
  simp only [pauliRest, pauliTransfer, spatialSum, chargeReading, massReading, readingValue,
      applyReading, smul_eq_mul]
  constructor
  · ring
  constructor
  · trivial
  constructor <;> ring

/-- Whether a point carries the photon index `q`. -/
private def hasPhotonIndex {n : ℕ} (q : ℕ) : Point n → Bool
  | .photon i => decide (2 + i.val = q)
  | _ => false

/-- Site counts split into probe, transfer and photon contributions. -/
private theorem count_sites {n : ℕ} (v : List (Point n)) (pr ki : Letter ℝ) (q : ℕ) :
    countF q (v.flatMap (pointFactors pr ki)) =
      v.count .external * countF q [.site pr] + v.count .transfer * countF q [.site ki] +
        v.countP (hasPhotonIndex q) := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, countF_append, ih]
    cases x <;> simp [pointFactors, hasPhotonIndex, List.countP_cons, Nat.add_mul] <;> omega

/-- A photon name occurs exactly as often as its endpoint. -/
private theorem countP_hasPhotonIndex {n : ℕ} (v : List (Point n)) (i : Fin n) :
    v.countP (hasPhotonIndex (2 + i.val)) = v.count (.photon i) := by
  rw [List.count_eq_countP]
  apply List.countP_congr
  intro x _
  cases x <;> simp [hasPhotonIndex, Fin.ext_iff]

/-- No photon name lies outside the interval starting at 2 with length `n`. -/
private theorem countP_hasPhotonIndex_eq_zero {n : ℕ} (v : List (Point n)) (q : ℕ)
    (h : q < 2 ∨ 2 + n ≤ q) : v.countP (hasPhotonIndex q) = 0 := by
  apply List.countP_eq_zero.mpr
  intro x _
  cases x with
  | photon i =>
    have hi := i.isLt
    have hne : 2 + i.val ≠ q := by omega
    simp [hasPhotonIndex, hne]
  | external | unit | transfer => simp [hasPhotonIndex]

/-- Every frame pairs its reserved indices once the probe and transfer sites are counted. -/
private theorem frame_counts (k : ReadingKind) {x : List (Factor ℝ) × Letter ℝ × Letter ℝ}
    (hx : x ∈ readingFrames k) (q : ℕ) :
    let c := countF q x.1 + k.externals * countF q [.site x.2.1] +
      k.transfers * countF q [.site x.2.2]
    (c = 0 ∨ c = 2) ∧ (2 ≤ q → countF q (x.1 ++ [.site x.2.1, .site x.2.2]) = 0) := by
  cases k <;>
    simp only [readingFrames, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hx
  case' rest =>
    rcases hx with ⟨a, ha, hf⟩ | rfl
    rcases ha with rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl
  case' transfer =>
    obtain ⟨a, ha, hf⟩ := hx
    rcases ha with rfl | rfl <;> rcases hf with rfl | rfl
  case' charge => subst x
  case' mass => subst x
  all_goals
    rcases q with _ | q
    · simp [ReadingKind.externals, ReadingKind.transfers, restFactor, externalFactor]
    · cases q <;> simp [ReadingKind.externals, ReadingKind.transfers, restFactor, externalFactor]

/-- **In a readable word every index of the traces occurs in pairs**, and the outer factors use only
the names `0` and `1`. -/
theorem hasPairedIndices_of_mem_readingFrames {n : ℕ} (k : ReadingKind) (v : List (Point n)) (hv :
    IsReadable k v)
    (x : List (Factor ℝ) × Letter ℝ × Letter ℝ) (hx : x ∈ readingFrames k) :
    HasPairedIndices v x.1 x.2.1 x.2.2 ∧
      ∀ q, countF q (x.1 ++ [.site x.2.1, .site x.2.2]) ≠ 0 → q < 2 := by
  have sideCount_sdiff_add (q : ℕ) :
      countF q (x.1 ++ v.flatMap (pointFactors x.2.1 x.2.2)) =
        countF q x.1 + k.externals * countF q [.site x.2.1] +
          k.transfers * countF q [.site x.2.2] + v.countP (hasPhotonIndex q) := by
    rw [countF_append, count_sites, hv.external, hv.transfer]
    omega
  constructor
  · refine ⟨hv.ends, fun q => ?_⟩
    rw [sideCount_sdiff_add]
    by_cases hq : q < 2
    · rw [countP_hasPhotonIndex_eq_zero _ _ (Or.inl hq), Nat.add_zero]
      rcases (frame_counts k hx q).1 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, by omega⟩
    · have hframe := (frame_counts k hx q).2 (by omega)
      have hsum : countF q (x.1 ++ [.site x.2.1, .site x.2.2]) =
          countF q x.1 + countF q [.site x.2.1] + countF q [.site x.2.2] := by
        simp only [countF, List.countP_append, List.countP_cons, List.countP_nil]
        omega
      rw [hsum] at hframe
      have h1 : countF q x.1 = 0 := by omega
      have h2 : countF q [.site x.2.1] = 0 := by omega
      have h3 : countF q [.site x.2.2] = 0 := by omega
      simp only [h1, h2, h3, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      by_cases hlt : q < 2 + n
      · let i : Fin n := ⟨q - 2, by omega⟩
        have hi : q = 2 + i.val := by dsimp [i]; omega
        rw [hi, countP_hasPhotonIndex]
        exact (hv.ends i).imp id (fun h => ⟨h, hi ▸ hlt⟩)
      · exact Or.inl (countP_hasPhotonIndex_eq_zero _ _ (Or.inr (by omega)))
  · intro q hq
    by_contra! hn
    exact hq ((frame_counts k hx q).2 hn)

/-- A reading depends only on the values at its frames, and it commutes with linear maps. -/
theorem map_applyReading {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (φ : X →ₗ[ℝ] Y) (d : ℝ) (k : ReadingKind) (f : List (Factor ℝ) → Letter ℝ → Letter ℝ → X)
    (g : List (Factor ℝ) → Letter ℝ → Letter ℝ → Y)
    (h : ∀ x ∈ readingFrames k, φ (f x.1 x.2.1 x.2.2) = g x.1 x.2.1 x.2.2) :
    φ (applyReading d f k) = applyReading d g k := by
  have atFrame F pr ki (hx : (F, pr, ki) ∈ readingFrames k) :
      φ (f F pr ki) = g F pr ki := h _ hx
  cases k <;> simp only [applyReading, map_add, map_sub, map_smul, map_neg] <;>
    (repeat' first
      | apply congrArg₂ (· + ·)
      | apply congrArg₂ (· - ·)
      | apply congrArg (_ • ·)
      | apply congrArg Neg.neg
      | exact atFrame _ _ _ (by simp [readingFrames]))

/-- Fold a flat map by summing the values in each block. -/
private theorem sum_flatMap_words {α β : Type*} (xs : List α) (g : α → List β) (f : β → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  simp [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]

/-- List and finset ranges enumerate the same sum of values. -/
private theorem sum_list_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- A budget of at most four bounds the head choice in `Fin 5`. -/
private theorem sum_bounded_heads (j : ℕ) (hj : j ≤ 4) (f : ℕ → ℝ) :
    (∑ m : Fin 5, if m.val ≤ j then f m.val else 0) = ((List.range (j + 1)).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if m ≤ j then f m else 0), ← Finset.sum_filter,
    sum_list_range]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- A sum over assignments to a nonempty word splits off the first value. -/
private theorem sum_cons_assignments {n : ℕ} (f : (Fin (n + 1) → Fin 5) → ℝ) :
    (∑ a, f a) = ∑ m : Fin 5, ∑ a : Fin n → Fin 5, f (Fin.cons m a) := by
  calc
    _ = ∑ p : Fin 5 × (Fin n → Fin 5), f (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Fin 5) _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

/-- The head of a spread is the first point followed by its allocated units. -/
private theorem insertUnits_cons (x : Option Photon) (xs : List (Option Photon)) (a :
    Fin (xs.length + 1) → Fin 5) :
    insertUnits (x :: xs) a =
      (Point.ofMark x :: List.replicate (a 0).val .unit) ++ insertUnits xs (Fin.tail a) := by
  simp [insertUnits, List.ofFn_succ, Fin.tail]

/-- The final letter of an allocation has no units after it. -/
private def LastZero {n : ℕ} (a : Fin n → Fin 5) : Prop :=
  ∀ i, i.val + 1 = n → a i = 0

/-- For a nonempty tail the restriction on the final letter depends only on that tail. -/
private theorem lastZero_tail {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → Fin 5) :
    LastZero a ↔ LastZero (Fin.tail a) := by
  unfold LastZero
  rw [Fin.forall_fin_succ]
  have hn0 : n ≠ 0 := by omega
  simp [Fin.tail, hn0]

/-- The head uses part of the budget and leaves the remainder for the tail. -/
private theorem sum_head_budget (x : Option Photon) (xs : List (Option Photon)) (j : ℕ) (hj : j ≤ 4)
    (ok : (Fin xs.length → Fin 5) → Prop) [DecidablePred ok]
    (total : (Fin xs.length → Fin 5) → ℕ)
    (f : List (Point 4) → ℝ) :
    (∑ a : Fin (x :: xs).length → Fin 5,
      if ok (Fin.tail a) ∧ (a 0).val + total (Fin.tail a) =
          j then f (insertUnits (x :: xs) a) else 0) =
    ((List.range (j + 1)).map fun m => ∑ a : Fin xs.length → Fin 5,
      if ok a ∧ total a = j - m then
        f ((Point.ofMark x :: List.replicate m .unit) ++ insertUnits xs a) else 0).sum := by
  refine (sum_cons_assignments (n := xs.length) (fun a =>
    if ok (Fin.tail a) ∧ (a 0).val + total (Fin.tail a) = j then
      f (insertUnits (x :: xs) a) else 0)).trans ?_
  rw [← sum_bounded_heads j hj]
  apply Finset.sum_congr rfl
  intro m _
  simp only [insertUnits_cons, Fin.cons_zero, Fin.tail_cons]
  by_cases hm : m.val ≤ j
  · rw [ite_eq_left hm]
    apply Finset.sum_congr rfl
    intro a _
    have h : (m.val + total a = j) ↔ total a = j - m.val := by omega
    simp only [h]
  · rw [ite_eq_right hm]
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (fun h => hm (by have := h.2; omega))

/-- Enumerating units exhausts the assignments with the given total and last-letter restriction. -/
private theorem sum_unitWords (last : Bool) (v : List (Option Photon)) (j : ℕ) (hj : j ≤ 4)
    (f : List (Point 4) → ℝ) :
    (∑ a : Fin v.length → Fin 5,
      if (last = true → LastZero a) ∧ (∑ i, (a i).val) = j then f (insertUnits v a) else 0) =
    ((unitWords last v j).map f).sum := by
  induction v generalizing j f with
  | nil =>
    by_cases h : j = 0 <;> simp [unitWords, insertUnits, LastZero, h, eq_comm]
  | cons x xs ih =>
    by_cases hlast : (last && xs.isEmpty) = true
    · obtain ⟨rfl, rfl⟩ : last = true ∧ xs = [] := by simpa using hlast
      refine (sum_cons_assignments (n := 0) (fun a =>
        if (true = true → LastZero a) ∧ (∑ i, (a i).val) =
            j then f (insertUnits [x] a) else 0)).trans ?_
      rw [Finset.sum_eq_single (0 : Fin 5)]
      · by_cases hj0 : j = 0 <;>
          simp [LastZero, Fin.forall_fin_succ, insertUnits, unitWords,
            hj0, eq_comm]
      · intro m _ hm
        simp [LastZero, Fin.forall_fin_succ, hm]
      · simp
    · have htail (a : Fin (x :: xs).length → Fin 5) :
          (last = true → LastZero a) ↔ (last = true → LastZero (Fin.tail a)) := by
        cases last with
        | false => simp
        | true =>
          have h : xs ≠ [] := by simpa using hlast
          simpa using lastZero_tail (List.length_pos_iff.mpr h) a
      calc
        _ = (∑ a : Fin (x :: xs).length → Fin 5,
            if (last = true → LastZero (Fin.tail a)) ∧
                (a 0).val + (∑ i, (Fin.tail a i).val) =
                    j then f (insertUnits (x :: xs) a) else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          have hsum : (∑ i, (a i).val) = (a 0).val + ∑ i, (Fin.tail a i).val :=
            Fin.sum_univ_succ _
          simp only [htail a, hsum]
        _ = _ := by
          refine (sum_head_budget x xs j hj (fun a => last = true → LastZero a)
            (fun a => ∑ i, (a i).val) f).trans ?_
          rw [unitWords, ite_eq_right hlast, sum_flatMap_words]
          congr 1
          apply List.map_congr_left
          intro m _
          simpa only [List.map_map, Function.comp_def] using
            ih (j - m) (by omega) (fun u => f ((Point.ofMark x :: List.replicate m .unit) ++ u))

/-- At an interior cut the first letter belongs to the left part of the allocation. -/
private theorem insertedWords_cons_succ (x : Option Photon) (xs : List (Option Photon)) (p j k : ℕ)
    (hpt : p < xs.length) :
    insertedWords (x :: xs) (p + 1) j k = (List.range (j + 1)).flatMap fun m =>
      (insertedWords xs p (j - m) k).map fun v => (Point.ofMark x :: List.replicate m .unit) ++ v :=
          by
  simp [insertedWords, hpt, unitWords, List.flatMap_assoc, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, List.append_assoc]

/-- With a nonempty right part, the two budgets give the enumerated list of spreads. -/
private theorem sum_insertedWords_of_lt (v : List (Option Photon)) (p j k : ℕ) (hpt : p < v.length)
    (hj : j ≤ 4) (hk : k ≤ 4) (f : List (Point 4) → ℝ) :
    ∑ a ∈ Reference.massOrders v p j k, f (insertUnits v a) = ((insertedWords v p j k).map f).sum :=
        by
  induction p generalizing v j f with
  | zero =>
    by_cases hj0 : j = 0
    · subst j
      simpa [insertedWords, hpt, unitWords, Reference.massOrders, Finset.sum_filter, LastZero]
        using sum_unitWords true v k hk f
    · simp [insertedWords, hpt, unitWords, Reference.massOrders, hj0, Ne.symm hj0]
  | succ p ih =>
    cases v with
    | nil => simp at hpt
    | cons x xs =>
      have hp' : p < xs.length := by simpa using hpt
      have hlen : 0 < xs.length := by omega
      let ok (a : Fin xs.length → Fin 5) : Prop :=
        LastZero a ∧ (∑ i, if p ≤ i.val then (a i).val else 0) = k
      let total (a : Fin xs.length → Fin 5) : ℕ :=
        ∑ i, if i.val < p then (a i).val else 0
      have hcondition (a : Fin (x :: xs).length → Fin 5) :
          (LastZero a ∧
            (∑ i, if i.val < p + 1 then (a i).val else 0) = j ∧
            (∑ i, if p + 1 ≤ i.val then (a i).val else 0) = k) ↔
          (ok (Fin.tail a) ∧ (a 0).val + total (Fin.tail a) = j) := by
        have hleft : (∑ i, if i.val < p + 1 then (a i).val else 0) =
            (a 0).val + total (Fin.tail a) := by
          simpa [total, Fin.tail] using
            (Fin.sum_univ_succ (fun i : Fin (xs.length + 1) => if i.val < p +
                1 then (a i).val else 0))
        have hright : (∑ i, if p + 1 ≤ i.val then (a i).val else 0) =
            ∑ i, if p ≤ i.val then (Fin.tail a i).val else 0 := by
          simpa [Fin.tail] using
            (Fin.sum_univ_succ (fun i : Fin (xs.length + 1) => if p + 1 ≤
                i.val then (a i).val else 0))
        rw [lastZero_tail hlen a, hleft, hright]
        simp [ok, and_assoc, and_comm]
      calc
        _ = (∑ a : Fin (x :: xs).length → Fin 5,
            if ok (Fin.tail a) ∧ (a 0).val + total (Fin.tail a) = j then
              f (insertUnits (x :: xs) a) else 0) := by
          simp only [Reference.massOrders, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro a _
          have hc := hcondition a
          simp only [LastZero] at hc
          simp only [hc]
        _ = _ := by
          refine (sum_head_budget x xs j hj ok total f).trans ?_
          rw [insertedWords_cons_succ x xs p j k hp', sum_flatMap_words]
          congr 1
          apply List.map_congr_left
          intro m _
          simp only [List.map_map, Function.comp_def]
          have hm := ih xs (j - m) hp' (by omega) (fun v =>
              f ((Point.ofMark x :: List.replicate m .unit) ++ v))
          simp only [Reference.massOrders, Finset.sum_filter] at hm
          refine Eq.trans ?_ hm
          apply Finset.sum_congr rfl
          intro a _
          simp [ok, total, LastZero, and_assoc, and_left_comm, and_comm]

/-- **The list of the words is the sum over the orders of the mass insertions.** -/
theorem sum_massOrders_eq_sum_insertedWords (v : List (Option Photon)) (p j k : ℕ) (_ :
    v ≠ []) (hj : j ≤ 4)
    (hk : k ≤ 4) (f : List (Point 4) → ℝ) :
    ∑ a ∈ Reference.massOrders v p j k, f (insertUnits v a) = ((insertedWords v p j k).map f).sum :=
        by
  by_cases hpt : p < v.length
  · exact sum_insertedWords_of_lt v p j k hpt hj hk f
  · have hl (i : Fin v.length) : i.val < p := by have := i.isLt; omega
    have hr (i : Fin v.length) : ¬p ≤ i.val := Nat.not_le_of_lt (hl i)
    by_cases hk0 : k = 0
    · subst k
      simpa [Reference.massOrders, Finset.sum_filter, insertedWords, hpt, hl, hr, LastZero]
        using sum_unitWords true v j hj f
    · simp [Reference.massOrders, insertedWords, hpt, hl, hr, hk0, Ne.symm hk0]

/-- A proper word is nonempty, and marking it leaves at least one letter. -/
private theorem marked_proper_nonempty {w : List Photon} (hw : IsIrreducibleWord w.toFinset w) (p :
    Option ℕ) :
    markedWord w p ≠ [] := by
  have hw' : w ≠ [] := by
    rintro rfl
    simpa using hw.1
  cases p <;> simp [markedWord, hw']

/-- A list of unit-coefficient cuts sums the indicated reading of each word. -/
private theorem weightedSum_single (l : List (List (Point 4))) (k : ReadingKind) (d : ℝ) (t :
    Times) :
    weightedSum (l.map fun v => (1, k, v)) d t = (l.map fun v => readingValue v k d t).sum := by
  simp [weightedSum, List.map_map, Function.comp_def]

/-- The Pauli reading includes the rest cut followed by the signed cuts at the transfer gaps. -/
private theorem pauliReading_eq_weightedSum (v : List (Point 4)) (d : ℝ) (t : Times) :
    pauliReading v d t = (8 * (d - 1) * (d - 2))⁻¹ * weightedSum ((1, .rest,
        v) :: transferWords v) d t := by
  rw [pauliReading, div_eq_inv_mul, (readings_eq v d t).1]
  congr 1
  simp only [weightedSum, transferWords, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def,
    Rat.cast_one, one_mul]
  congr 1
  rw [sum_list_range]
  apply Finset.sum_congr rfl
  intro g _
  rw [(readings_eq (v.insertIdx (g + 1) .transfer) d t).2.1]
  by_cases hg : Point.external ∈ v.take (g + 1) <;> norm_num [hg]

/-- **A factor of the reading is the sum over its words.** -/
theorem ReadingFactor.val_eq_weightedSum (q : ReadingFactor) (hq : q.IsProper) (d : ℝ) (t : Times) :
    q.val wickWords d t =
      (((∏ i ∈ q.word.toFinset, t i) * (q.unit d * weightedSum q.words d t) : ℝ) : ℂ) := by
  cases q with
  | mass w j =>
    obtain ⟨hw, hj⟩ := hq
    simp only [ReadingFactor.val, WordValues.selfEnergy, wickWords, ReadingFactor.word,
        ReadingFactor.unit, ReadingFactor.words]
    apply congrArg (fun r : ℝ => (((∏ i ∈ w.toFinset, t i) * r : ℝ) : ℂ))
    rw [sum_massOrders_eq_sum_insertedWords (markedWord w none) (markedWord w none).length j 0
        (marked_proper_nonempty hw none) hj
      (by decide) (fun v => massReading v d t 1)]
    simp_rw [fun v => (readings_eq v d t).2.2.2]
    rw [List.sum_map_mul_left, weightedSum_single]
  | vertex mag w p j k =>
    obtain ⟨hw, _, _, hj, hk⟩ := hq
    cases mag <;>
      simp only [ReadingFactor.val, wickWords, ReadingFactor.word, ReadingFactor.unit,
          ReadingFactor.words, Bool.false_eq_true,
        ite_false, ite_true] <;>
      apply congrArg (fun r : ℝ => (((∏ i ∈ w.toFinset, t i) * r : ℝ) : ℂ))
    · rw [sum_massOrders_eq_sum_insertedWords (markedWord w (some p)) p j k (marked_proper_nonempty
        hw (some p)) hj hk
        (fun v => chargeReading v d t)]
      simp_rw [fun v => (readings_eq v d t).2.2.1]
      rw [List.sum_map_mul_left, weightedSum_single]
    · rw [sum_massOrders_eq_sum_insertedWords (markedWord w (some p)) p j k (marked_proper_nonempty
        hw (some p)) hj hk
        (fun v => pauliReading v d t)]
      simp_rw [pauliReading_eq_weightedSum]
      rw [List.sum_map_mul_left]
      unfold weightedSum
      simp only [sum_flatMap_words]

/-- A word in the list of spreads comes from a legal reference assignment. -/
private theorem exists_massOrder_of_mem_insertedWords (v : List (Option Photon)) (p j k : ℕ) (hv :
    v ≠ [])
    (hj : j ≤ 4) (hk : k ≤ 4) {u : List (Point 4)} (hu : u ∈ insertedWords v p j k) :
    ∃ a ∈ Reference.massOrders v p j k, insertUnits v a = u := by
  by_contra! hnone
  let indicator (s : List (Point 4)) : ℝ := if s = u then 1 else 0
  have hzero : ∑ a ∈ Reference.massOrders v p j k, indicator (insertUnits v a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp [indicator, hnone a ha]
  rw [sum_massOrders_eq_sum_insertedWords v p j k hv hj hk indicator] at hzero
  have hone : (1 : ℝ) ∈ ((insertedWords v p j k).map indicator) :=
    List.mem_map.mpr ⟨u, hu, by simp [indicator]⟩
  have hle : (1 : ℝ) ≤ ((insertedWords v p j k).map indicator).sum := by
    apply List.single_le_sum _ 1 hone
    intro r hr
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
    by_cases hs : s = u <;> simp [indicator, hs]
  linarith

/-- Inserting unit points preserves the probes and creates no transfer points. -/
private theorem insertUnits_count_external_transfer (v : List (Option Photon)) (a : Fin v.length →
    Fin 5) :
    (insertUnits v a).count .external = v.count none ∧ (insertUnits v a).count .transfer = 0 := by
  induction v with
  | nil => simp [insertUnits]
  | cons x xs ih =>
    rw [insertUnits_cons]
    obtain ⟨hpt, hk⟩ := ih (Fin.tail a)
    cases x <;> simp [Point.ofMark, List.count_append, List.count_replicate, hpt, hk]

/-- A mark contributes one probe exactly when a probe position was specified. -/
private theorem markedWord_count_none (w : List Photon) (p : Option ℕ) :
    (markedWord w p).count none = if p.isSome then 1 else 0 := by
  have hnone (l : List Photon) : (l.map some).count none = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp
  cases p <;> simp [markedWord, hnone, List.count_append, -List.map_take, -List.map_drop]

/-- Verified coverage and photon counts apply to each spread of a legally marked word. -/
private theorem insertedWords_properties {w : List Photon} (hw :
    IsIrreducibleWord w.toFinset w) {p : Option ℕ} (hpt : IsPosition w p)
    {j k : ℕ} (hj : j ≤ 4) (hk : k ≤ 4) {v : List (Point 4)}
    (hv : v ∈ insertedWords (markedWord w p) (p.getD (markedWord w p).length) j k) :
    IsCovered v ∧ HasEnds w.toFinset v ∧ v.count .external = (if p.isSome then 1 else 0) ∧
        v.count .transfer = 0 := by
  obtain ⟨a, ha, rfl⟩ :=
      exists_massOrder_of_mem_insertedWords _ _ _ _ (marked_proper_nonempty hw p) hj hk hv
  obtain ⟨hc, he⟩ := isCovered_hasEnds.1 w.toFinset w hw p hpt j k a ha
  obtain ⟨hprobe, hkick⟩ := insertUnits_count_external_transfer _ a
  exact ⟨hc, he, hprobe.trans (markedWord_count_none w p), hkick⟩

/-- An insertion at a valid index adds the inserted point to the counts. -/
private theorem count_insert_point {α : Type*} [BEq α] (v : List α) (a x : α) (n : ℕ)
    (hn : n ≤ v.length) :
    (v.insertIdx n x).count a = v.count a + if x == a then 1 else 0 := by
  induction n generalizing v with
  | zero => simp [List.count_cons]
  | succ n ih =>
    cases v with
    | nil => simp at hn
    | cons b bs =>
      have h : n ≤ bs.length := by simpa using hn
      simp [List.insertIdx_succ_cons, List.count_cons, ih bs h, Nat.add_left_comm, Nat.add_comm]

/-- Coverage, end counts and the required numbers of sites give fairness for a cut. -/
private theorem isReadable_of_hasEnds {w : List Photon} {v : List (Point 4)} {k : ReadingKind}
    (hc : IsCovered v) (he : HasEnds w.toFinset v)
    (hpt : v.count .external = k.externals) (hk : v.count .transfer = k.transfers) :
    IsReadable k v ∧ ∀ i, v.count (.photon i) = if i ∈ w then 2 else 0 := by
  refine ⟨⟨fun i => ?_, hc, hpt, hk⟩, ?_⟩
  · rw [he i]
    split <;> simp
  · intro i
    simpa only [List.mem_toFinset] using he i

/-- **The words of a factor are readable** and have the photons of the factor. -/
theorem ReadingFactor.isReadable_of_mem_words (q : ReadingFactor) (hq : q.IsProper) (x :
    WeightedWord)
    (hx : x ∈ q.words) :
    IsReadable x.2.1 x.2.2 ∧ ∀ i, x.2.2.count (.photon i) = if i ∈ q.word then 2 else 0 := by
  cases q with
  | mass w j =>
    obtain ⟨hw, hj⟩ := hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hc, he, hpt, hk⟩ := insertedWords_properties hw (p := none) trivial hj (by decide) hv
    exact isReadable_of_hasEnds hc he hpt hk
  | vertex mag w p j k =>
    obtain ⟨hw, hpt, hp', hj, hk⟩ := hq
    have legalProbe : IsPosition w (some p) := ⟨hpt, hp'⟩
    cases mag with
    | false =>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hc, he, hprobe, hkick⟩ := insertedWords_properties hw legalProbe hj hk hv
      exact isReadable_of_hasEnds hc he hprobe hkick
    | true =>
      obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨hc, he, hprobe, hkick⟩ := insertedWords_properties hw legalProbe hj hk hv
      rcases List.mem_cons.mp hx with rfl | hx
      · exact isReadable_of_hasEnds hc he hprobe hkick
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        have hg' := List.mem_range.mp hg
        obtain ⟨hc', he'⟩ := isCovered_hasEnds.2 w.toFinset v hc he g hg'
        have hlen : g + 1 ≤ v.length := by unfold lineCount at hg'; omega
        refine isReadable_of_hasEnds hc' he' ?_ ?_
        · simpa [ReadingKind.externals, hprobe] using count_insert_point v .external .transfer (g +
            1) hlen
        · simpa [ReadingKind.transfers, hkick] using count_insert_point v .transfer .transfer (g +
            1) hlen

end

end QED.FourLoop.GroupV.Word

end
