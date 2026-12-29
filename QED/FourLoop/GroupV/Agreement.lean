/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordInsertions
public import QED.FourLoop.GroupV.WordIntegral
public import QED.FourLoop.GroupV.WordExpansion
public import QED.FourLoop.GroupV.SumOfSetsFromWords
import QED.DimReg.FormalTraceInner
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# The words by Wick's rule agree with the reference

* `reference_isIntegrable`: **the momentum integrals of the reference converge absolutely**, for all
  irreducible words through total degree four in photons and mass shifts.
* `reference_agrees_wickWords`: at `d = 4` the values `wickWords` are those of the reference.
* `reference_agreesOnSet_wickWords`: the part of this that set 3 needs.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Set
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF)
open QED.FourLoop.ProperTime (pairings gaussianExponent integral_exp_neg_sum
  integral_gaussian_multilinear)
open QED.FourLoop.GroupV.Reference (ComplexMomentum PhotonMomenta shifted photonWeight)
open scoped Classical
open QED.DimReg.FormalTrace (countF_append)

namespace QED.FourLoop.GroupV.Word

noncomputable section



/-- The two side counts use disjoint subsets of the tags outside the word. -/
private theorem card_add_sideCount_le (c : Sides) (T : Finset Photon) :
    T.card + sideCount c Side.before (Finset.univ \ T) + sideCount c Side.after (Finset.univ \ T) ≤
        4 := by
  let S : Finset Photon := Finset.univ \ T
  let L := S.filter (fun i => c i = Side.before)
  let R := S.filter (fun i => c i = Side.after)
  have disj : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact (by decide : Side.before ≠ Side.after)
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have sub : L ∪ R ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj] at h
  have hs : S.card + T.card = 4 := by
    simpa [S] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  change T.card + L.card + R.card ≤ 4
  omega

/-- The bounds for the single crossing fit inside the regularity bounds. -/
theorem _root_.QED.FourLoop.GroupV.Reference.Agrees.agreesOnSet_two {W : WordValues}
    (hmatch : Reference.Agrees W) : Reference.AgreesOnSet W 2 := by
  refine ⟨rfl, ?_⟩
  intro c _ t ht T w hw
  obtain ⟨hs, hv⟩ := hmatch.1 t ht T w hw
  obtain ⟨es, ev⟩ := hmatch.2 t ht T w hw
  constructor
  · intro a _ _ j hj
    have hl : sideCount c a Finset.univ ≤ 4 := by
      exact (Finset.card_filter_le Finset.univ _).trans (by simp)
    have h₄ : T.card + j ≤ 4 := hj.trans hl
    have hz : |(1 : ℝ) - 1| < 1 / 32 := by norm_num
    exact ⟨hs j h₄ 1 hz, es j h₄ 1 hz⟩
  · intro p hp _ j k hj hk
    have h₄ : T.card + j + k ≤ 4 := by
      have h := card_add_sideCount_le c T
      have hj' := hj.1
      have hk' := hk.1
      omega
    exact ⟨hv p hp true j k h₄, ev p hp true j k h₄⟩

/-- Spreading a marked word inserts only units. -/
private theorem spread_filter (v : List (Option Photon)) (a : Fin v.length → Fin 5) :
    (insertUnits v a).filter (fun p => p != Point.unit) = v.map Point.ofMark := by
  have filter_group (p : Option Photon) (n : ℕ) :
      (Point.ofMark p :: List.replicate n Point.unit).filter (fun p => p != Point.unit) =
        [Point.ofMark p] := by
    cases p <;> simp [Point.ofMark]
  rw [insertUnits, List.filter_flatten, List.map_ofFn]
  have hf : ((List.filter (fun p => p != Point.unit)) ∘ (fun i : Fin v.length =>
       Point.ofMark (v.get i) :: List.replicate (a i).val Point.unit)) =
       (fun i => [Point.ofMark v[i.val]]) := funext fun i => filter_group (v.get i) (a i).val
  rw [hf, List.ofFn_getElem_eq_map v (fun p => [Point.ofMark p]),
    ← List.flatMap_def, ← List.map_eq_flatMap]

/-- There is one external vertex when the word is marked, and no transfer before insertion. -/
private theorem spread_counts (w : List Photon) (p : Option ℕ)
    (a : Fin (markedWord w p).length → Fin 5) :
    (insertUnits (markedWord w p) a).count .external = (if p.isSome then 1 else 0) ∧
      (insertUnits (markedWord w p) a).count .transfer = 0 := by
  have hp := List.count_filter (l := insertUnits (markedWord w p) a) (a := Point.external)
    (p := fun x => x != Point.unit) (by decide)
  have hk := List.count_filter (l := insertUnits (markedWord w p) a) (a := Point.transfer)
    (p := fun x => x != Point.unit) (by decide)
  rw [spread_filter] at hp hk
  rw [← hp, ← hk]
  have hp' : Function.Injective Point.ofMark := by
    intro a b h
    cases a <;> cases b <;> simp_all [Point.ofMark]
  have hk' : ((markedWord w p).map Point.ofMark).count Point.transfer = 0 := by
    rw [List.count_eq_zero, List.mem_map]
    rintro ⟨q, _, hq⟩
    cases q <;> simp [Point.ofMark] at hq
  refine ⟨?_, hk'⟩
  change ((markedWord w p).map Point.ofMark).count (Point.ofMark none) = _
  rw [List.count_map_of_injective _ _ hp']
  have hn (l : List Photon) : (l.map some).count (none : Option Photon) = 0 := by
    simp [List.count_eq_zero, List.mem_map]
  cases p with
  | none => exact hn w
  | some j =>
    change (((w.take j).map some) ++ [none] ++ ((w.drop j).map some)).count none = 1
    simp only [List.count_append, hn, Nat.zero_add, Nat.add_zero]
    decide

/-- Inserting a transfer within the word adds exactly one transfer and keeps every external vertex.
-/
private theorem insert_counts (v : List (Point 4)) (n : ℕ) (hn : n ≤ v.length) (q : Point 4) :
    (v.insertIdx n .transfer).count q = v.count q + if q = .transfer then 1 else 0 := by
  induction v generalizing n with
  | nil =>
    have : n = 0 := by simpa using hn
    subst n
    cases q <;> simp
  | cons a v ih =>
    cases n with
    | zero =>
      by_cases h : q = .transfer
      · subst q
        simp
      · simp [List.count_cons, h, Ne.symm h]
    | succ n =>
      rw [List.insertIdx_succ_cons]
      simp only [List.count_cons, ih n (by simpa using hn)]
      omega

/-- The names of the indices of the photons in `w`. -/
private def photonLabels (w : List Photon) : Finset ℕ := w.toFinset.image (fun i => 2 + i.val)

/-- The names of all indices that occur. -/
private def labels (w : List Photon) (probe transfer : Bool) : Finset ℕ :=
  photonLabels w ∪ (if probe then {0} else ∅) ∪ (if transfer then {1} else ∅)

/-- The name of photon `i` occurs exactly if `i` is in `w`. -/
private theorem mem_photonLabels (w : List Photon) (i : Photon) :
    2 + i.val ∈ photonLabels w ↔ i ∈ w.toFinset := by
  simp only [photonLabels, Finset.mem_image]
  exact ⟨fun ⟨j, hj, he⟩ => (Fin.ext (by omega) : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

/-- All names are below `6`. -/
private theorem labels_small (w : List Photon) (probe transfer : Bool) :
    labels w probe transfer ⊆ Finset.range 6 := by
  intro q hq
  simp only [labels, Finset.mem_union, photonLabels, Finset.mem_image] at hq
  rw [Finset.mem_range]
  rcases hq with (⟨i, _, rfl⟩ | h) | h
  · exact Nat.add_lt_add_left i.isLt 2
  · cases probe <;> simp_all
  · cases transfer <;> simp_all

/-- Factor counts split into outer factors, probes, transfers, and photon ends. -/
private theorem count_sites (v : List (Point 4)) (pr ki : Letter ℝ) (q : ℕ) :
    countF q (v.flatMap (pointFactors pr ki)) =
      v.count .external * countF q [.site pr] + v.count .transfer * countF q [.site ki] +
      (if h : 2 ≤ q ∧ q < 6 then v.count (.photon ⟨q - 2, by omega⟩) else 0) := by
  induction v with
  | nil => simp [countF]
  | cons a v ih =>
    rw [List.flatMap_cons, countF_append, ih]
    by_cases h : 2 ≤ q ∧ q < 6
    · simp only [dite_eq_left h]
      cases a with
      | external => simp [pointFactors, Nat.add_mul]; omega
      | transfer => simp [pointFactors, Nat.add_mul]; omega
      | unit => simp [pointFactors]
      | photon i =>
        have he : (i = (⟨q - 2, by omega⟩ : Photon)) ↔ 2 + i.val = q := by
          rw [Fin.ext_iff]
          change (i.val = q - 2) ↔ _
          omega
        simp only [pointFactors, List.count_cons, beq_iff_eq, Point.photon.injEq, reduceCtorEq,
          ite_false, Nat.zero_add, Nat.add_zero, FormalTrace.countF_idx,
          FormalTrace.countF_nil, he]
        omega
    · have hq : q < 2 ∨ 6 ≤ q := by omega
      simp only [dite_eq_right h]
      cases a with
      | external => simp [pointFactors, Nat.add_mul]; omega
      | transfer => simp [pointFactors, Nat.add_mul]; omega
      | unit => simp [pointFactors]
      | photon i =>
        have he : 2 + i.val ≠ q := by have := i.isLt; omega
        simp [pointFactors, he]

/-- Two outer slots account for all indices other than the photon labels. -/
private theorem count_labels {w : List Photon} {v : List (Point 4)} (he : HasEnds w.toFinset v)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (b₀ b₁ : Bool)
    (h : ∀ q, countF q F + v.count .external * countF q [.site pr] +
        v.count .transfer * countF q [.site ki] =
      ((if b₀ ∧ q = 0 then 2 else 0) + (if b₁ ∧ q = 1 then 2 else 0) : ℕ)) :
    ∀ q, countF q (F ++ v.flatMap (pointFactors pr ki)) =
      if q ∈ labels w b₀ b₁ then 2 else 0 := by
  intro q
  rw [countF_append, count_sites, ← Nat.add_assoc, ← Nat.add_assoc, h]
  have small : ∀ {i : Photon}, 2 + i.val < 6 := fun {i} => by have := i.isLt; omega
  by_cases hq : 2 ≤ q ∧ q < 6
  · let i : Photon := ⟨q - 2, by omega⟩
    have hi : 2 + i.val = q := by dsimp [i]; omega
    have h0 : q ≠ 0 := by omega
    have h1 : q ≠ 1 := by omega
    have hm : q ∈ photonLabels w ↔ i ∈ w.toFinset := hi ▸ mem_photonLabels w i
    simp only [h0, h1, and_false, ite_false, Nat.zero_add, dite_eq_left hq, labels,
        Finset.mem_union]
    have e0 : q ∉ (if b₀ then ({0} : Finset ℕ) else ∅) := by cases b₀ <;> simp [h0]
    have e1 : q ∉ (if b₁ then ({1} : Finset ℕ) else ∅) := by cases b₁ <;> simp [h1]
    simpa [e0, e1, hm, i] using he i
  · have hm : q ∉ photonLabels w := by
      simp only [photonLabels, Finset.mem_image]
      rintro ⟨i, _, rfl⟩
      exact hq ⟨by omega, small⟩
    simp only [dite_eq_right hq, Nat.add_zero, labels, Finset.mem_union, hm, false_or]
    by_cases h0 : q = 0 <;> by_cases h1 : q = 1 <;>
      cases b₀ <;> cases b₁ <;> simp_all

/-- The product of matrices along a word, written by recursion. -/
private def ordered (v : List (Point 4)) (S : ℕ → SeSpinMatrix) (G : Point 4 → SeSpinMatrix) :
    SeSpinMatrix :=
  (List.ofFn fun k : Fin v.length => S k.val * G (v.get k)).reverse.prod

/-- The recursion of `ordered`. -/
private theorem ordered_cons (p : Point 4) (v : List (Point 4))
    (S : ℕ → SeSpinMatrix) (G : Point 4 → SeSpinMatrix) :
    ordered (p :: v) S G = ordered v (fun e => S (e + 1)) G * (S 0 * G p) := by
  simp [ordered, List.ofFn_succ]

/-- `ordered` depends only on the matrices of the points that occur. -/
private theorem ordered_congr (v : List (Point 4)) (S : ℕ → SeSpinMatrix)
    {G G' : Point 4 → SeSpinMatrix} (h : ∀ p ∈ v, G p = G' p) :
    ordered v S G = ordered v S G' := by
  unfold ordered
  apply congrArg (fun l : List SeSpinMatrix => l.reverse.prod)
  apply congrArg List.ofFn
  funext j
  rw [h _ (List.get_mem v j)]

/-- `wordMatrix` depends only on the matrices of the points that occur. -/
private theorem mats_congr_points (v : List (Point 4)) (S : ℕ → SeSpinMatrix)
    {G G' : Point 4 → SeSpinMatrix} (h : ∀ p ∈ v, G p = G' p) :
    wordMatrix v S G = wordMatrix v S G' :=
  ordered_congr v (fun e => if e < lineCount v then S e else 1) h

/-- Scalars on the individual points factor out of the ordered matrix product. -/
private theorem ordered_scale (v : List (Point 4)) (S : ℕ → SeSpinMatrix)
    (c : Point 4 → ℂ) (G : Point 4 → SeSpinMatrix) :
    ordered v S (fun p => c p • G p) = (v.map c).prod • ordered v S G := by
  induction v generalizing S with
  | nil => simp [ordered]
  | cons p v ih =>
    rw [ordered_cons, ordered_cons, ih, List.map_cons, List.prod_cons,
      mul_smul_comm, smul_mul_smul_comm, mul_comm ((v.map c).prod)]

/-- The index of photon `i`, or `0` if it is not in the word. -/
private def photonIndex {w : List Photon} (r : ↥w.toFinset → Fin 4) (i : Photon) : Fin 4 :=
  if h : i ∈ w.toFinset then r ⟨i, h⟩ else 0

/-- The factor between the Euclidean matrix and `gamma μ`. -/
private def phase (μ : Fin 4) : ℂ := if μ = 0 then -Complex.I else 1

/-- The Euclidean matrix is `gamma μ` times its phase. -/
private theorem eu_eq_phase (μ : Fin 4) : euclideanGamma μ = phase μ • gamma μ := by
  refine Fin.cases ?_ (fun b => ?_) μ
  · simp [euclideanGamma, phase]
  · simp [euclideanGamma, phase]

/-- The square of the phase is the sign of the metric. -/
private theorem phase_sq (μ : Fin 4) : phase μ ^ 2 = sdTraceMetricSign μ := by
  by_cases h : μ = 0 <;> simp [phase, sdTraceMetricSign, h, Complex.I_sq]

/-- The phase that belongs to a point. -/
private def pointPhase {w : List Photon} (r : ↥w.toFinset → Fin 4) : Point 4 → ℂ
  | .photon i => if h : i ∈ w.toFinset then phase (r ⟨i, h⟩) else 1
  | _ => 1

/-- The matrices of the points with Euclidean matrices for the photons. -/
private def euPoint {w : List Photon} (r : ↥w.toFinset → Fin 4) (P D : SeSpinMatrix) :
    Point 4 → SeSpinMatrix
  | .photon i => if h : i ∈ w.toFinset then euclideanGamma (r ⟨i, h⟩) else gamma 0
  | .external => P
  | .unit => 1
  | .transfer => D

/-- The phase of a word groups by photon and its number of ends. -/
private theorem phase_count {w : List Photon} (v : List (Point 4)) (r : ↥w.toFinset → Fin 4) :
    (v.map (pointPhase r)).prod =
      ∏ i : ↥w.toFinset, phase (r i) ^ v.count (.photon i.val) := by
  induction v with
  | nil => simp
  | cons p v ih =>
    rw [List.map_cons, List.prod_cons, ih]
    cases p with
    | external => simp [pointPhase]
    | transfer => simp [pointPhase]
    | unit => simp [pointPhase]
    | photon j =>
      simp only [List.count_cons, beq_iff_eq, Point.photon.injEq, pow_add, Finset.prod_mul_distrib]
      rw [mul_comm (pointPhase r (.photon j))]
      congr 1
      by_cases hj : j ∈ w.toFinset
      · rw [pointPhase, dite_eq_left hj, Finset.prod_eq_single_of_mem ⟨j, hj⟩ (Finset.mem_univ _)]
        · simp
        · intro i _ hi
          have h : j ≠ i.val := fun h => hi (Subtype.ext h.symm)
          simp [h]
      · rw [pointPhase, dite_eq_right hj]
        symm
        apply Finset.prod_eq_one
        intro i _
        have h : j ≠ i.val := fun h => hj (h ▸ i.property)
        simp [h]

/-- The two Euclidean phases at each photon reproduce its reference metric sign. -/
private theorem mats_euclidean {w : List Photon} {v : List (Point 4)} (he : HasEnds w.toFinset v)
    (S : ℕ → SeSpinMatrix) (r : ↥w.toFinset → Fin 4) (P D : SeSpinMatrix) :
    wordMatrix v S (euPoint r P D) =
      (∏ i : ↥w.toFinset, sdTraceMetricSign (r i)) •
        wordMatrix v S (referenceMatrix (photonIndex r) P D) := by
  have heq : euPoint r P D = fun p => pointPhase r p • referenceMatrix (photonIndex r) P D p := by
    funext p
    cases p with
    | photon i => by_cases hi : i ∈ w.toFinset <;>
        simp [euPoint, pointPhase, photonIndex, referenceMatrix, hi, eu_eq_phase]
    | external => simp [euPoint, pointPhase, referenceMatrix]
    | unit => simp [euPoint, pointPhase, referenceMatrix]
    | transfer => simp [euPoint, pointPhase, referenceMatrix]
  let S' : ℕ → SeSpinMatrix := fun e => if e < lineCount v then S e else 1
  change ordered v S' (euPoint r P D) =
    (∏ i : ↥w.toFinset,
        sdTraceMetricSign (r i)) • ordered v S' (referenceMatrix (photonIndex r) P D)
  rw [heq, ordered_scale v S', phase_count]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [he i.val, ite_eq_left i.property, phase_sq]

/-- The matrix of a word, summed over the indices of its photons. -/
private def contracted {w : List Photon} (v : List (Point 4)) (z : ℝ) (x : PhotonMomenta w)
    (P D : SeSpinMatrix) : SeSpinMatrix :=
  ∑ r : ↥w.toFinset → Fin 4,
    wordMatrix v (fun e => propagator (lineMomentum v z (extendMomenta x) e)) (euPoint r P D)

/-- The values of an index that is summed (`true`) or fixed (`false`). -/
private abbrev Axis (b : Bool) := Fin (if b then 4 else 1)

/-- The value as a direction. -/
private def axisValue {b : Bool} (a : Axis b) : Fin 4 :=
  ⟨a.val, by cases b <;> exact lt_of_lt_of_le a.isLt (by decide)⟩

/-- For a summed index it is the direction itself. -/
@[simp] private theorem axisValue_true (a : Axis true) : axisValue a = a := rfl

/-- For a fixed index it is `0`. -/
@[simp] private theorem axisValue_false (a : Axis false) : axisValue a = 0 := by
  have h : a.val < 1 := a.isLt
  exact Fin.ext (show a.val = 0 by omega)

/-- The sum over a fixed index has one term. -/
@[simp] private theorem sum_axis_false {R : Type} [AddCommMonoid R] (f : Axis false → R) :
    ∑ a, f a = f ⟨0, by decide⟩ := Fin.sum_univ_one f

/-- The values of the indices `0` (external vertex) and `1` (transfer). -/
private def outerIndex (μ α : Fin 4) (q : ℕ) : Fin 4 :=
  if q = 0 then μ else if q = 1 then α else 0

/-- The values of all indices. -/
private def fullIndex {w : List Photon} (r : ↥w.toFinset → Fin 4) (μ α : Fin 4) (q : ℕ) : Fin 4 :=
  if h : 2 ≤ q ∧ q < 6 then photonIndex r ⟨q - 2, by omega⟩ else outerIndex μ α q

/-- The index of the external vertex. -/
@[simp] private theorem fullIndex_zero {w : List Photon} (r : ↥w.toFinset → Fin 4) (μ α : Fin 4) :
    fullIndex r μ α 0 = μ := rfl

/-- The index of the transfer. -/
@[simp] private theorem fullIndex_one {w : List Photon} (r : ↥w.toFinset → Fin 4) (μ α : Fin 4) :
    fullIndex r μ α 1 = α := rfl

/-- The index of a photon. -/
@[simp] private theorem fullIndex_photon {w : List Photon} (r : ↥w.toFinset → Fin 4)
    (μ α : Fin 4) (i : Photon) : fullIndex r μ α (2 + i.val) = photonIndex r i := by
  have hi := i.isLt
  rw [fullIndex, dite_eq_left (by omega)]
  congr 1
  exact Fin.ext (by simp)

/-- The name of a photon of the word occurs. -/
private theorem photon_mem_labels {w : List Photon} (b₀ b₁ : Bool) (i : ↥w.toFinset) :
    2 + i.val.val ∈ labels w b₀ b₁ :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
    ((mem_photonLabels w i.val).mpr i.property))))

/-- The name `0` occurs if the external vertex has an index. -/
private theorem zero_mem_labels (w : List Photon) (b : Bool) :
    0 ∈ labels w true b := by simp [labels]

/-- The name `1` occurs if the transfer has an index. -/
private theorem one_mem_labels (w : List Photon) (b : Bool) :
    1 ∈ labels w b true := by simp [labels]

/-- The value of one index in an assignment. -/
private def readAxis {b : Bool} {K : Finset ℕ} (j : ℕ)
    (hj : b = true → j ∈ K) (r : ↥K → Fin 4) : Axis b :=
  if h : b = true then ⟨(r ⟨j, hj h⟩).val, by simpa only [h, ite_true] using (r ⟨j, hj h⟩).isLt⟩
  else ⟨0, by cases b <;> decide⟩

/-- For a summed index it is the value of the assignment. -/
private theorem readAxis_true {K : Finset ℕ} (j : ℕ) (hj : true = true → j ∈ K)
    (r : ↥K → Fin 4) : readAxis j hj r = r ⟨j, hj rfl⟩ := rfl

/-- A label assignment consists of the active outer directions and the photon directions. -/
private def labelAssignments (w : List Photon) (b₀ b₁ : Bool) :
    Axis b₀ × Axis b₁ × (↥w.toFinset → Fin 4) ≃ (↥(labels w b₀ b₁) → Fin 4) where
  toFun a q := fullIndex a.2.2 (axisValue a.1) (axisValue a.2.1) q.val
  invFun r := (readAxis 0 (fun h => h ▸ zero_mem_labels w b₁) r,
    readAxis 1 (fun h => h ▸ one_mem_labels w b₀) r,
    fun i => r ⟨2 + i.val.val, photon_mem_labels b₀ b₁ i⟩)
  left_inv := by
    rintro ⟨μ, α, r⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · cases b₀
      · exact @Subsingleton.elim (Fin 1) _ _ _
      · simp [readAxis_true]
    · cases b₁
      · exact @Subsingleton.elim (Fin 1) _ _ _
      · simp [readAxis_true]
    · funext i
      simp [photonIndex, i.property]
  right_inv := by
    intro r
    funext q
    rcases q with ⟨q, hq⟩
    have h := hq
    simp only [labels, Finset.mem_union] at h
    rcases h with (h | h) | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      simp [photonIndex, hi]
    · cases b₀
      · simp at h
      · have h0 : q = 0 := by simpa using h
        subst q
        simp [readAxis_true]
    · cases b₁
      · simp at h
      · have h1 : q = 1 := by simpa using h
        subst q
        simp [readAxis_true]

/-- Indices outside the label set have the default value zero. -/
private theorem extend_assignment {w : List Photon} {b₀ b₁ : Bool}
    (a : Axis b₀ × Axis b₁ × (↥w.toFinset → Fin 4)) (q : ℕ) :
    (if h : q ∈ labels w b₀ b₁ then labelAssignments w b₀ b₁ a ⟨q, h⟩ else 0) =
      fullIndex a.2.2 (axisValue a.1) (axisValue a.2.1) q := by
  by_cases h : q ∈ labels w b₀ b₁
  · rw [dite_eq_left h]
    rfl
  · rw [dite_eq_right h]
    by_cases hq : 2 ≤ q ∧ q < 6
    · let i : Photon := ⟨q - 2, by omega⟩
      have hi : 2 + i.val = q := by dsimp [i]; omega
      have hn : i ∉ w.toFinset :=
        fun hi' => h (hi ▸ photon_mem_labels b₀ b₁ ⟨i, hi'⟩)
      rw [fullIndex, dite_eq_left hq]
      change (0 : Fin 4) = photonIndex a.2.2 i
      simp [photonIndex, hn]
    · rw [fullIndex, dite_eq_right hq]
      by_cases h0 : q = 0
      · subst q
        cases b₀
        · simp [outerIndex]
        · exact (h (zero_mem_labels w b₁)).elim
      · by_cases h1 : q = 1
        · subst q
          cases b₁
          · simp [outerIndex]
          · exact (h (one_mem_labels w b₀)).elim
        · simp [outerIndex, h0, h1]

/-- Outer factors and special points only refer to the two reserved labels. -/
private def outerFactor : Factor ℝ → Prop
  | .site (.idx q) => q < 2
  | _ => True

/-- A factor without photon index depends only on the outer indices. -/
private theorem fac_fullIndex {w : List Photon} (r : ↥w.toFinset → Fin 4) (μ α : Fin 4)
    (f : Factor ℝ) (hf : outerFactor f) :
    factorMatrix (fullIndex r μ α) f = factorMatrix (outerIndex μ α) f := by
  cases f with
  | prop => rfl
  | site a =>
    cases a with
    | vec => rfl
    | idx q =>
      have hq : q < 2 := hf
      simp [factorMatrix, fullIndex, show ¬ (2 ≤ q ∧ q < 6) by omega]

/-- The integrand of a word with an outer factor, as in `integral_word`. -/
private def projected (w : List Photon) (t : Times) (v : List (Point 4)) (z : ℝ)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (b₀ b₁ : Bool) (x : PhotonMomenta w) : ℂ :=
  photonWeight t w x * ∑ μ : Axis b₀, ∑ α : Axis b₁,
    let i := outerIndex (axisValue μ) (axisValue α)
    ((F.map (factorMatrix i)).prod *
        contracted v z x (factorMatrix i (.site pr)) (factorMatrix i (.site ki))).trace

/-- Reindex the `integral_word` trace as nested sums over outer directions and the photon
contraction. -/
private theorem trace_reindex {w : List Photon} {v : List (Point 4)} (he : HasEnds w.toFinset v)
    (z : ℝ) (x : PhotonMomenta w) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (b₀ b₁ : Bool)
    (hF : ∀ f ∈ F, outerFactor f) (hpr : outerFactor (.site pr))
    (hki : outerFactor (.site ki)) :
    (∑ i : ↥(labels w b₀ b₁) → Fin 4,
      let i' := fun q => if h : q ∈ labels w b₀ b₁ then i ⟨q, h⟩ else 0
      ((F.map (factorMatrix i')).prod * wordMatrix v (fun e =>
          propagator (lineMomentum v z (extendMomenta x) e)) (pointMatrix i' pr ki)).trace) =
    ∑ μ : Axis b₀, ∑ α : Axis b₁,
      let i := outerIndex (axisValue μ) (axisValue α)
      ((F.map (factorMatrix i)).prod *
          contracted v z x (factorMatrix i (.site pr)) (factorMatrix i (.site ki))).trace := by
  let L (i : ↥(labels w b₀ b₁) → Fin 4) : ℂ :=
    let i' := fun q => if h : q ∈ labels w b₀ b₁ then i ⟨q, h⟩ else 0
    ((F.map (factorMatrix i')).prod * wordMatrix v (fun e =>
        propagator (lineMomentum v z (extendMomenta x) e)) (pointMatrix i' pr ki)).trace
  change (∑ i, L i) = _
  rw [← (labelAssignments w b₀ b₁).sum_comp L]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => ?_
  simp only [contracted, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  let i := outerIndex (axisValue μ) (axisValue α)
  let j := fullIndex r (axisValue μ) (axisValue α)
  have hf : (fun q => if h : q ∈ labels w b₀ b₁
      then labelAssignments w b₀ b₁ (μ, α, r) ⟨q, h⟩ else 0) = j :=
    funext (extend_assignment (μ, α, r))
  dsimp only [L]
  rw [hf]
  have hmap : F.map (factorMatrix j) = F.map (factorMatrix i) :=
    List.map_congr_left fun f h => fac_fullIndex r (axisValue μ) (axisValue α) f (hF f h)
  rw [hmap]
  have hpt (p : Point 4) (hp : p ∈ v) : pointMatrix j pr ki p =
      euPoint r (factorMatrix i (.site pr)) (factorMatrix i (.site ki)) p := by
    cases p with
    | external => exact fac_fullIndex r _ _ _ hpr
    | transfer => exact fac_fullIndex r _ _ _ hki
    | unit => rfl
    | photon k =>
      have hk : k ∈ w.toFinset := by
        by_contra h
        have hz : v.count (.photon k) = 0 := (he k).trans (ite_eq_right h)
        exact (List.count_eq_zero.mp hz) hp
      simp [pointMatrix, j, euPoint, photonIndex, hk]
  rw [mats_congr_points v _ hpt]

/-- A scalar reading is integrable and carries the product of its photon times. -/
private def IsReading (t : Times) (w : List Photon) (f : PhotonMomenta w → ℂ) (a : ℝ) : Prop :=
  Integrable f ∧ ∫ x, f x = (((∏ i ∈ w.toFinset, t i) * a : ℝ) : ℂ)

/-- Equal integrands have the same value. -/
private theorem IsReading.congr {t : Times} {w : List Photon} {f g : PhotonMomenta w → ℂ} {a : ℝ}
    (h : IsReading t w f a) (e : ∀ x, f x = g x) : IsReading t w g a := funext e ▸ h

/-- The value of a sum. -/
private theorem IsReading.add {t : Times} {w : List Photon} {f g : PhotonMomenta w → ℂ} {a b : ℝ}
    (h : IsReading t w f a) (h' : IsReading t w g b) :
    IsReading t w (fun x => f x + g x) (a + b) := by
  refine ⟨h.1.add h'.1, ?_⟩
  rw [integral_add h.1 h'.1, h.2, h'.2, mul_add, Complex.ofReal_add]

/-- The value of a difference. -/
private theorem IsReading.sub {t : Times} {w : List Photon} {f g : PhotonMomenta w → ℂ} {a b : ℝ}
    (h : IsReading t w f a) (h' : IsReading t w g b) :
    IsReading t w (fun x => f x - g x) (a - b) := by
  refine ⟨h.1.sub h'.1, ?_⟩
  rw [integral_sub h.1 h'.1, h.2, h'.2, mul_sub, Complex.ofReal_sub]

/-- The value of a multiple. -/
private theorem IsReading.scale {t : Times} {w : List Photon} {f : PhotonMomenta w → ℂ} {a : ℝ}
    (h : IsReading t w f a) (c : ℝ) : IsReading t w (fun x => (c : ℂ) * f x) (c * a) := by
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul, h.2]
  push_cast
  ring

/-- The value of a quotient. -/
private theorem IsReading.div {t : Times} {w : List Photon} {f : PhotonMomenta w → ℂ} {a : ℝ}
    (h : IsReading t w f a) (c : ℝ) : IsReading t w (fun x => f x / (c : ℂ)) (a / c) := by
  simpa only [div_eq_inv_mul, Complex.ofReal_inv] using h.scale c⁻¹

/-- The value of a finite sum. -/
private theorem IsReading.sum {t : Times} {w : List Photon} {ι : Type} (s : Finset ι)
    {f : ι → PhotonMomenta w → ℂ} {a : ι → ℝ} (h : ∀ i ∈ s, IsReading t w (f i) (a i)) :
    IsReading t w (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  have hi : ∀ i ∈ s, Integrable (f i) := fun i hi => (h i hi).1
  refine ⟨integrable_finsetSum s hi, ?_⟩
  rw [integral_finsetSum s hi, Finset.mul_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2

/-- Apply `integral_word` after checking its paired-index condition for the selected outer factors.
-/
private theorem word_reading {w : List Photon} {v : List (Point 4)} (hw : w.toFinset.Nonempty)
    (hc : IsCovered v) (he : HasEnds w.toFinset v) {t : Times} (ht : t ∈ orth Photon)
    {z : ℝ} (hz : |z - 1| < 1 / 32)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (b₀ b₁ : Bool)
    (hF : ∀ f ∈ F, outerFactor f) (hpr : outerFactor (.site pr))
    (hki : outerFactor (.site ki))
    (hq : ∀ q, countF q F + v.count .external * countF q [.site pr] +
        v.count .transfer * countF q [.site ki] =
      ((if b₀ ∧ q = 0 then 2 else 0) + (if b₁ ∧ q = 1 then 2 else 0) : ℕ)) :
    IsReading t w (projected w t v z F pr ki b₀ b₁) (wordIntegral v 4 t z F pr ki) := by
  have hword :=
      integral_word w.toFinset w v F pr ki (labels w b₀ b₁) hw rfl hc he (labels_small w b₀ b₁)
    (count_labels he F pr ki b₀ b₁ hq) t ht z hz
  refine IsReading.congr hword fun x => ?_
  simp only [projected, trace_reindex he z x F pr ki b₀ b₁ hF hpr hki]

/-- A point matrix contributes linearly when that point occurs exactly once. -/
private theorem ordered_linear (v : List (Point 4)) (S : ℕ → SeSpinMatrix)
    (G : Point 4 → SeSpinMatrix) (p : Point 4) (hp : v.count p = 1) :
    ∃ M : SeSpinMatrix →ₗ[ℂ] SeSpinMatrix, ∀ X,
      M X = ordered v S (fun q => if q = p then X else G q) := by
  induction v generalizing S with
  | nil => simp at hp
  | cons a v ih =>
    let S' : ℕ → SeSpinMatrix := fun e => S (e + 1)
    by_cases h : a = p
    · subst a
      have hn : p ∉ v := by
        apply List.count_eq_zero.mp
        simp only [List.count_cons_self] at hp
        omega
      let L := ordered v S' G * S 0
      refine ⟨LinearMap.mulLeft ℂ L, fun X => ?_⟩
      have he : ordered v S' (fun q => if q = p then X else G q) = ordered v S' G := by
        apply ordered_congr
        intro q hq
        have hne : q ≠ p := fun eq => hn (eq ▸ hq)
        exact ite_eq_right hne
      rw [ordered_cons, ite_eq_left rfl]
      change L * X = ordered v S' _ * (S 0 * X)
      rw [he, ← mul_assoc]
    · have hp' : v.count p = 1 := by simpa [List.count_cons, h] using hp
      obtain ⟨M, hM⟩ := ih S' hp'
      refine ⟨(LinearMap.mulRight ℂ (S 0 * G a)).comp M, fun X => ?_⟩
      rw [ordered_cons, ite_eq_right h]
      exact congrArg (· * (S 0 * G a)) (hM X)

/-- `contracted` as a linear function of the matrix at a point that occurs once. -/
private def contractedLinear {w : List Photon} (v : List (Point 4)) (z : ℝ) (x : PhotonMomenta w)
    (p : Point 4) (hp : v.count p = 1) (P D : SeSpinMatrix) : SeSpinMatrix →ₗ[ℂ] SeSpinMatrix :=
  ∑ r : ↥w.toFinset → Fin 4,
    (ordered_linear v (fun e =>
        if e < lineCount v then propagator (lineMomentum v z (extendMomenta x) e) else 1)
      (euPoint r P D) p hp).choose

/-- The value of `contractedLinear`. -/
private theorem contractedLinear_apply {w : List Photon} (v : List (Point 4)) (z : ℝ) (x :
    PhotonMomenta w)
    (p : Point 4) (hp : v.count p = 1) (P D X : SeSpinMatrix) :
    contractedLinear v z x p hp P D X =
      ∑ r : ↥w.toFinset → Fin 4,
        wordMatrix v (fun e => propagator (lineMomentum v z (extendMomenta x) e)) (fun q => if q =
            p then X else euPoint r P D q) := by
  rw [contractedLinear, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun r _ => (ordered_linear v _ (euPoint r P D) p hp).choose_spec X

/-- The case of the external vertex. -/
@[simp] private theorem contractedLinear_probe {w : List Photon} (v : List (Point 4)) (z : ℝ) (x :
    PhotonMomenta w)
    (hp : v.count .external = 1) (D P : SeSpinMatrix) :
    contractedLinear v z x .external hp 1 D P = contracted v z x P D := by
  rw [contractedLinear_apply, contracted]
  refine Finset.sum_congr rfl fun r _ => mats_congr_points v _ fun q _ => ?_
  cases q <;> simp [euPoint]

/-- The case of the transfer point. -/
@[simp] private theorem contractedLinear_kick {w : List Photon} (v : List (Point 4)) (z : ℝ) (x :
    PhotonMomenta w)
    (hk : v.count .transfer = 1) (P D : SeSpinMatrix) :
    contractedLinear v z x .transfer hk P 1 D = contracted v z x P D := by
  rw [contractedLinear_apply, contracted]
  refine Finset.sum_congr rfl fun r _ => mats_congr_points v _ fun q _ => ?_
  cases q <;> simp [euPoint]

/-- A word with one external vertex and one transfer is linear in the two point matrices. -/
private def contractedBilinear {w : List Photon} (v : List (Point 4)) (z : ℝ) (x : PhotonMomenta w)
    (hp : v.count .external = 1) (hk : v.count .transfer = 1) :
    SeSpinMatrix →ₗ[ℂ] SeSpinMatrix →ₗ[ℂ] SeSpinMatrix where
  toFun P := contractedLinear v z x .transfer hk P 1
  map_add' P exponent := by
    refine LinearMap.ext fun D => ?_
    simpa only [LinearMap.add_apply, contractedLinear_kick, contractedLinear_probe] using
      (contractedLinear v z x .external hp 1 D).map_add P exponent
  map_smul' c P := by
    refine LinearMap.ext fun D => ?_
    simpa only [LinearMap.smul_apply, RingHom.id_apply, contractedLinear_kick,
        contractedLinear_probe]
      using (contractedLinear v z x .external hp 1 D).map_smul c P

/-- The value of `contractedBilinear`. -/
@[simp] private theorem contractedBilinear_apply {w : List Photon} (v : List (Point 4)) (z : ℝ) (x :
    PhotonMomenta w)
    (hp : v.count .external = 1) (hk : v.count .transfer = 1) (P D : SeSpinMatrix) :
    contractedBilinear v z x hp hk P D = contracted v z x P D :=
  contractedLinear_kick v z x hk P D

/-- `contracted` depends on a matrix only if its point occurs. -/
private theorem contracted_congr {w : List Photon} (v : List (Point 4)) (z : ℝ) (x :
    PhotonMomenta w)
    {P P' D D' : SeSpinMatrix} (hp : Point.external ∈ v → P = P') (hd : Point.transfer ∈ v → D =
        D') :
    contracted v z x P D = contracted v z x P' D' := by
  unfold contracted
  refine Finset.sum_congr rfl fun r _ => mats_congr_points v _ fun q hq => ?_
  cases q with
  | photon i => rfl
  | unit => rfl
  | external => exact hp hq
  | transfer => exact hd hq

/-- Without external vertex its matrix does not matter. -/
private theorem contracted_no_probe {w : List Photon} (v : List (Point 4)) (z : ℝ) (x :
    PhotonMomenta w)
    (h : v.count .external = 0) (P P' D : SeSpinMatrix) : contracted v z x P D =
        contracted v z x P' D :=
  contracted_congr v z x (fun hp => ((List.count_eq_zero.mp h) hp).elim) (fun _ => rfl)

/-- Without transfer point its matrix does not matter. -/
private theorem contracted_no_kick {w : List Photon} (v : List (Point 4)) (z : ℝ) (x :
    PhotonMomenta w)
    (h : v.count .transfer = 0) (P D : SeSpinMatrix) : contracted v z x P D =
        contracted v z x P 1 :=
  contracted_congr v z x (fun _ => rfl) (fun hd => ((List.count_eq_zero.mp h) hd).elim)

/-- A sign of the matrix at the external vertex can be taken out. -/
private theorem contracted_neg_probe {w : List Photon} (v : List (Point 4)) (z : ℝ) (x :
    PhotonMomenta w)
    (h : v.count .external = 1) (P D : SeSpinMatrix) : contracted v z x (-P) D =
        -contracted v z x P D := by
  simpa only [contractedLinear_probe] using (contractedLinear v z x .external h 1 D).map_neg P

/-- The matrix of `restFactor` is twice the projector at rest. -/
@[simp] private theorem fac_hp (i : ℕ → Fin 4) : factorMatrix i restFactor = sdRestSpinSum := by
  simp [restFactor, factorMatrix, sdRestSpinSum]

/-- The matrix of the direction of `p`. -/
@[simp] private theorem fac_rest (i : ℕ → Fin 4) : factorMatrix i (.site (.vec 1)) = -gamma 0 := by
  simp [factorMatrix]

/-- The energy on the shell is allowed. -/
private theorem shell_one : |(1 : ℝ) - 1| < 1 / 32 := by norm_num

/-- The self-energy uses the spin-sum trace of a word with no special point. -/
private theorem eigen_reading {w : List Photon} {v : List (Point 4)} (hw : w.toFinset.Nonempty)
    (hc : IsCovered v) (he : HasEnds w.toFinset v) {t : Times} (ht : t ∈ orth Photon)
    {z : ℝ} (hz : |z - 1| < 1 / 32) (hProbe : v.count .external = 0) (hKick : v.count .transfer =
        0) :
    IsReading t w (fun x => photonWeight t w x *
      ((sdRestSpinSum * contracted v z x (gamma 0) 1).trace / 4)) (massReading v 4 t z) := by
  have hh := word_reading hw hc he ht hz [restFactor] (.idx 0) (.idx 1) false false
    (by simp [restFactor, outerFactor]) (by norm_num [outerFactor]) (by norm_num [outerFactor])
    (by intro q; simp [restFactor, hProbe, hKick])
  refine (hh.div 4).congr fun x => ?_
  simp only [projected, sum_axis_false, axisValue_false, List.map_cons, fac_hp, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, contracted_no_kick v z x hKick,
    Complex.ofReal_ofNat, mul_div_assoc]
  rw [contracted_no_probe v z x hProbe _ (gamma 0)]

/-- The rest-vector factor for charge contributes one minus sign. -/
private theorem charge_reading {w : List Photon} {v : List (Point 4)} (hw : w.toFinset.Nonempty)
    (hc : IsCovered v) (he : HasEnds w.toFinset v) {t : Times} (ht : t ∈ orth Photon)
    (hProbe : v.count .external = 1) (hKick : v.count .transfer = 0) :
    IsReading t w (fun x => photonWeight t w x *
      ((sdRestSpinSum * contracted v 1 x (gamma 0) 1).trace / 4)) (chargeReading v 4 t) := by
  have hh := word_reading hw hc he ht shell_one [restFactor] (.vec 1) (.idx 1) false false
    (by simp [restFactor, outerFactor]) (by trivial) (by norm_num [outerFactor])
    (by intro q; simp [restFactor, hKick])
  have hr := (hh.scale (-1)).div 4
  rw [neg_one_mul, ← chargeReading] at hr
  refine hr.congr fun x => ?_
  simp [projected, contracted_no_kick v 1 x hKick, contracted_neg_probe v 1 x hProbe, mul_div_assoc]

/-- The letter of a spatial index: all directions, or the direction of `p`. -/
private def angularLetter (b : Bool) : Letter ℝ := if b then .idx 1 else .vec 1

/-- The matrix of this letter. -/
private def angularMatrix {b : Bool} (a : Axis b) : SeSpinMatrix :=
  if b then euclideanGamma (axisValue a) else -gamma 0

/-- The factor with this letter has this matrix. -/
@[simp] private theorem fac_angular (μ : Fin 4) {b : Bool} (a : Axis b) :
    factorMatrix (outerIndex μ (axisValue a)) (.site (angularLetter b)) = angularMatrix a := by
  cases b <;> simp [angularLetter, angularMatrix, factorMatrix, outerIndex]

/-- The factor of the external vertex has the Euclidean matrix. -/
@[simp] private theorem fac_probe (μ α : Fin 4) :
    factorMatrix (outerIndex μ α) (.site (.idx 0)) = euclideanGamma μ := rfl

/-- The same for `externalFactor`. -/
@[simp] private theorem fac_mu (μ α : Fin 4) : factorMatrix (outerIndex μ α) externalFactor =
    euclideanGamma μ := rfl

/-- The spatial part of the projection at transfer zero. -/
private def restTrace (V : SeSpinMatrix → SeSpinMatrix) (M A : SeSpinMatrix) : ℂ :=
  let H := sdRestSpinSum
  ((H * M * A * A - H * A * M * A - A * M * A * H + A * A * M * H) * V M).trace

/-- The part of the projection at transfer zero with two projectors. -/
private def massTrace (V : SeSpinMatrix → SeSpinMatrix) (M : SeSpinMatrix) : ℂ :=
  let H := sdRestSpinSum
  (H * M * H * V M).trace

/-- The part of the projection of first order in the transfer. -/
private def kickTrace (U : SeSpinMatrix → SeSpinMatrix → SeSpinMatrix) (M A : SeSpinMatrix) : ℂ :=
  let H := sdRestSpinSum
  ((H * A * M * H - H * M * A * H) * U M A).trace

/-- The numerator of the contribution at zero transfer is linear in the vertex. -/
private def restProjection : (SeSpinMatrix → SeSpinMatrix) →ₗ[ℂ] ℂ where
  toFun V := (∑ μ : Fin 4, spatialTrace (fun a => restTrace V (euclideanGamma μ) a / 2)) +
    9 * ∑ μ : Fin 4, massTrace V (euclideanGamma μ)
  map_add' V V' := by
    simp only [restTrace, massTrace, spatialTrace, Pi.add_apply, mul_add, Matrix.trace_add,
      add_div, Finset.sum_add_distrib]
    ring
  map_smul' c V := by
    simp only [RingHom.id_apply, restTrace, massTrace, spatialTrace, Pi.smul_apply, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum, ← mul_add]
    ring

/-- The numerator of the first-order contribution is linear in the transfer derivative. -/
private def kickProjection : (SeSpinMatrix → SeSpinMatrix → SeSpinMatrix) →ₗ[ℂ] ℂ where
  toFun U := ∑ μ : Fin 4, spatialTrace (fun a => kickTrace U (euclideanGamma μ) a)
  map_add' U U' := by
    simp only [kickTrace, spatialTrace, Pi.add_apply, mul_add, Matrix.trace_add,
        Finset.sum_add_distrib]
    ring
  map_smul' c U := by
    simp only [RingHom.id_apply, kickTrace, spatialTrace, Pi.smul_apply, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum, ← mul_add]

/-- The projection on the Pauli form factor as a sum of these three parts. -/
private theorem pauli_projection
    (V : SeSpinMatrix →ₗ[ℂ] SeSpinMatrix) (U : SeSpinMatrix →ₗ[ℂ] SeSpinMatrix →ₗ[ℂ] SeSpinMatrix) :
    seCovPauliValue (fun μ => V (gamma μ)) (fun b μ => U (gamma μ) (gamma b.succ)) =
      (restProjection (fun P => V P) + kickProjection (fun P D => U P D)) / 48 := by
  simpa only [restProjection, kickProjection, LinearMap.coe_mk, AddHom.coe_mk, restTrace, massTrace,
    kickTrace, Finset.sum_add_distrib, Finset.mul_sum, add_assoc] using pauli_projection_eq V U

/-- The angular sum allows either a free Euclidean index or the rest vector. -/
private theorem sum_three (f : Fin 4 → SeSpinMatrix → ℂ) :
    (∑ μ : Fin 4, spatialTrace (f μ)) =
      (∑ μ : Fin 4, ∑ a : Axis true, f μ (angularMatrix a)) +
        ∑ μ : Fin 4, ∑ a : Axis false, f μ (angularMatrix a) := by
  simp [spatialTrace, angularMatrix, Finset.sum_add_distrib]
  rfl

/-- At zero transfer, the four outer products use the same two index counts. -/
private theorem rest_axis_reading {w : List Photon} {v : List (Point 4)}
    (hw : w.toFinset.Nonempty) (hc : IsCovered v) (he : HasEnds w.toFinset v) {t : Times} (ht :
        t ∈ orth Photon)
    (hProbe : v.count .external = 1) (hKick : v.count .transfer = 0) (b : Bool) :
    let a := angularLetter b
    IsReading t w (fun x => photonWeight t w x * ((∑ μ : Fin 4, ∑ α : Axis b,
      restTrace (fun P => contracted v 1 x P 1) (euclideanGamma μ) (angularMatrix α)) / 2))
      ((wordIntegral v 4 t 1 [restFactor, externalFactor, .site a, .site a] (.idx 0) a -
        wordIntegral v 4 t 1 [restFactor, .site a, externalFactor, .site a] (.idx 0) a -
        wordIntegral v 4 t 1 [.site a, externalFactor, .site a, restFactor] (.idx 0) a +
        wordIntegral v 4 t 1 [.site a, .site a, externalFactor, restFactor] (.idx 0) a) / 2) := by
  let a := angularLetter b
  let F₁ : List (Factor ℝ) := [restFactor, externalFactor, .site a, .site a]
  let F₂ : List (Factor ℝ) := [restFactor, .site a, externalFactor, .site a]
  let F₃ : List (Factor ℝ) := [.site a, externalFactor, .site a, restFactor]
  let F₄ : List (Factor ℝ) := [.site a, .site a, externalFactor, restFactor]
  have word (F : List (Factor ℝ)) (hF : F = F₁ ∨ F = F₂ ∨ F = F₃ ∨ F = F₄) :
      IsReading t w (projected w t v 1 F (.idx 0) a true b) (wordIntegral v 4 t 1 F (.idx 0) a) :=
          by
    apply word_reading hw hc he ht shell_one
    · rcases hF with rfl | rfl | rfl | rfl <;> cases b <;>
        simp [F₁, F₂, F₃, F₄, a, angularLetter, restFactor, externalFactor, outerFactor]
    · norm_num [outerFactor]
    · cases b <;> norm_num [a, angularLetter, outerFactor]
    · intro q
      rcases hF with rfl | rfl | rfl | rfl <;> cases b <;> rcases q with _ | _ | q <;>
        simp [F₁, F₂, F₃, F₄, a, angularLetter, restFactor, externalFactor, hProbe, hKick]
  have r₁ := word F₁ (Or.inl rfl)
  have r₂ := word F₂ (Or.inr (Or.inl rfl))
  have r₃ := word F₃ (Or.inr (Or.inr (Or.inl rfl)))
  have r₄ := word F₄ (Or.inr (Or.inr (Or.inr rfl)))
  refine ((((r₁.sub r₂).sub r₃).add r₄).div 2).congr fun x => ?_
  simp only [projected, F₁, F₂, F₃, F₄, a, axisValue_true, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, fac_hp, fac_probe, fac_mu, fac_angular,
    contracted_no_kick v 1 x hKick, Complex.ofReal_ofNat, restTrace, mul_assoc,
    Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_div_assoc,
    ← mul_add (photonWeight t w x), ← mul_sub (photonWeight t w x)]
  rfl

/-- The single mass trace uses just the external direction and the photons. -/
private theorem rest_mass_reading {w : List Photon} {v : List (Point 4)}
    (hw : w.toFinset.Nonempty) (hc : IsCovered v) (he : HasEnds w.toFinset v) {t : Times} (ht :
        t ∈ orth Photon)
    (hProbe : v.count .external = 1) (hKick : v.count .transfer = 0) :
    IsReading t w (fun x => photonWeight t w x * ∑ μ : Fin 4,
      massTrace (fun P =>
          contracted v 1 x P 1) (euclideanGamma μ)) (wordIntegral v 4 t 1 [restFactor,
              externalFactor, restFactor] (.idx 0) (.idx 1)) := by
  have h := word_reading hw hc he ht shell_one [restFactor, externalFactor,
      restFactor] (.idx 0) (.idx 1) true false
    (by norm_num [restFactor, externalFactor,
        outerFactor]) (by norm_num [outerFactor]) (by norm_num [outerFactor])
    (by intro q; by_cases h₀ : q = 0 <;> simp [restFactor, externalFactor, hProbe, hKick, h₀,
        eq_comm])
  refine h.congr fun x => ?_
  simp only [projected, axisValue_true, sum_axis_false, fac_probe, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, fac_hp, fac_mu, contracted_no_kick v 1 x hKick,
    massTrace, mul_assoc]
  rfl

/-- The rest contribution integrates to the corresponding Pauli numerator. -/
private theorem pauli_rest_reading {w : List Photon} {v : List (Point 4)}
    (hw : w.toFinset.Nonempty) (hc : IsCovered v) (he : HasEnds w.toFinset v) {t : Times} (ht :
        t ∈ orth Photon)
    (hProbe : v.count .external = 1) (hKick : v.count .transfer = 0) :
    IsReading t w (fun x => photonWeight t w x * restProjection (fun P => contracted v 1 x P 1))
      (pauliRest v 4 t) := by
  have r₁ := rest_axis_reading hw hc he ht hProbe hKick true
  have r₂ := rest_axis_reading hw hc he ht hProbe hKick false
  have r₃ := (rest_mass_reading hw hc he ht hProbe hKick).scale 9
  have r := IsReading.congr ((r₁.add r₂).add r₃) (g := fun x =>
    photonWeight t w x * restProjection (fun P => contracted v 1 x P 1)) (fun x => by
      simp only [restProjection, LinearMap.coe_mk, AddHom.coe_mk, sum_three,
        ← Finset.sum_div, mul_add, mul_left_comm (9 : ℂ), Complex.ofReal_ofNat])
  norm_num [pauliRest, spatialSum, angularLetter] at r ⊢
  exact r

/-- With the transfer inserted, the external vertex and transfer labels each occur twice. -/
private theorem kick_axis_reading {w : List Photon} {v : List (Point 4)}
    (hw : w.toFinset.Nonempty) (hc : IsCovered v) (he : HasEnds w.toFinset v) {t : Times} (ht :
        t ∈ orth Photon)
    (hProbe : v.count .external = 1) (hKick : v.count .transfer = 1) (b : Bool) :
    let a := angularLetter b
    IsReading t w (fun x => photonWeight t w x * (∑ μ : Fin 4, ∑ α : Axis b,
      kickTrace (fun P D => contracted v 1 x P D) (euclideanGamma μ) (angularMatrix α)))
      (wordIntegral v 4 t 1 [restFactor, .site a, externalFactor, restFactor] (.idx 0) a -
          wordIntegral v 4 t 1 [restFactor, externalFactor, .site a, restFactor] (.idx 0) a) := by
  let a := angularLetter b
  let F₁ : List (Factor ℝ) := [restFactor, .site a, externalFactor, restFactor]
  let F₂ : List (Factor ℝ) := [restFactor, externalFactor, .site a, restFactor]
  have word (F : List (Factor ℝ)) (hF : F = F₁ ∨ F = F₂) :
      IsReading t w (projected w t v 1 F (.idx 0) a true b) (wordIntegral v 4 t 1 F (.idx 0) a) :=
          by
    apply word_reading hw hc he ht shell_one
    · rcases hF with rfl | rfl <;> cases b <;> simp [F₁, F₂, a, angularLetter, restFactor,
        externalFactor, outerFactor]
    · norm_num [outerFactor]
    · cases b <;> norm_num [a, angularLetter, outerFactor]
    · intro q
      rcases hF with rfl | rfl <;> cases b <;> rcases q with _ | _ | q <;>
        simp [F₁, F₂, a, angularLetter, restFactor, externalFactor, hProbe, hKick]
  refine ((word F₁ (Or.inl rfl)).sub (word F₂ (Or.inr rfl))).congr fun x => ?_
  simp only [projected, F₁, F₂, a, axisValue_true, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, fac_hp, fac_mu, fac_angular, fac_probe,
    kickTrace, mul_assoc, Matrix.sub_mul, Matrix.trace_sub, Finset.sum_sub_distrib, mul_sub]
  rfl

/-- The transfer contribution integrates to the corresponding Pauli numerator. -/
private theorem pauli_kick_reading {w : List Photon} {v : List (Point 4)}
    (hw : w.toFinset.Nonempty) (hc : IsCovered v) (he : HasEnds w.toFinset v) {t : Times} (ht :
        t ∈ orth Photon)
    (hProbe : v.count .external = 1) (hKick : v.count .transfer = 1) :
    IsReading t w (fun x => photonWeight t w x * kickProjection (fun P D => contracted v 1 x P D))
      (pauliTransfer v 4 t) := by
  have r₁ := kick_axis_reading hw hc he ht hProbe hKick true
  have r₂ := kick_axis_reading hw hc he ht hProbe hKick false
  refine (r₁.add r₂).congr fun x => ?_
  simp only [kickProjection, LinearMap.coe_mk, AddHom.coe_mk, sum_three, mul_add]

/-- The ways to distribute the mass insertions over the lines. -/
private abbrev choices (w : List Photon) (p : Option ℕ) (j k : ℕ) :=
  Reference.massOrders (markedWord w p) (p.getD (markedWord w p).length) j k

/-- The transfer is `-1/2` before the external vertex and `1/2` behind it. -/
private def kickCoeff (v : List (Point 4)) (g : ℕ) : ℝ :=
  if Point.external ∈ v.take (g + 1) then 1 / 2 else -1 / 2

/-- The same as a complex number. -/
private theorem kickCoeff_coe (v : List (Point 4)) (g : ℕ) :
    (kickCoeff v g : ℂ) = if Point.external ∈ v.take (g + 1) then 1 / 2 else -1 / 2 := by
  unfold kickCoeff
  split <;> push_cast <;> rfl

/-- An inserted transfer point changes only the number of transfer points. -/
private theorem transfer_counts {v : List (Point 4)} (hProbe : v.count .external = 1) (hKick :
    v.count .transfer = 0)
    {g : ℕ} (hg : g < lineCount v) :
    (v.insertIdx (g + 1) .transfer).count .external = 1 ∧ (v.insertIdx (g +
        1) .transfer).count .transfer = 1 := by
  have h : g + 1 ≤ v.length := by
    unfold lineCount at hg
    omega
  simp [insert_counts v (g + 1) h, hProbe, hKick]

/-- Rewrite the zero-transfer reference chain as a sum of contracted words. -/
private theorem chain_fst_words {w : List Photon} (hw : IsIrreducibleWord w.toFinset w)
    (p : Option ℕ) (hp : IsPosition w p) (j k : ℕ) (z : ℝ) (x : PhotonMomenta w) (b : Fin 3) (μ :
        Fin 4) :
    (Reference.electronLine w p j k z x b μ).fst =
      ∑ a ∈ choices w p j k, contracted (insertUnits (markedWord w p) a) z x (gamma μ) 1 := by
  rw [(electronLine_eq_sum_words _ w hw p hp j k z x b μ).1]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  let v := insertUnits (markedWord w p) a
  have he : HasEnds w.toFinset v := (isCovered_hasEnds.1 _ w hw p hp j k a ha).2
  refine Eq.trans ?_ (contracted_no_kick v z x (spread_counts w p a).2 (gamma μ) (gamma b.succ))
  unfold contracted
  exact Finset.sum_congr rfl fun r _ =>
    (mats_euclidean he (fun e =>
        propagator (lineMomentum v z (extendMomenta x) e)) r (gamma μ) (gamma b.succ)).symm

/-- Rewrite the transfer derivative as a sum over words and insertion gaps. -/
private theorem chain_snd_words {w : List Photon} (hw : IsIrreducibleWord w.toFinset w)
    (p : ℕ) (hp : IsPosition w (some p)) (j k : ℕ) (x : PhotonMomenta w) (b : Fin 3) (μ : Fin 4) :
    (Reference.electronLine w (some p) j k 1 x b μ).snd =
      ∑ a ∈ choices w (some p) j k, let v := insertUnits (markedWord w (some p)) a
        ∑ g ∈ Finset.range (lineCount v), (kickCoeff v g : ℂ) •
          contracted (v.insertIdx (g + 1) .transfer) 1 x (gamma μ) (gamma b.succ) := by
  rw [(electronLine_eq_sum_words _ w hw (some p) hp j k 1 x b μ).2 rfl]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  let v := insertUnits (markedWord w (some p)) a
  obtain ⟨hc, he⟩ := isCovered_hasEnds.1 _ w hw (some p) hp j k a ha
  have he' := (isCovered_hasEnds.2 w.toFinset v hc he g (Finset.mem_range.mp hg)).2
  simp only [contracted, Finset.smul_sum, kickCoeff_coe]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_comm]
  congr 1
  exact (mats_euclidean he' _ r (gamma μ) (gamma b.succ)).symm

/-- Sum the one-word readings for the spin-sum projection. -/
private theorem unmagnetic_reading {w : List Photon} (hw : IsIrreducibleWord w.toFinset w)
    (t : Times) (p : Option ℕ) (hp : IsPosition w p) (j k : ℕ) (z : ℝ) (A : List (Point 4) → ℝ)
    (hA : ∀ a ∈ choices w p j k, let v := insertUnits (markedWord w p) a
      IsReading t w (fun x => photonWeight t w x *
        ((sdRestSpinSum * contracted v z x (gamma 0) 1).trace / 4)) (A v)) :
    IsReading t w (Reference.integrand t w p false j k z)
      (∑ a ∈ choices w p j k, A (insertUnits (markedWord w p) a)) := by
  refine (IsReading.sum (choices w p j k) hA).congr fun x => ?_
  simp only [Reference.integrand, Bool.false_eq_true, ite_false, chain_fst_words hw p hp,
    Finset.mul_sum, Matrix.trace_sum, Finset.sum_div]

/-- The units and all permitted transfers in one word give its Pauli reading. -/
private theorem pauli_word_reading {w : List Photon} (hw : w.toFinset.Nonempty)
    {v : List (Point 4)} (hc : IsCovered v) (he : HasEnds w.toFinset v) {t : Times} (ht :
        t ∈ orth Photon)
    (hProbe : v.count .external = 1) (hKick : v.count .transfer = 0) :
    IsReading t w (fun x =>
      (photonWeight t w x * restProjection (fun P => contracted v 1 x P 1) +
        ∑ g ∈ Finset.range (lineCount v), (kickCoeff v g : ℂ) *
          (photonWeight t w x * kickProjection (fun P D => contracted (v.insertIdx (g +
              1) .transfer) 1 x P D))) / 48)
      (pauliReading v 4 t) := by
  have hRest := pauli_rest_reading hw hc he ht hProbe hKick
  have hTransfer (g : ℕ) (hg : g ∈ Finset.range (lineCount v)) :
      IsReading t w (fun x => (kickCoeff v g : ℂ) *
        (photonWeight t w x * kickProjection (fun P D => contracted (v.insertIdx (g +
            1) .transfer) 1 x P D)))
        (kickCoeff v g * pauliTransfer (v.insertIdx (g + 1) .transfer) 4 t) := by
    have hg' := Finset.mem_range.mp hg
    obtain ⟨hCov, hEnds⟩ := isCovered_hasEnds.2 w.toFinset v hc he g hg'
    obtain ⟨hPr, hKi⟩ := transfer_counts hProbe hKick hg'
    exact (pauli_kick_reading hw hCov hEnds ht hPr hKi).scale (kickCoeff v g)
  have h := (hRest.add (IsReading.sum (Finset.range (lineCount v)) hTransfer)).div 48
  simpa only [pauliReading, kickCoeff, show (8 * (4 - 1) * (4 - 2) : ℝ) = 48 by norm_num,
    Complex.ofReal_ofNat] using h

/-- Assemble the magnetic chain from its linear vertex and bilinear transfer derivative. -/
private theorem pauli_bare_reading
    {w : List Photon} (hw : IsIrreducibleWord w.toFinset w) {t : Times} (ht : t ∈ orth Photon)
    (p : ℕ) (hp : IsPosition w (some p)) (j k : ℕ) :
    IsReading t w (Reference.integrand t w (some p) true j k 1)
      (∑ a ∈ choices w (some p) j k, pauliReading (insertUnits (markedWord w (some p)) a) 4 t) := by
  let S := choices w (some p) j k
  let v (a : Fin (markedWord w (some p)).length → Fin 5) := insertUnits (markedWord w (some p)) a
  have hCounts (a : Fin (markedWord w (some p)).length → Fin 5) : (v a).count .external = 1 ∧
      (v a).count .transfer = 0 :=
    spread_counts w (some p) a
  have hRead (a : Fin (markedWord w (some p)).length → Fin 5) (ha : a ∈ S) :=
    pauli_word_reading hw.1 (isCovered_hasEnds.1 _ _ hw _ hp j k a ha).1 (isCovered_hasEnds.1 _ _ hw
        _ hp j k a ha).2 ht
      (hCounts a).1 (hCounts a).2
  refine (IsReading.sum S hRead).congr fun x => ?_
  let V : SeSpinMatrix →ₗ[ℂ] SeSpinMatrix :=
    ∑ a ∈ S, contractedLinear (v a) 1 x .external (hCounts a).1 1 1
  let UAt (a : Fin (markedWord w (some p)).length → Fin 5) (g : ℕ) :
      SeSpinMatrix →ₗ[ℂ] SeSpinMatrix →ₗ[ℂ] SeSpinMatrix :=
    if hg : g < lineCount (v a) then
      (kickCoeff (v a) g : ℂ) • contractedBilinear ((v a).insertIdx (g + 1) .transfer) 1 x
        (transfer_counts (hCounts a).1 (hCounts a).2 hg).1
        (transfer_counts (hCounts a).1 (hCounts a).2 hg).2
    else 0
  let U : SeSpinMatrix →ₗ[ℂ] SeSpinMatrix →ₗ[ℂ] SeSpinMatrix :=
    ∑ a ∈ S, ∑ g ∈ Finset.range (lineCount (v a)), UAt a g
  have hV (P : SeSpinMatrix) : V P = ∑ a ∈ S, contracted (v a) 1 x P 1 := by
    simp only [V, LinearMap.sum_apply, contractedLinear_probe]
  have hU (P D : SeSpinMatrix) : U P D =
      ∑ a ∈ S, ∑ g ∈ Finset.range (lineCount (v a)), (kickCoeff (v a) g : ℂ) •
        contracted ((v a).insertIdx (g + 1) .transfer) 1 x P D := by
    simp only [U, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g hg => ?_
    simp only [UAt, dite_eq_left (Finset.mem_range.mp hg), LinearMap.smul_apply,
        contractedBilinear_apply]
  have hVf : (fun P => V P) = ∑ a ∈ S, (fun P => contracted (v a) 1 x P 1) := by
    funext P
    simp only [Finset.sum_apply, hV]
  have hUf : (fun P D => U P D) =
      ∑ a ∈ S, ∑ g ∈ Finset.range (lineCount (v a)), (kickCoeff (v a) g : ℂ) •
        (fun P D => contracted ((v a).insertIdx (g + 1) .transfer) 1 x P D) := by
    funext P D
    simp only [Finset.sum_apply, Pi.smul_apply, hU]
  have hF (μ : Fin 4) : (Reference.electronLine w (some p) j k 1 x 0 μ).fst = V (gamma μ) :=
    (chain_fst_words hw (some p) hp j k 1 x 0 μ).trans (hV _).symm
  have hD (b : Fin 3) (μ : Fin 4) : (Reference.electronLine w (some p) j k 1 x b μ).snd =
      U (gamma μ) (gamma b.succ) :=
    (chain_snd_words hw p hp j k x b μ).trans (hU _ _).symm
  have hBare : Reference.integrand t w (some p) true j k 1 x =
      photonWeight t w x * seCovPauliValue (fun μ => V (gamma μ)) (fun b μ =>
          U (gamma μ) (gamma b.succ)) := by
    simp only [Reference.integrand, ite_true, hF, hD]
  rw [hBare, pauli_projection V U, hVf, hUf, ← mul_div_assoc]
  rw [← Finset.sum_div]
  simp only [map_sum, map_smul, smul_eq_mul, mul_add, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun g _ => mul_left_comm _ _ _

/-- The full self-energy reading follows by summing over the unit placements. -/
private theorem sigma_reading {w : List Photon} (hw : IsIrreducibleWord w.toFinset w)
    {t : Times} (ht : t ∈ orth Photon) (j : ℕ) (z : ℝ) (hz : |z - 1| < 1 / 32) :
    IsReading t w (Reference.integrand t w none false j 0 z)
      (∑ a ∈ choices w none j 0, massReading (insertUnits (markedWord w none) a) 4 t z) := by
  refine unmagnetic_reading hw t none trivial j 0 z (fun v => massReading v 4 t z) ?_
  intro a ha
  obtain ⟨hc, he⟩ := isCovered_hasEnds.1 _ _ hw none trivial j 0 a ha
  exact eigen_reading hw.1 hc he ht hz (spread_counts w none a).1 (spread_counts w none a).2

/-- The full charge reading uses the same sum with a single marked external vertex. -/
private theorem vertex_charge_reading {w : List Photon}
    (hw : IsIrreducibleWord w.toFinset w) {t : Times} (ht : t ∈ orth Photon) (p : ℕ) (hp :
        IsPosition w (some p)) (j k : ℕ) :
    IsReading t w (Reference.integrand t w (some p) false j k 1)
      (∑ a ∈ choices w (some p) j k, chargeReading (insertUnits (markedWord w (some p)) a) 4 t) :=
          by
  refine unmagnetic_reading hw t (some p) hp j k 1 (fun v => chargeReading v 4 t) ?_
  intro a ha
  obtain ⟨hc, he⟩ := isCovered_hasEnds.1 _ _ hw (some p) hp j k a ha
  exact charge_reading hw.1 hc he ht (spread_counts w (some p) a).1 (spread_counts w (some p) a).2

/-- **At `d = 4` the words by Wick's rule have the values of the reference**, and the momentum
integrals of the reference converge absolutely. -/
theorem reference_agrees_wickWords : Reference.Agrees wickWords := by
  have selfEnergy {t : Times} (ht : t ∈ orth Photon) {w : List Photon} (hw :
      IsIrreducibleWord w.toFinset w)
      (j : ℕ) (z : ℝ) (hz : |z - 1| < 1 / 32) :
      Integrable (Reference.integrand t w none false j 0 z) ∧
        wickWords.selfEnergyAt 4 t w j z = Reference.values.selfEnergyAt 4 t w j z := by
    have h := sigma_reading hw ht j z hz
    exact ⟨h.1, h.2.symm⟩
  have vertex {t : Times} (ht : t ∈ orth Photon) {w : List Photon} (hw :
      IsIrreducibleWord w.toFinset w)
      (p : ℕ) (hp : IsPosition w (some p)) (mag : Bool) (j k : ℕ) :
      Integrable (Reference.integrand t w (some p) mag j k 1) ∧
        wickWords.vertex mag 4 t w p j k = Reference.values.vertex mag 4 t w p j k := by
    cases mag
    · have h := vertex_charge_reading hw ht p hp j k
      exact ⟨h.1, h.2.symm⟩
    · have h := pauli_bare_reading hw ht p hp j k
      exact ⟨h.1, h.2.symm⟩
  constructor
  · intro t ht T w hw
    have hv : IsIrreducibleWord w.toFinset w := hw.2.1.symm ▸ hw
    exact ⟨fun j _ z hz => (selfEnergy ht hv j z hz).1,
      fun p hp mag j k _ => (vertex ht hv p hp mag j k).1⟩
  · intro t ht T w hw
    have hv : IsIrreducibleWord w.toFinset w := hw.2.1.symm ▸ hw
    exact ⟨fun j _ z hz => (selfEnergy ht hv j z hz).2,
      fun p hp mag j k _ => (vertex ht hv p hp mag j k).2⟩

/-- **The momentum integrals of the reference converge absolutely**, for all irreducible words
through
total degree four in photons and mass shifts. -/
theorem reference_isIntegrable : Reference.IsIntegrable := reference_agrees_wickWords.1

/-- **The words by Wick's rule agree with the reference on set 3.** -/
theorem reference_agreesOnSet_wickWords : Reference.AgreesOnSet wickWords 2 :=
  reference_agrees_wickWords.agreesOnSet_two

end

end QED.FourLoop.GroupV.Word

end
