/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordInsertions
public import QED.FourLoop.GroupV.HardLimit.FaceDefinitions
public import QED.FourLoop.GroupV.HardLimit.WardIdentity
public import QED.FourLoop.GroupV.HardLimit.WordLimit

/-!
# The hard limits of the words of a set

`hasHardWordLimits`: if the photons of a set `S` become hard at the same rate, the values of all
words of the self-energies and vertices converge, and the limits are the words in which each hard
block is replaced by its number. The numbers of the hard blocks satisfy the Ward identity.

* `tendsto_scaledWord` gives the limit of one word with given outer factors. The Pauli projection
  is a sum of such words with coefficients (`sumOuterTerms`), and the transfer point is inserted in
  each line.
* On one side of the external vertex there are at most three photons. So a hard block without the
  external vertex has at most five lines (`hasShortCores_selfEnergy`, `hasShortCores_vertex`), and
  the Ward identity `hardNumbers_vertex_eq_neg_vector` is true for it.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor)
open QED.FourLoop.ProperTime (dimBand)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

open WordIntegral

/-! ### The numbers of the hard blocks -/

/-- The hard photons of a block, written as points, are its hard core. -/
private theorem map_hardNames (S : Finset Photon) (B : PhotonWord) :
    (hardNames S B).map Point.photon = hardCore S B := by
  rw [hardNames, List.map_filterMap, hardCore, ← List.filterMap_eq_filter]
  apply List.filterMap_congr
  intro x _
  cases x with
  | photon i => by_cases hi : i ∈ S <;> simp [IsHardPoint, hi, Option.guard]
  | external | unit | transfer => simp [IsHardPoint, Option.guard]

/-- The names of the hard photons and the hard core give the same number of lines. -/
private theorem length_hardNames_sub_one (S : Finset Photon) (B : PhotonWord) :
    (hardNames S B).length - 1 = lineCount (hardCore S B) := by
  rw [lineCount, ← map_hardNames, List.length_map]

/-- The photons of an irreducible word, written as points, are a hard word. -/
private theorem isHardWord_map_photon {T : Finset Photon} {w : List Photon}
    (hw : IsIrreducibleWord T w) : IsHardWord (w.map Point.photon) := by
  obtain ⟨hT, hset, hends, hcuts⟩ := hw
  have hcount (u : List Photon) (i : Photon) : (u.map Point.photon).count (.photon i) = u.count i :=
    List.count_map_of_injective u Point.photon (fun _ _ h => Point.photon.inj h) i
  have hphotons : photonsOf (w.map Point.photon) = T := by
    ext i
    simp only [photonsOf, Finset.mem_filter, Finset.mem_univ, true_and, ← List.count_pos_iff,
        hcount]
    simp only [List.count_pos_iff, ← List.mem_toFinset, hset]
  obtain ⟨i, hi⟩ := hT
  have hi' : i ∈ photonsOf (w.map Point.photon) := hphotons.symm ▸ hi
  have hm : Point.photon i ∈ w.map Point.photon := (Finset.mem_filter.mp hi').2
  refine ⟨⟨List.ne_nil_of_mem hm, ?_, ?_⟩, ⟨i, hi'⟩, ?_⟩
  · intro j
    rw [hcount]
    by_cases hj : j ∈ T
    · exact Or.inr (hends j hj)
    · exact Or.inl (List.count_eq_zero.mpr fun h => hj (hset ▸ List.mem_toFinset.mpr h))
  · intro e he
    have he' : e + 1 < w.length := by simp only [lineCount, List.length_map] at he; omega
    obtain ⟨j, _, h⟩ := hcuts (e + 1) (by omega) he'
    exact ⟨j, by simp [photonsOver, ← List.map_take, hcount, h]⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨j, rfl⟩

/-- The numbers of the hard blocks (`hardNumbers`) as functions of the names of the photons. -/
private def blockNumbers (d : ℝ) (t : Times) : BlockNumbers where
  a w e := (hardNumbers d t).a (w.map Point.photon) e
  b w e := (hardNumbers d t).b (w.map Point.photon) e
  g w e := (hardNumbers d t).g (w.map Point.photon) e
  v w e := (hardNumbers d t).v (w.map Point.photon) e

/-- The Ward identity for a hard word with at most five lines. -/
private theorem vertexNumber_eq_neg {d : ℝ} {t : Times} (hd : d ∈ dimBand) (ht : t ∈ orth Photon)
    {B : PhotonWord} (hB : IsHardWord B) (hN : lineCount B ≤ 5) {e : ℕ} (he : e < lineCount B) :
    (hardNumbers d t).v B e = -(hardNumbers d t).a B e :=
  (hardNumbers_vertex_eq_neg_vector B hB hN d hd t ht e he).2.2.2.2

/-- The length of an irreducible word. -/
private theorem length_eq_two_mul_card {T : Finset Photon} {w : List Photon}
    (hw : IsIrreducibleWord T w) :
    w.length = 2 * T.card := by
  rw [← List.sum_toFinset_count_eq_length w, hw.2.1]
  calc
    _ = ∑ _ ∈ T, (2 : ℕ) := Finset.sum_congr rfl hw.2.2.1
    _ = 2 * T.card := by simp [Nat.mul_comm]

/-- The numbers of the hard blocks satisfy the Ward identity. -/
private theorem hasWardIdentity_blockNumbers {d : ℝ} {t : Times} (hd : d ∈ dimBand)
    (ht : t ∈ orth Photon) : HasWardIdentity (blockNumbers d t) := by
  intro T w hw hT e he
  have hlen := length_eq_two_mul_card hw
  have hN : lineCount (w.map Point.photon) ≤ 5 := by
    simp only [lineCount, List.length_map]; omega
  have he' : e < lineCount (w.map Point.photon) := by
    simp only [lineCount, List.length_map]; omega
  simpa only [blockNumbers, Complex.ofReal_neg] using
    congrArg Complex.ofReal (vertexNumber_eq_neg hd ht (isHardWord_map_photon hw) hN he')

/-- The sum of the numbers `a` over the lines of a hard block. -/
private theorem sumOverLines_vector (S : Finset Photon) (B : PhotonWord) (d : ℝ) (t : Times) :
    sumOverLines (blockNumbers d t).a (hardNames S B) =
      (lineTotal (hardNumbers d t).a (hardCore S B) : ℂ) := by
  simp only [sumOverLines, lineTotal, length_hardNames_sub_one, blockNumbers, map_hardNames,
    Complex.ofReal_sum]

/-- The sum of the numbers `b` over the lines of a hard block. -/
private theorem sumOverLines_scalar (S : Finset Photon) (B : PhotonWord) (d : ℝ) (t : Times) :
    sumOverLines (blockNumbers d t).b (hardNames S B) =
      (lineTotal (hardNumbers d t).b (hardCore S B) : ℂ) := by
  simp only [sumOverLines, lineTotal, length_hardNames_sub_one, blockNumbers, map_hardNames,
    Complex.ofReal_sum]

/-! ### The words after their hard blocks are replaced -/

/-- The rule for the replacement of a block is the same for the real numbers and for the complex
numbers. -/
private theorem blockReplacements_eq {d : ℝ} {t : Times} (hd : d ∈ dimBand) (ht : t ∈ orth Photon)
    {S : Finset Photon} {v B : PhotonWord} (hv : IsClosedCovered v) (hcores : HasShortCores 5 S v)
    (hB : B ∈ hardBlocks S v) :
    blockReplacements (blockNumbers d t) S B =
      (replaceHardBlock (hardNumbers d t) S B).map (fun x => ((x.1 : ℂ), x.2)) := by
  by_cases hlen : B.length = 1
  · simp [blockReplacements, replaceHardBlock, hlen]
  have hV {x : Point 4} (hx : loosePoints S B = [x]) (hne : x ≠ .external) :
      (blockNumbers d t).v (hardNames S B) (loosePosition S B) =
        ((-(hardNumbers d t).a (hardCore S B) (loosePosition S B) : ℝ) : ℂ) := by
    have hN : lineCount (hardCore S B) ≤ 5 := by
      apply hcores B hB
      apply List.count_eq_zero.mpr
      intro hm
      have h : Point.external ∈ loosePoints S B :=
        List.mem_filter.mpr ⟨hm, by simp [IsHardPoint]⟩
      rw [hx, List.mem_singleton] at h
      exact hne h.symm
    simpa only [blockNumbers, map_hardNames] using
      congrArg Complex.ofReal (vertexNumber_eq_neg hd ht (isHardWord_hardCore hv hB hlen) hN
        (eq_insertPoint_of_loosePoints hv hB hlen hx).1)
  simp only [blockReplacements, replaceHardBlock, ite_eq_right hlen]
  cases h : loosePoints S B with
  | nil =>
    simp only [sumOverLines_vector, sumOverLines_scalar, List.map_cons, List.map_nil,
      Complex.ofReal_add]
  | cons x xs =>
    cases xs with
    | nil =>
      cases x with
      | photon i => simp only [List.map_cons, List.map_nil, hV h (by simp)]
      | transfer => simp only [List.map_cons, List.map_nil, hV h (by simp)]
      | external | unit => simp only [blockNumbers, map_hardNames, List.map_cons, List.map_nil]
    | cons y ys => cases x <;> rfl

/-- The sum over the replacements of all blocks, with the sum for the first block outside. -/
private theorem sum_replaceBlocks_cons (D : HardNumbers) (S : Finset Photon) (F : PhotonWord → ℝ)
    (B : PhotonWord) (bs : List PhotonWord) :
    ((replaceBlocks D S (B :: bs)).map (fun x => x.1 * F x.2)).sum =
      ((replaceHardBlock D S B).map (fun x =>
        x.1 * ((replaceBlocks D S bs).map (fun y => y.1 * F (x.2 ++ y.2))).sum)).sum := by
  rw [replaceBlocks, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_def, List.map_map, ← List.sum_map_mul_left, mul_assoc]

/-- If the rules agree for every block, the values after all replacements agree. -/
private theorem contractBlocks_eq_sum {D : BlockNumbers} {R : HardNumbers} {S : Finset Photon}
    {bs : List PhotonWord}
    (h : ∀ B ∈ bs, blockReplacements D S B = (replaceHardBlock R S B).map (fun x =>
        ((x.1 : ℂ), x.2)))
    (F : PhotonWord → ℝ) :
    contractBlocks D S (fun x => (F x : ℂ)) bs =
      (((replaceBlocks R S bs).map (fun x => x.1 * F x.2)).sum : ℝ) := by
  induction bs generalizing F with
  | nil => simp [contractBlocks, replaceBlocks]
  | cons B bs ih =>
    rw [contractBlocks, h B (List.mem_cons_self), sum_replaceBlocks_cons]
    change _ = Complex.ofRealHom _
    rw [map_list_sum]
    simp only [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_mul,
      ih (fun C hC => h C (List.mem_cons_of_mem _ hC))]

/-- The value of a word after its hard blocks are replaced is its hard limit. -/
private theorem contractBlocks_eq_hardLimitValue {d : ℝ} {t : Times} (hd : d ∈ dimBand)
    (ht : t ∈ orth Photon) {S : Finset Photon} {v : PhotonWord} (hv : IsClosedCovered v)
    (hcores : HasShortCores 5 S v) (F : PhotonWord → ℝ) :
    contractBlocks (blockNumbers d t) S (fun w => (F w : ℂ)) (blocksFrom S [] [] v) =
      (hardLimitValue (hardNumbers d t) S F v : ℂ) :=
  contractBlocks_eq_sum (fun _ hB => blockReplacements_eq hd ht hv hcores hB) F

/-- The value of a self-energy word without hard photons, times its photon parameters. -/
private def slowSelfEnergy (d : ℝ) (t : Times) (w : PhotonWord) : ℝ :=
  (∏ i ∈ photonsOf w, t i) * massReading w d t 1

/-- The self-energy word after its hard blocks are replaced is its hard limit. -/
private theorem reducedSelfEnergyWord_eq {d : ℝ} {t : Times} (hd : d ∈ dimBand)
    (ht : t ∈ orth Photon) {S : Finset Photon} {v : PhotonWord} (hv : IsClosedCovered v)
    (hcores : HasShortCores 5 S v) :
    reducedSelfEnergyWord (blockNumbers d t) S (slowWordValues d t) v =
      (hardLimitAtRest (hardNumbers d t) S (slowSelfEnergy d t) v : ℂ) := by
  have h (w : PhotonWord) : hardBlocks S w = blocksFrom S [] [] w := rfl
  unfold reducedSelfEnergyWord hardLimitAtRest
  simp only [← h]
  split_ifs
  · cases loosePoints S v with
    | nil => simp only [sumOverLines_vector, sumOverLines_scalar, Complex.ofReal_add]
    | cons x xs =>
      cases xs with
      | nil => cases x <;> simp [blockNumbers, map_hardNames]
      | cons y ys => cases x <;> rfl
  · exact contractBlocks_eq_hardLimitValue hd ht hv hcores (slowSelfEnergy d t)

/-! ### Words with unit points and a transfer point -/

/-- The letter of a marked word at a point: a photon or the external vertex. Unit points and
transfer points have none. -/
private def markAt : Point 4 → Option (Option Photon)
  | .photon i => some (some i)
  | .external => some none
  | _ => none

/-- Without the unit points the word is the marked word. -/
private theorem filterMap_markAt_insertUnits (l : List (Option Photon)) (a : Fin l.length → Fin 5) :
    (insertUnits l a).filterMap markAt = l := by
  have h (x : Option Photon) (n : ℕ) :
      (Point.ofMark x :: List.replicate n Point.unit).filterMap markAt = [x] := by
    have hn : (List.replicate n Point.unit).filterMap markAt = [] :=
      List.filterMap_replicate_of_none rfl
    cases x <;> simp [Point.ofMark, markAt, hn]
  rw [insertUnits, List.filterMap_flatten, List.map_ofFn]
  change (List.ofFn fun i : Fin l.length =>
    (Point.ofMark (l.get i) :: List.replicate (a i).val Point.unit).filterMap markAt).flatten = l
  simp only [h]
  rw [List.ofFn_comp' l.get (fun x : Option Photon => [x]), List.ofFn_get,
    ← List.flatMap_def, List.flatMap_singleton']

/-- A letter occurs in the marked word as often as its point in the word. -/
private theorem count_filterMap_markAt (v : PhotonWord) (x : Option Photon) :
    (v.filterMap markAt).count x = v.count (Point.ofMark x) := by
  rw [List.count_filterMap, List.count_eq_countP]
  apply List.countP_congr
  intro y _
  cases x <;> cases y <;> simp [Point.ofMark, markAt]

/-- A word with unit points has no transfer point. -/
private theorem count_transfer_insertUnits (l : List (Option Photon)) (a : Fin l.length → Fin 5) :
    (insertUnits l a).count .transfer = 0 := by
  apply List.count_eq_zero.mpr
  simp only [insertUnits, List.mem_flatten, List.mem_ofFn, exists_exists_eq_and, List.mem_cons,
    List.mem_replicate]
  rintro ⟨i, h | ⟨_, h⟩⟩
  · have hne (x : Option Photon) : Point.transfer ≠ Point.ofMark x := by
      cases x <;> simp [Point.ofMark]
    exact hne (l.get i) h
  · cases h

/-- A transfer point does not change the letters. -/
private theorem filterMap_markAt_insertIdx (v : PhotonWord) (n : ℕ) :
    (v.insertIdx n .transfer).filterMap markAt = v.filterMap markAt := by
  induction v generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih => cases n <;> simp [List.insertIdx_succ_cons, List.filterMap_cons, markAt, ih]

/-- The length and the number of transfer points after a transfer point is inserted. -/
private theorem length_count_insertPoint (v : PhotonWord) {e : ℕ} (he : e < lineCount v) :
    (insertPoint .transfer v e).length = v.length + 1 ∧
      (insertPoint .transfer v e).count .transfer = v.count .transfer + 1 := by
  have hi : e + 1 ≤ v.length := by unfold lineCount at he; omega
  refine ⟨List.length_insertIdx_of_le_length hi _, ?_⟩
  simpa only [insertPoint, List.count_cons, beq_self_eq_true, ite_true] using
    (List.perm_insertIdx Point.transfer v hi).count_eq (a := Point.transfer)

/-- The length of a marked word, and the number of its external vertices. -/
private theorem length_count_markedWord (w : List Photon) (p : Option ℕ) :
    (markedWord w p).length = w.length + (if p.isSome then 1 else 0) ∧
      (markedWord w p).count none = if p.isSome then 1 else 0 := by
  cases p with
  | none => simp [markedWord, List.count_eq_zero]
  | some j =>
    have hlen := congrArg List.length (List.take_append_drop j w)
    simp only [List.length_append] at hlen
    have hn (u : List Photon) : (u.map some).count none = 0 := by simp [List.count_eq_zero]
    constructor
    · simp only [markedWord, List.length_append, List.length_map, List.length_singleton,
        Option.isSome_some, ite_true]
      omega
    · simp only [markedWord, List.count_append, List.count_cons, List.count_nil, hn,
        beq_self_eq_true, Option.isSome_some, ite_true, zero_add, add_zero]

/-- The length of a word with unit points of the total orders `j` and `k`. -/
private theorem length_insertUnits {l : List (Option Photon)} {p j k : ℕ} {a : Fin l.length → Fin 5}
    (ha : a ∈ Reference.massOrders l p j k) : (insertUnits l a).length = l.length + (j + k) := by
  obtain ⟨_, hj, hk⟩ := (Finset.mem_filter.mp ha).2
  have hsum : ∑ i, (a i).val = j + k := by
    rw [← hj, ← hk, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : i.val < p
      · simp [h, Nat.not_le.mpr h]
      · simp [h, Nat.le_of_not_gt h]
  rw [insertUnits, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simp [Finset.sum_add_distrib, Nat.add_comm, hsum]

/-- If each photon of `T` has two ends in the word and the others have none, the photons of the word
are `T`. -/
private theorem photonsOf_eq_of_hasEnds {T : Finset Photon} {v : PhotonWord} (h : HasEnds T v) :
    photonsOf v = T := by
  ext i
  simp only [photonsOf, Finset.mem_filter, Finset.mem_univ, true_and, ← List.count_pos_iff, h i]
  by_cases hi : i ∈ T <;> simp [hi]

/-- A covered word with both ends of the photons of a nonempty set satisfies the conditions on the
photons. -/
private theorem isClosedCovered_of_hasEnds {T : Finset Photon} {v : PhotonWord} (hT : T.Nonempty)
    (hc : IsCovered v) (he : HasEnds T v) : IsClosedCovered v := by
  obtain ⟨i, hi⟩ := hT
  have hp : i ∈ photonsOf v := (photonsOf_eq_of_hasEnds he).symm ▸ hi
  refine ⟨List.ne_nil_of_mem (Finset.mem_filter.mp hp).2, fun j => ?_, hc⟩
  by_cases hj : j ∈ T <;> simp [he j, hj]

/-! ### The hard blocks have at most five lines -/

/-- On one side there are at most three photons. -/
private theorem sideCount_le_three {s : SetIndex} {c : Sides} (hc : IsInSet s c) {a : Side}
    (ha : a = Side.before ∨ a = Side.after) : sideCount c a Finset.univ ≤ 3 := by
  have hs : (setType s).2.2 ≤ 3 := by fin_cases s <;> decide
  have hm := congrArg (fun q : ℕ × ℕ × ℕ => q.2.2) hc
  change max (sideCount c Side.before Finset.univ) (sideCount c Side.after Finset.univ) =
    (setType s).2.2 at hm
  rcases ha with rfl | rfl <;> omega

/-- If the hard photons of a block have one side, the hard core has at most five lines: there are at
most three photons with two ends each. -/
private theorem lineCount_hardCore_le {c : Sides} {a : Side} {S : Finset Photon}
    {B v : PhotonWord} (hv : IsClosedCovered v) (hB : B ∈ hardBlocks S v)
    (hm : sideCount c a Finset.univ ≤ 3) (hmono : ∀ i ∈ S, Point.photon i ∈ B → c i = a) :
    lineCount (hardCore S B) ≤ 5 := by
  let C := hardCore S B
  let names := (Finset.univ : Finset Photon).filter (fun i => c i = a)
  have hname (x : Point 4) (hx : x ∈ C) : ∃ i ∈ S, Point.photon i ∈ B ∧ x = Point.photon i := by
    obtain ⟨hmem, hhard⟩ := List.mem_filter.mp hx
    obtain ⟨i, hi, rfl⟩ := of_decide_eq_true hhard
    exact ⟨i, hi, hmem, rfl⟩
  have hsub : C.toFinset ⊆ names.image Point.photon := by
    intro x hx
    obtain ⟨i, hi, hmem, rfl⟩ := hname x (List.mem_toFinset.mp hx)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono i hi hmem⟩)
  have hcard : C.toFinset.card ≤ names.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hlen : C.length ≤ 2 * C.toFinset.card := by
    rw [← List.sum_toFinset_count_eq_length C]
    calc
      _ ≤ ∑ _ ∈ C.toFinset, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨i, hi, _, rfl⟩ := hname x (List.mem_toFinset.mp hx)
        change (hardCore S B).count (.photon i) ≤ 2
        rw [count_hardCore hi B]
        rcases count_hardPhoton_of_mem_hardBlocks hv hB hi with h | h <;> omega
      _ = _ := by simp [Nat.mul_comm]
  change names.card ≤ 3 at hm
  change C.length - 1 ≤ 5
  omega

/-- A hard block is a part of the word without gaps. -/
private theorem isInfix_of_mem_hardBlocks {S : Finset Photon} {v B : PhotonWord}
    (hB : B ∈ hardBlocks S v) : B <:+: v := by
  simpa only [flatten_hardBlocks] using List.infix_of_mem_flatten hB

/-- The photons of a self-energy word have one side, so its hard blocks have at most five lines. -/
private theorem hasShortCores_selfEnergy {S T : Finset Photon} {v : PhotonWord} {c : Sides}
    {a : Side} (hv : IsClosedCovered v) (hT : photonsOf v = T) (hm : sideCount c a Finset.univ ≤ 3)
    (hmono : ∀ i ∈ T, c i = a) : HasShortCores 5 S v := by
  intro B hB _
  apply lineCount_hardCore_le hv hB hm
  intro i _ hi
  apply hmono i
  rw [← hT]
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (isInfix_of_mem_hardBlocks hB).sublist.subset hi⟩

/-- A part of a list without the element `x` lies before `x` or behind it. -/
private theorem infix_left_or_right {α : Type*} {u l r : List α} {x : α}
    (h : u <:+: l ++ x :: r) (hx : x ∉ u) : u <:+: l ∨ u <:+: r := by
  have hempty {b : List α} (hb : b <+: x :: r) (hn : x ∉ b) : b = [] := by
    rcases List.prefix_cons_iff.mp hb with h | ⟨_, rfl, _⟩
    · exact h
    · exact False.elim (hn (by simp))
  rcases List.infix_append_iff_ne_nil.mp h with hl | hr | ⟨a, b, _, hne, rfl, _, hb⟩
  · exact Or.inl hl
  · rcases List.infix_cons_iff.mp hr with hu | hr
    · exact Or.inl ((hempty hu hx).symm ▸ List.nil_infix)
    · exact Or.inr hr
  · exact False.elim (hne (hempty hb fun hm => hx (List.mem_append_right _ hm)))

/-- A photon with both ends before the external vertex has the side `before`. -/
private theorem sidesAt_eq_before {w : List Photon} {p : ℕ} {i : Photon}
    (h : 2 ≤ (w.take p).count i) : sidesAt w p i = Side.before := by
  unfold sidesAt
  generalize (w.take p).count i = n at h ⊢
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  have hn : n = k + 2 := by omega
  rw [hn]
  rfl

/-- A photon with both ends behind the external vertex has the side `after`. -/
private theorem sidesAt_eq_after {w : List Photon} {p : ℕ} {i : Photon}
    (hcount : w.count i = 2) (h : 2 ≤ (w.drop p).count i) : sidesAt w p i = Side.after := by
  have hp := congrArg (List.count i) (List.take_append_drop p w)
  rw [List.count_append, hcount] at hp
  have hh : (w.take p).count i = 0 := by omega
  simp [sidesAt, hh]

/-- A hard block of a vertex word without the external vertex lies on one side of it, so it has at
most five lines. -/
private theorem hasShortCores_vertex {S T : Finset Photon} {v : PhotonWord} {c : Sides}
    {w : List Photon} {p : ℕ} (hv : IsClosedCovered v) (hT : photonsOf v = T)
    (hw : IsIrreducibleWord T w) (hread : v.filterMap markAt = markedWord w (some p))
    (hsides : ∀ i ∈ T, c i = sidesAt w p i)
    (hm : ∀ a, a = Side.before ∨ a = Side.after → sideCount c a Finset.univ ≤ 3) :
    HasShortCores 5 S v := by
  intro B hB hext
  have hnone : none ∉ B.filterMap markAt :=
    List.count_eq_zero.mp (by simpa only [count_filterMap_markAt, Point.ofMark] using hext)
  have hin := (isInfix_of_mem_hardBlocks hB).filterMap markAt
  rw [hread, markedWord, List.append_assoc, List.singleton_append] at hin
  have hmemT (i : Photon) (hi : Point.photon i ∈ B) : i ∈ T := by
    rw [← hT]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isInfix_of_mem_hardBlocks hB).sublist.subset hi⟩
  have hend {u : List Photon} (hu : B.filterMap markAt <:+: u.map some)
      (i : Photon) (hi : i ∈ S) (hmem : Point.photon i ∈ B) : 2 ≤ u.count i := by
    have h := hu.count_le (some i)
    have hpos := List.count_pos_iff.mpr hmem
    have hfull : B.count (.photon i) = 2 := by
      have := count_hardPhoton_of_mem_hardBlocks hv hB hi
      omega
    simpa only [count_filterMap_markAt, Point.ofMark, hfull, List.count_map_of_injective u some
      (Option.some_injective Photon) i] using h
  rcases infix_left_or_right hin hnone with hl | hr
  · exact lineCount_hardCore_le hv hB (hm Side.before (Or.inl rfl)) fun i hi hb =>
      (hsides i (hmemT i hb)).trans (sidesAt_eq_before (hend hl i hi hb))
  · exact lineCount_hardCore_le hv hB (hm Side.after (Or.inr rfl)) fun i hi hb =>
      (hsides i (hmemT i hb)).trans (sidesAt_eq_after (hw.2.2.1 i (hmemT i hb)) (hend hr i hi hb))

/-! ### The projections as sums of traces -/

/-- The value `P` of a word with the photons `T`, times the photon parameters and the power of the
scale `τ`, when the photons of `S` are hard. -/
private def scaledValue (S : Finset Photon) (d : ℝ) (t : Times) (T : Finset Photon)
    (P : Times → ℝ) (τ : ℝ) : ℝ :=
  scaleWeight true d τ S T * ((∏ i ∈ T, rescaledTimes true S τ t i) * P (rescaledTimes true S τ t))

/-- A term of a projection: the coefficient, the outer factors and the letter of the transfer point.
-/
private abbrev OuterTerm := ℝ × List (Factor ℝ) × Letter ℝ

/-- The terms of `pauliRest`. -/
private def restOuterTerms (d : ℝ) : List OuterTerm :=
  ([.idx 1, .vec 1] : List (Letter ℝ)).flatMap (fun a =>
    [(1 / 2, [restFactor, externalFactor, .site a, .site a], a),
     (-1 / 2, [restFactor, .site a, externalFactor, .site a], a),
     (-1 / 2, [.site a, externalFactor, .site a, restFactor], a),
     (1 / 2, [.site a, .site a, externalFactor, restFactor], a)]) ++
    [((d - 1) ^ 2, [restFactor, externalFactor, restFactor], .idx 1)]

/-- The terms of `pauliTransfer`. -/
private def transferOuterTerms : List OuterTerm :=
  ([.idx 1, .vec 1] : List (Letter ℝ)).flatMap fun a =>
    [(1, [restFactor, .site a, externalFactor, restFactor], a),
     (-1, [restFactor, externalFactor, .site a, restFactor], a)]

/-- The sum of the terms of a projection, for a function `f` of the outer factors and the letter. -/
private def sumOuterTerms (terms : List OuterTerm) (f : List (Factor ℝ) → Letter ℝ → ℝ) : ℝ :=
  (terms.map fun x => x.1 * f x.2.1 x.2.2).sum

/-- The terms `restOuterTerms` give `pauliRest`. -/
private theorem sumOuterTerms_rest (d : ℝ) (w : PhotonWord) (t : Times) :
    sumOuterTerms (restOuterTerms d)
      (fun F a => wordIntegral w d t 1 F (.idx 0) a) = pauliRest w d t := by
  simp only [sumOuterTerms, restOuterTerms, pauliRest, spatialSum, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The terms `transferOuterTerms` give `pauliTransfer`. -/
private theorem sumOuterTerms_transfer (d : ℝ) (w : PhotonWord) (t : Times) :
    sumOuterTerms transferOuterTerms
      (fun F a => wordIntegral w d t 1 F (.idx 0) a) = pauliTransfer w d t := by
  simp only [sumOuterTerms, transferOuterTerms, pauliTransfer, spatialSum, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The terms of `pauliRest` have the outer factors for a word without transfer point. -/
private theorem isOuterFactor_rest {v : PhotonWord} {d : ℝ} (hpv : v.count .external = 1)
    (hk : v.count .transfer = 0) : ∀ x ∈ restOuterTerms d, IsOuterFactor v x.2.1 x.2.2 := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
    have hletter : a = .idx 1 ∨ a = .vec 1 := by simpa using ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact ⟨hletter, hpv, Or.inl ⟨hk, by simp [restOuterFactors]⟩⟩
  · obtain rfl := List.mem_singleton.mp hx
    exact ⟨Or.inl rfl, hpv, Or.inl ⟨hk, by simp [restOuterFactors]⟩⟩

/-- The terms of `pauliTransfer` have the outer factors for a word with a transfer point. -/
private theorem isOuterFactor_transfer {v : PhotonWord} (hpv : v.count .external = 1)
    (hk : v.count .transfer = 1) : ∀ x ∈ transferOuterTerms, IsOuterFactor v x.2.1 x.2.2 := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  have hletter : a = .idx 1 ∨ a = .vec 1 := by simpa using ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact ⟨hletter, hpv, Or.inr ⟨hk, by simp [transferOuterFactors]⟩⟩

/-- A common factor of the terms. -/
private theorem sumOuterTerms_const_mul (terms : List OuterTerm) (b : ℝ)
    (f : List (Factor ℝ) → Letter ℝ → ℝ) :
    sumOuterTerms terms (fun F a => b * f F a) = b * sumOuterTerms terms f := by
  unfold sumOuterTerms
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun x _ => mul_left_comm _ _ _)

/-- The hard limit is linear in the values of the words without hard photons. -/
private theorem hardLimitValue_mul_add (D : HardNumbers) (S : Finset Photon) (v : PhotonWord)
    (b : ℝ) (f g : PhotonWord → ℝ) :
    hardLimitValue D S (fun w => b * f w + g w) v =
      b * hardLimitValue D S f v + hardLimitValue D S g v := by
  unfold hardLimitValue
  simp_rw [mul_add, List.sum_map_add, ← List.sum_map_mul_left]
  apply congrArg (fun z => z + _)
  exact congrArg List.sum (List.map_congr_left fun x _ => mul_left_comm _ _ _)

/-- The sum over the terms of a projection commutes with the hard limit. -/
private theorem sumOuterTerms_hardLimitValue (D : HardNumbers) (S : Finset Photon) (v : PhotonWord)
    (terms : List OuterTerm) (f : PhotonWord → List (Factor ℝ) → Letter ℝ → ℝ) :
    sumOuterTerms terms (fun F a => hardLimitValue D S (fun w => f w F a) v) =
      hardLimitValue D S (fun w => sumOuterTerms terms (f w)) v := by
  induction terms with
  | nil => simp [sumOuterTerms, hardLimitValue]
  | cons x xs ih =>
    simp only [sumOuterTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [hardLimitValue_mul_add, ih]

/-- **The hard limit of a projection** `P`, from the limits for each of its terms. -/
private theorem tendsto_sumOuterTerms {S : Finset Photon} {v : PhotonWord} {d : ℝ} {t : Times}
    {pr : Letter ℝ} {terms : List OuterTerm} (q : ℝ) (P : PhotonWord → Times → ℝ)
    (hP : ∀ w u, sumOuterTerms terms (fun F a => wordIntegral w d u 1 F pr a) = P w u)
    (h : ∀ x ∈ terms, Tendsto (scaledWord S v d t x.2.1 pr x.2.2) (𝓝[>] 0)
        (𝓝 (hardLimitValue (hardNumbers d t) S (slowValue d t x.2.1 pr x.2.2) v))) :
    Tendsto (scaledValue S d t (photonsOf v) (fun u => P v u / q)) (𝓝[>] 0)
      (𝓝 (hardLimitValue (hardNumbers d t) S
        (fun w => (∏ i ∈ photonsOf w, t i) * P w t / q) v)) := by
  have hsum := tendsto_list_sum terms (fun x hx => (h x hx).const_mul x.1)
  change Tendsto (fun τ => sumOuterTerms terms (fun F a => scaledWord S v d t F pr a τ))
    (𝓝[>] 0) (𝓝 (sumOuterTerms terms (fun F a =>
      hardLimitValue (hardNumbers d t) S (slowValue d t F pr a) v))) at hsum
  have hdiv := hsum.div_const q
  rw [sumOuterTerms_hardLimitValue, ← hardLimitValue_div] at hdiv
  change Tendsto (fun τ => scaledValue S d t (photonsOf v) (fun u => P v u / q) τ) _ _
  simpa only [scaledValue, scaledWord, slowValue, sumOuterTerms_const_mul, hP,
    mul_div_assoc] using hdiv

/-- The hard limit of the charge of a word. -/
private theorem tendsto_scaledValue_charge {S : Finset Photon} {v : PhotonWord} {d : ℝ} {t : Times}
    (h : Tendsto (scaledWord S v d t [restFactor] (.vec 1) (.idx 1)) (𝓝[>] 0)
        (𝓝 (hardLimitValue (hardNumbers d t) S (slowValue d t [restFactor] (.vec 1) (.idx 1)) v))) :
    Tendsto (scaledValue S d t (photonsOf v) (fun u => chargeReading v d u)) (𝓝[>] 0)
      (𝓝 (hardLimitValue (hardNumbers d t) S (fun w => (∏ i ∈ photonsOf w, t i) * chargeReading w d
          t) v)) := by
  have h' := tendsto_sumOuterTerms (S := S) (v := v) (t := t) (d := d) (pr := .vec 1)
    (terms := [(-1, [restFactor], .idx 1)]) 4
    (fun w u => -wordIntegral w d u 1 [restFactor] (.vec 1) (.idx 1))
    (fun _ _ => by simp [sumOuterTerms])
    (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact h)
  simpa only [chargeReading, mul_div_assoc] using h'

/-- The hard limit of the Pauli reading, from the limits at transfer zero and with a transfer point
in each line. -/
private theorem tendsto_scaledValue_pauli {S T : Finset Photon} {v : PhotonWord} {d : ℝ}
    {t : Times} {r : ℝ} {K : ℕ → ℝ}
    (hr : Tendsto (scaledValue S d t T (fun u => pauliRest v d u / (8 * (d - 1) * (d - 2))))
      (𝓝[>] 0) (𝓝 r))
    (hk : ∀ g ∈ Finset.range (lineCount v), Tendsto (scaledValue S d t T
      (fun u => pauliTransfer (insertPoint .transfer v g) d u / (8 * (d - 1) * (d - 2))))
      (𝓝[>] 0) (𝓝 (K g))) :
    Tendsto (scaledValue S d t T (pauliReading v d)) (𝓝[>] 0)
      (𝓝 (r + ∑ g ∈ Finset.range (lineCount v),
        (if Point.external ∈ v.take (g + 1) then 1 / 2 else -1 / 2) * K g)) := by
  have hsum := tendsto_finsetSum (Finset.range (lineCount v)) fun g hg =>
    (hk g hg).const_mul (if Point.external ∈ v.take (g + 1) then 1 / 2 else -1 / 2)
  refine (hr.add hsum).congr' (Filter.Eventually.of_forall fun τ => ?_)
  simp only [scaledValue, pauliReading, insertPoint, div_eq_mul_inv, add_mul, mul_add,
      Finset.sum_mul,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun g _ => by ring

/-! ### The limits of the words -/

/-- The conditions of `tendsto_scaledWord` for a word with the photons `T`. -/
private structure HasLimitConditions (S T : Finset Photon) (v : PhotonWord) : Prop where
  /-- Each photon has two ends or none, and each line has a photon over it. -/
  closedCovered : IsClosedCovered v
  /-- With one more line for each photon that is missing in the word there are at most nine. -/
  fewLines : HasFewLines v
  /-- The photons of the word are `T`. -/
  photons : photonsOf v = T
  /-- The hard blocks have at most five lines. -/
  shortCores : HasShortCores 5 S v

/-- The value of a vertex word at transfer zero, for a word without hard photons. -/
private def slowRest (d : ℝ) (t : Times) (w : PhotonWord) : ℝ :=
  (∏ i ∈ photonsOf w, t i) * pauliRest w d t / (8 * (d - 1) * (d - 2))

/-- The value of a vertex word linear in the transfer, for a word without hard photons. -/
private def slowTransfer (d : ℝ) (t : Times) (w : PhotonWord) : ℝ :=
  (∏ i ∈ photonsOf w, t i) * pauliTransfer w d t / (8 * (d - 1) * (d - 2))

/-- **The hard limit of a self-energy word** with unit points. -/
private theorem tendsto_selfEnergyWord {S T : Finset Photon} {c : Sides} {b : Side}
    {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon) {w : List Photon}
    (hw : IsIrreducibleWord T w) (hmono : ∀ i ∈ T, c i = b) (hm : sideCount c b Finset.univ ≤ 3)
    {j : ℕ} (hbudget : T.card + j ≤ 3) {a : Fin (markedWord w none).length → Fin 5}
    (ha : a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0) :
    let v := insertUnits (markedWord w none) a
    Tendsto (fun τ => (scaledValue S d t T (fun u => massReading v d u 1) τ : ℂ))
      (𝓝[>] 0) (𝓝 (reducedSelfEnergyWord (blockNumbers d t) S (slowWordValues d t) v)) := by
  intro v
  obtain ⟨hCov, hEnds⟩ := isCovered_hasEnds.1 T w hw none trivial j 0 a ha
  have hv : IsClosedCovered v := isClosedCovered_of_hasEnds hw.1 hCov hEnds
  have hphotons : photonsOf v = T := photonsOf_eq_of_hasEnds hEnds
  have hlen : v.length = 2 * T.card + j := by
    simp only [v, length_insertUnits ha, (length_count_markedWord w none).1,
      length_eq_two_mul_card hw, Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero]
  have hsmall : HasFewLines v := by simp only [HasFewLines, lineCount, hphotons, hlen]; omega
  have hcores := hasShortCores_selfEnergy (S := S) hv hphotons hm hmono
  have hread : v.filterMap markAt = markedWord w none := filterMap_markAt_insertUnits _ _
  have hext : v.count .external = 0 := by
    rw [← show (v.filterMap markAt).count none = v.count .external from
      count_filterMap_markAt v none, hread]
    exact (length_count_markedWord w none).2
  have htr : v.count .transfer = 0 := count_transfer_insertUnits _ _
  have hraw := (tendsto_scaledWord 5 hardNumbers_vertex_eq_neg_vector d hd t ht S v hv
    hsmall hcores).2 hext htr
  have hlim : Tendsto (scaledValue S d t T (fun u => massReading v d u 1)) (𝓝[>] 0)
      (𝓝 (hardLimitAtRest (hardNumbers d t) S (slowSelfEnergy d t) v)) := by
    change Tendsto (fun τ => scaledValue S d t T (fun u => massReading v d u 1) τ) (𝓝[>] 0)
      (𝓝 (hardLimitAtRest (hardNumbers d t) S (fun w => (∏ i ∈ photonsOf w, t i) * massReading w d t
          1) v))
    simpa only [scaledValue, scaledWord, hphotons, massReading, slowValue, mul_div_assoc] using hraw
  rw [reducedSelfEnergyWord_eq hd ht hv hcores]
  exact (Complex.continuous_ofReal.tendsto _).comp hlim

/-- The conditions are true also after a transfer point is inserted in a line of a vertex word. -/
private theorem hasLimitConditions_insertPoint {S T : Finset Photon} {c : Sides} {w : List Photon}
    (hw : IsIrreducibleWord T w) {p : ℕ} (hsides : ∀ i ∈ T, c i = sidesAt w p i)
    (hm : ∀ b, b = Side.before ∨ b = Side.after → sideCount c b Finset.univ ≤ 3) {v : PhotonWord}
    (hCov : IsCovered v) (hEnds : HasEnds T v)
    (hread : v.filterMap markAt = markedWord w (some p)) (hbudget : v.length + 4 ≤ T.card + 9)
    (hext : v.count .external = 1) (htr : v.count .transfer = 0) {g : ℕ}
    (hg : g < lineCount v) :
    let u := insertPoint .transfer v g
    HasLimitConditions S T u ∧ u.count .external = 1 ∧ u.count .transfer = 1 := by
  intro u
  obtain ⟨hCov', hEnds'⟩ := isCovered_hasEnds.2 T v hCov hEnds g hg
  have hu : IsClosedCovered u := isClosedCovered_of_hasEnds hw.1 hCov' hEnds'
  have hphotons : photonsOf u = T := photonsOf_eq_of_hasEnds hEnds'
  have hread' : u.filterMap markAt = v.filterMap markAt := filterMap_markAt_insertIdx _ _
  obtain ⟨hlen, hcount⟩ := length_count_insertPoint v hg
  have hsmall : HasFewLines u := by
    change (insertPoint .transfer v g).length - 1 + 4 ≤ (photonsOf u).card + 9
    rw [hphotons, hlen]
    omega
  have hcores := hasShortCores_vertex (S := S) hu hphotons hw (hread'.trans hread) hsides hm
  have hext' : u.count .external = 1 := by
    rw [← show (u.filterMap markAt).count none = u.count .external from
      count_filterMap_markAt u none, hread', count_filterMap_markAt, Point.ofMark, hext]
  exact ⟨⟨hu, hsmall, hphotons, hcores⟩, hext', by simpa only [htr, zero_add] using hcount⟩

/-- The vertex word for the magnetic moment after its hard blocks are replaced, as a sum of real
hard limits. -/
private theorem reducedVertexWord_eq {d : ℝ} {t : Times}
    (hd : d ∈ dimBand) (ht : t ∈ orth Photon) {S T : Finset Photon} {v : PhotonWord}
    (hv : HasLimitConditions S T v)
    (hK : ∀ g ∈ Finset.range (lineCount v), HasLimitConditions S T (insertPoint .transfer v g)) :
    reducedVertexWord (blockNumbers d t) S (slowWordValues d t) true v =
      ((hardLimitValue (hardNumbers d t) S (slowRest d t) v + ∑ g ∈ Finset.range (lineCount v),
        (if Point.external ∈ v.take (g + 1) then 1 / 2 else -1 / 2) *
          hardLimitValue (hardNumbers d t) S (slowTransfer d t)
            (insertPoint .transfer v g) : ℝ) : ℂ) := by
  have hrest :
      contractBlocks (blockNumbers d t) S (slowWordValues d t).rest (blocksFrom S [] [] v) =
        (hardLimitValue (hardNumbers d t) S (slowRest d t) v : ℂ) := by
    simpa only [slowWordValues, slowRest, photonsOf] using
      contractBlocks_eq_hardLimitValue hd ht hv.closedCovered hv.shortCores (slowRest d t)
  simp only [reducedVertexWord, ite_true, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul]
  rw [hrest]
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  have hu := hK g hg
  have hk : contractBlocks (blockNumbers d t) S (slowWordValues d t).transfer (blocksFrom S [] []
      (insertPoint .transfer v g)) =
      (hardLimitValue (hardNumbers d t) S (slowTransfer d t) (insertPoint .transfer v g) : ℂ) := by
    simpa only [slowWordValues, slowTransfer, photonsOf] using
      contractBlocks_eq_hardLimitValue hd ht hu.closedCovered hu.shortCores (slowTransfer d t)
  change _ * contractBlocks (blockNumbers d t) S (slowWordValues d t).transfer (blocksFrom S [] []
      (insertPoint .transfer v g)) = _
  rw [hk]
  split <;> norm_num

/-- The hard limit of a vertex word for the magnetic moment. -/
private theorem tendsto_momentWord {S T : Finset Photon} {d : ℝ}
    (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon) {v : PhotonWord}
    (hv : HasLimitConditions S T v) (hext : v.count .external = 1) (htr : v.count .transfer = 0)
    (hK : ∀ g ∈ Finset.range (lineCount v), let u := insertPoint .transfer v g
      HasLimitConditions S T u ∧ u.count .external = 1 ∧ u.count .transfer = 1) :
    Tendsto (fun τ => (scaledValue S d t T (pauliReading v d) τ : ℂ)) (𝓝[>] 0)
      (𝓝 (reducedVertexWord (blockNumbers d t) S (slowWordValues d t) true v)) := by
  let q := 8 * (d - 1) * (d - 2)
  have h5 := tendsto_scaledWord 5 hardNumbers_vertex_eq_neg_vector d hd t ht S
  have hr : Tendsto (scaledValue S d t T (fun u => pauliRest v d u / q)) (𝓝[>] 0)
      (𝓝 (hardLimitValue (hardNumbers d t) S (slowRest d t) v)) := by
    have h := tendsto_sumOuterTerms q (fun w u => pauliRest w d u) (sumOuterTerms_rest d)
      (fun x hx => (h5 v hv.closedCovered hv.fewLines hv.shortCores).1 _ _
        (isOuterFactor_rest hext htr x hx))
    rw [hv.photons] at h
    exact h
  have hk (g : ℕ) (hg : g ∈ Finset.range (lineCount v)) :
      Tendsto (scaledValue S d t T (fun u => pauliTransfer (insertPoint .transfer v g) d u / q))
          (𝓝[>] 0)
        (𝓝 (hardLimitValue (hardNumbers d t) S (slowTransfer d t)
          (insertPoint .transfer v g))) := by
    let u := insertPoint .transfer v g
    obtain ⟨hu, hp, hk⟩ := hK g hg
    have h := tendsto_sumOuterTerms q (fun w t' => pauliTransfer w d t') (sumOuterTerms_transfer d)
      (fun x hx => (h5 u hu.closedCovered hu.fewLines hu.shortCores).1 _ _
        (isOuterFactor_transfer hp hk x hx))
    have hset : photonsOf u = T := hu.photons
    rw [hset] at h
    exact h
  rw [reducedVertexWord_eq hd ht hv (fun g hg => (hK g hg).1)]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_scaledValue_pauli hr hk)

/-- The hard limit of a vertex word for the charge. -/
private theorem tendsto_chargeWord {S T : Finset Photon} {d : ℝ}
    (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon) {v : PhotonWord}
    (hv : HasLimitConditions S T v) (hext : v.count .external = 1) (htr : v.count .transfer = 0) :
    Tendsto (fun τ => (scaledValue S d t T (chargeReading v d) τ : ℂ)) (𝓝[>] 0)
      (𝓝 (reducedVertexWord (blockNumbers d t) S (slowWordValues d t) false v)) := by
  have h := tendsto_scaledValue_charge
    (tendsto_scaledWord_charge 5 hardNumbers_vertex_eq_neg_vector d hd t ht S v hv.closedCovered
      hv.fewLines hv.shortCores hext htr)
  rw [hv.photons] at h
  have heq := contractBlocks_eq_hardLimitValue hd ht hv.closedCovered hv.shortCores
    (fun w => (∏ i ∈ photonsOf w, t i) * chargeReading w d t)
  simp only [reducedVertexWord, Bool.false_eq_true, ite_false]
  rw [show (slowWordValues d t).charge =
      (fun w => (((∏ i ∈ photonsOf w, t i) * chargeReading w d t : ℝ) : ℂ)) from rfl,
    heq]
  exact (Complex.continuous_ofReal.tendsto _).comp h

/-- **The hard limit of a vertex word** with unit points, for the magnetic moment or for the charge.
-/
private theorem tendsto_vertexWord (mag : Bool) {S T : Finset Photon} {c : Sides}
    {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon) {w : List Photon}
    (hw : IsIrreducibleWord T w) {p : ℕ} (hp : IsPosition w (some p))
    (hsides : ∀ i ∈ T, c i = sidesAt w p i)
    (hm : ∀ b, b = Side.before ∨ b = Side.after → sideCount c b Finset.univ ≤ 3) {j k : ℕ}
    (hbudget : T.card + j + k ≤ 4) {a : Fin (markedWord w (some p)).length → Fin 5}
    (ha : a ∈ Reference.massOrders (markedWord w (some p)) p j k) :
    let v := insertUnits (markedWord w (some p)) a
    Tendsto (fun τ => (scaledValue S d t T (fun u => if mag then pauliReading v d u else
        chargeReading v d u) τ : ℂ))
      (𝓝[>] 0) (𝓝 (reducedVertexWord (blockNumbers d t) S (slowWordValues d t) mag v)) := by
  intro v
  obtain ⟨hCov, hEnds⟩ := isCovered_hasEnds.1 T w hw (some p) hp j k a ha
  have hv : IsClosedCovered v := isClosedCovered_of_hasEnds hw.1 hCov hEnds
  have hphotons : photonsOf v = T := photonsOf_eq_of_hasEnds hEnds
  have hread : v.filterMap markAt = markedWord w (some p) := filterMap_markAt_insertUnits _ _
  have hlen : v.length = 2 * T.card + 1 + (j + k) := by
    simp only [v, length_insertUnits ha, (length_count_markedWord w (some p)).1,
      length_eq_two_mul_card hw, Option.isSome_some, ite_true]
  have hsize : v.length + 4 ≤ T.card + 9 := by omega
  have hsmall : HasFewLines v := by simp only [HasFewLines, lineCount, hphotons]; omega
  have hcores := hasShortCores_vertex (S := S) hv hphotons hw hread hsides hm
  have hext : v.count .external = 1 := by
    rw [← show (v.filterMap markAt).count none = v.count .external from
      count_filterMap_markAt v none, hread]
    exact (length_count_markedWord w (some p)).2
  have htr : v.count .transfer = 0 := count_transfer_insertUnits _ _
  have hv' : HasLimitConditions S T v := ⟨hv, hsmall, hphotons, hcores⟩
  cases mag with
  | false => exact tendsto_chargeWord hd ht hv' hext htr
  | true =>
    exact tendsto_momentWord hd ht hv' hext htr (fun _ hg =>
      hasLimitConditions_insertPoint hw hsides hm hCov hEnds hread hsize hext htr
        (Finset.mem_range.mp hg))

/-- **The words of a set have hard limits**, for the magnetic moment and for the charge. -/
theorem hasHardWordLimits (s : SetIndex) :
    HasHardWordLimits s fun _ => True := by
  intro c hc d hd t ht
  refine ⟨blockNumbers d t, hasWardIdentity_blockNumbers hd ht, ?_⟩
  intro S mag _ T w hw
  constructor
  · rintro ⟨b, hb, hmono⟩ j hj
    have hsum := tendsto_finsetSum (Reference.massOrders (markedWord w none) (markedWord w
        none).length j 0)
      (fun a ha => tendsto_selfEnergyWord (S := S) hd ht hw hmono (sideCount_le_three hc hb) hj ha)
    refine hsum.congr' (Filter.Eventually.of_forall fun τ => ?_)
    simp only [scaledValue, WordValues.selfEnergy, wickWords, hw.2.1, ← Complex.ofReal_mul,
        Finset.mul_sum,
      Complex.ofReal_sum]
  · intro p hp hsides j k hjk
    have hsum := tendsto_finsetSum (Reference.massOrders (markedWord w (some p)) p j k)
      (fun a ha => tendsto_vertexWord mag (S := S) hd ht hw hp hsides
        (fun _ hb => sideCount_le_three hc hb) hjk ha)
    refine hsum.congr' (Filter.Eventually.of_forall fun τ => ?_)
    simp only [scaledValue, wickWords, hw.2.1, ← Complex.ofReal_mul, Finset.mul_sum,
        Complex.ofReal_sum]

end

end QED.FourLoop.GroupV.Word

end
