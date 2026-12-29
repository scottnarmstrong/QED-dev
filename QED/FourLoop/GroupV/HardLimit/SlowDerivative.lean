/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.SlowPairings
public import QED.FourLoop.GroupV.HardLimit.WordLemmas
public import Mathlib.Data.List.InsertIdx
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The derivative of a word in the length of a line

`hasDerivAt_slowIntegrand`: the derivative of the integrand of a word in the length of a line is the
integrand of the word with two unit points in this line minus twice that of the word with one, both
with new lines of length zero. For the momentum `q` of the line this is
`-(1 + q.q) (1 - slash q) = (1 - slash q)^3 - 2 (1 - slash q)^2`.

The word with new unit points has one or two slots more than the word itself
(`traceMoment_insertUnit`, `traceMoment_insertUnit_twice`). The sum over the pairings of the new
slots is the derivative of `hasDerivAt_slotMoment` (`slotMoment_insertion_identity`).
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set Matrix
open QED.DimReg.DilVal QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

open SlotPairing

/-! ### The slots and Gaussian data of a word -/

/-- The slot of the line after a point, if there is one, and the fixed factors of the point. -/
def pointSlots (v : PhotonWord) (pr ki : Letter ℝ) (j : Fin v.length) :
    SlotWord (Fin (lineCount v)) :=
  (if h : j.val < lineCount v then [.inr ⟨j.val, h⟩] else []) ++ (pointFactors pr ki (v.get j)).map
      Sum.inl

/-- The slots and factors of all points of a word, from its first point on. -/
def pointSlotLists (v : PhotonWord) (pr ki : Letter ℝ) : List (SlotWord (Fin (lineCount v))) :=
  List.ofFn (pointSlots v pr ki)

/-- The factors of a word as a list with slots. The trace starts with the outer factor and the last
point. -/
def wordSlots (v : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    SlotWord (Fin (lineCount v)) :=
  F.map Sum.inl ++ (pointSlotLists v pr ki).reverse.flatten

/-- The part of a word behind line `e`, with the outer factor. -/
def slotsAfter (v : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (e : ℕ) :
    SlotWord (Fin (lineCount v)) :=
  F.map Sum.inl ++ ((pointSlotLists v pr ki).drop (e + 1)).reverse.flatten

/-- The part of a word up to line `e`. -/
def slotsBefore (v : PhotonWord) (pr ki : Letter ℝ) (e : ℕ) : SlotWord (Fin (lineCount v)) :=
  ((pointSlotLists v pr ki).take (e + 1)).reverse.flatten

/-- A word consists of the parts behind and up to a line. -/
theorem wordSlots_split (v : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (e : ℕ) :
    wordSlots v F pr ki = slotsAfter v F pr ki e ++ slotsBefore v pr ki e := by
  unfold wordSlots slotsAfter slotsBefore
  rw [List.append_assoc, ← List.flatten_append, ← List.reverse_append, List.take_append_drop]

/-- The covariance of two lines. The factor one half is that of Wick's rule for the photon momenta.
-/
def lineCovariance (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ)
    (i j : Fin (lineCount v)) : ℝ :=
  gramInv v t s (lineVector v i) (lineVector v j) / 2

/-- A pairing of the slots as a permutation that is its own inverse. -/
def pairingEquiv (n : ℕ) :
    SlotPairing (Fin n) ≃ {p : Equiv.Perm (Fin n) // ∀ i, p (p i) = i} where
  toFun p := ⟨p.property.toPerm p, p.property⟩
  invFun p := ⟨p.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)

/-- A list of fixed factors gives these factors. -/
theorem renderSlots_map_inl {α : Type*} (l : List (Factor ℝ)) (f : α → Factor ℝ) :
    renderSlots (l.map Sum.inl) f = l := by simp [renderSlots, List.map_map, Function.comp_def]

/-- The fixed factors of a list of fixed factors. -/
theorem fixedFactors_map_inl {α : Type*} (l : List (Factor ℝ)) :
    fixedFactors (l.map (Sum.inl : Factor ℝ → Factor ℝ ⊕ α)) = l := by
  induction l <;> simp [fixedFactors, *]

/-- A list of fixed factors has no slots. -/
theorem slotNames_map_inl {α : Type*} (l : List (Factor ℝ)) :
    slotNames (l.map (Sum.inl : Factor ℝ → Factor ℝ ⊕ α)) = [] := by
  induction l <;> simp [slotNames, *]

/-- The factors of the word with slots are those of the word itself (`wordFactors`). -/
theorem renderSlots_wordSlots (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (p : SlotPairing (Fin (lineCount v))) :
    renderSlots (wordSlots v F pr ki) (slotFactor (Equiv.refl _) (lineMean v t s) p) =
      F ++ wordFactors v pr ki t 1 s ((pairingEquiv (lineCount v) p).val) := by
  rw [wordSlots, renderSlots_append, renderSlots_map_inl]
  unfold renderSlots wordFactors pointSlotLists
  rw [List.map_flatten, List.map_reverse, List.map_ofFn]
  congr 4
  funext j
  simp only [Function.comp_apply]
  unfold pointSlots
  by_cases hj : j.val < lineCount v
  · simp only [dite_eq_left hj, List.map_append, List.map_cons, List.map_nil]
    have hh := renderSlots_map_inl (α := Fin (lineCount v)) (pointFactors pr ki (v.get j))
      (slotFactor (Equiv.refl (Fin (lineCount v))) (lineMean v t s) p)
    change List.map _ _ = _ at hh
    rw [hh]
    congr 2
    simp [slotFactor, pairIndex, lineNumerator, pairingEquiv, Fin.val_min]
    rfl
  · simp only [dite_eq_right hj, List.nil_append]
    exact renderSlots_map_inl _ _

/-- The mean of the word with slots is the mean of the word itself. -/
theorem slotMoment_wordSlots (v : PhotonWord) (d : ℝ) (t : Times) (s : Fin (lineCount v) → ℝ)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    slotMoment d (Equiv.refl _) (lineCovariance v t s) (lineMean v t s) (wordSlots v F pr ki) =
      traceMoment v d F pr ki t 1 s := by
  unfold slotMoment traceMoment pairings
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ,
      ← (pairingEquiv (lineCount v)).sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  rw [renderSlots_wordSlots v t s]
  rfl

/-- The fixed factors at a point are the factors of the point. -/
theorem fixedFactors_pointSlots (v : PhotonWord) (pr ki : Letter ℝ) (j : Fin v.length) :
    fixedFactors (pointSlots v pr ki j) = pointFactors pr ki (v.get j) := by
  unfold pointSlots
  rw [fixedFactors_append, fixedFactors_map_inl]
  split <;> rfl

/-- The slot at a point is the line after the point. -/
theorem slotNames_pointSlots (v : PhotonWord) (pr ki : Letter ℝ) (j : Fin v.length) :
    slotNames (pointSlots v pr ki j) = if h : j.val < lineCount v then [⟨j.val, h⟩] else [] := by
  unfold pointSlots
  rw [slotNames_append, slotNames_map_inl, List.append_nil]
  split <;> rfl

/-- Each line occurs once in the trace, the last line first. -/
theorem slotNames_wordSlots (v : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (hv : 0 < v.length) :
    slotNames (wordSlots v F pr ki) = (List.finRange (lineCount v)).reverse := by
  rw [wordSlots, slotNames_append, slotNames_map_inl, List.nil_append]
  unfold slotNames pointSlotLists
  rw [List.filterMap_flatten, List.map_reverse, List.map_ofFn]
  -- Only singleton chunks, and possibly the empty last chunk, contribute names.
  have hv' : v.length = lineCount v + 1 := by unfold lineCount; omega
  have he : List.ofFn (fun i : Fin v.length => slotNames (pointSlots v pr ki i)) =
      (List.finRange (lineCount v)).map (fun i => [i]) ++ [[]] := by
    rw [List.ofFn_congr hv', List.ofFn_succ_last]
    simp only [slotNames_pointSlots, Fin.val_cast, Fin.val_castSucc, Fin.isLt, dite_eq_left,
        Fin.val_last,
      lt_irrefl, List.finRange, List.map_ofFn]
    rfl
  change ((List.ofFn (fun i : Fin v.length => slotNames (pointSlots v pr ki i))).reverse).flatten =
      _
  rw [he, List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.flatten_cons, List.nil_append]
  rw [← List.map_reverse]
  generalize (List.finRange (lineCount v)).reverse = l
  induction l <;> simp [*]

/-- The fixed factors of a word are the outer factor and the factors of the points in reverse order.
-/
theorem fixedFactors_wordSlots (v : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ) :
    fixedFactors (wordSlots v F pr ki) = F ++ v.reverse.flatMap (pointFactors pr ki) := by
  rw [wordSlots, fixedFactors_append, fixedFactors_map_inl]
  unfold fixedFactors pointSlotLists
  rw [List.filterMap_flatten, List.map_reverse, List.map_ofFn]
  change _ ++ (List.ofFn (fun j => fixedFactors (pointSlots v pr ki j))).reverse.flatten = _
  simp only [fixedFactors_pointSlots]
  change F ++ (List.ofFn (pointFactors pr ki ∘ v.get)).reverse.flatten = _
  rw [← List.map_ofFn, List.ofFn_get, ← List.map_reverse, List.flatMap_def]

/-- Each line occurs once in a word, and the fixed factors are paired if the word has closed
indices. -/
theorem hasFreshSlots_wordSlots (v : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (hv : 0 < v.length) (h : HasClosedIndices F pr ki v) : HasFreshSlots (wordSlots v F pr ki) := by
  have hp : (F ++ v.flatMap (pointFactors pr ki)).Perm (fixedFactors (wordSlots v F pr ki)) := by
    rw [fixedFactors_wordSlots]
    exact (v.reverse_perm.symm.flatMap (fun _ _ => List.Perm.refl _)).append_left F
  refine ⟨?_, ?_, h.2.perm hp, ?_⟩
  · rw [slotNames_wordSlots _ _ _ _ hv]
    exact List.nodup_reverse.mpr (List.nodup_finRange _)
  · rw [slotNames_wordSlots _ _ _ _ hv]
    ext i
    simp
  · intro q hq
    obtain ⟨hF, hpr, hki⟩ := h.1 q (by omega)
    rw [fixedFactors_wordSlots, countF_append, hF, countF_pointFactors_of_six_le _ hq hpr hki]

/-- The lines of the word with a new unit point in line `e`: the old lines and one new line. -/
def splitLineEquiv (v : PhotonWord) (e : ℕ) (he : e < lineCount v) :
    Option (Fin (lineCount v)) ≃ Fin (lineCount (insertPoint .unit v e)) :=
  (finSuccEquiv' (⟨e + 1, by omega⟩ : Fin (lineCount v + 1))).symm.trans
    (finCongr (lineCount_insertPoint v .unit he).symm)

/-- The new line has the number after the line that is split. -/
@[simp] theorem splitLineEquiv_none (v : PhotonWord) (e : ℕ) (he : e < lineCount v) :
    (splitLineEquiv v e he none).val = e + 1 := rfl

/-- The old lines behind the split line move by one. -/
theorem splitLineEquiv_some (v : PhotonWord) (e : ℕ) (he : e < lineCount v)
    (i : Fin (lineCount v)) :
    (splitLineEquiv v e he (some i)).val = if i.val < e + 1 then i.val else i.val + 1 := by
  simp only [splitLineEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finSuccEquiv'_symm_some,
    Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

/-- The new line has the same vector as the line `e` that is split. -/
theorem lineVector_insertUnit (v : PhotonWord) (e : ℕ) (he : e < lineCount v)
    (i : Option (Fin (lineCount v))) :
    lineVector (insertPoint .unit v e) (splitLineEquiv v e he i) =
        lineVector v (i.elim e Fin.val) := by
  funext j
  have hcount (k : ℕ) :
      ((insertPoint .unit v e).take k).count (.photon j) =
        (v.take (if e + 1 < k then k - 1 else k)).count (.photon j) :=
    count_take_insertIdx_unit v (e + 1) k j
  simp only [lineVector, photonsOver, Finset.mem_filter, Finset.mem_univ, true_and, hcount]
  have hidx : (if e + 1 < (splitLineEquiv v e he i).val + 1
      then (splitLineEquiv v e he i).val + 1 - 1 else (splitLineEquiv v e he i).val + 1) =
        i.elim e Fin.val + 1 := by
    cases i with
    | none => simp
    | some i =>
      rw [splitLineEquiv_some]
      dsimp only [Option.elim_some]
      split <;> split <;> omega
  rw [hidx]

/-- The new length is zero, and every old length keeps its value. -/
theorem insertZeroLine_splitLineEquiv (v : PhotonWord) (e : ℕ) (he : e < lineCount v) (s : ℕ → ℝ)
    (i : Option (Fin (lineCount v))) :
    insertZeroLine (e + 1) s (splitLineEquiv v e he i) = i.elim 0 (fun j => s j.val) := by
  cases i with
  | none => simp [insertZeroLine]
  | some i =>
    rw [splitLineEquiv_some]
    by_cases hi : i.val < e + 1
    · simp [insertZeroLine, hi]
    · have h₁ : ¬ i.val + 1 < e + 1 := by omega
      have h₂ : i.val ≠ e := by omega
      simp [insertZeroLine, hi, h₁, h₂]

/-- The photon times do not change when a unit point is inserted. -/
theorem photonTime_insertUnit (v : PhotonWord) (e : ℕ) (he : e < lineCount v) (t : Times) :
    photonTime (insertPoint .unit v e) t = photonTime v t := by
  have hp : e + 1 ≤ v.length := by unfold lineCount at he; omega
  have h : (insertPoint .unit v e).Perm (.unit :: v) := by
    simpa only [insertPoint] using List.perm_insertIdx (Point.unit : Point 4) v hp
  funext i
  simp [photonTime, h.mem_iff]

/-- A new line of length zero does not change the Gaussian matrix and the source. -/
theorem gram_source_insertUnit (v : PhotonWord) (e : ℕ) (he : e < lineCount v) (t : Times)
    (s : ℕ → ℝ) :
    gram (insertPoint .unit v e) t (fun j => insertZeroLine (e + 1) s j) = gram v t (fun j => s j) ∧
      source (insertPoint .unit v e) (fun j => insertZeroLine (e + 1) s j) = source v (fun j =>
          s j) := by
  constructor
  · simp only [gram, photonTime_insertUnit v e he t]
    congr 1
    rw [← (splitLineEquiv v e he).sum_comp, Fintype.sum_option]
    simp only [insertZeroLine_splitLineEquiv, lineVector_insertUnit, Option.elim_none,
        Option.elim_some, zero_smul, zero_add]
  · unfold source
    rw [← (splitLineEquiv v e he).sum_comp, Fintype.sum_option]
    simp only [insertZeroLine_splitLineEquiv, lineVector_insertUnit, Option.elim_none,
        Option.elim_some, zero_smul, zero_add]

/-! ### The cases for one and two new slots -/

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

namespace SlotPairing

/-- Two new slots that are paired with two different old slots. -/
def attachTwo (p : SlotPairing α) (i j : p.Fixed) (h : j.val ≠ i.val) :
    SlotPairing (Option (Option α)) :=
  (p.attach i.val i.property).attach (some j.val) (by
    simp [attach_some_of_ne _ _ h, j.property])

/-- Two new slots that are paired with each other. -/
def attachBoth (p : SlotPairing α) : SlotPairing (Option (Option α)) :=
  p.extend.attach none rfl

/-- Two new slots, the second paired with an old slot, the first not paired. -/
def attachSecond (p : SlotPairing α) (i : p.Fixed) : SlotPairing (Option (Option α)) :=
  p.extend.attach (some i.val) (by simp [i.property])

/-- A choice of two different unpaired slots in any order. -/
def orderedFixedEquiv (k : α ≃ Fin n) (p : SlotPairing α) :
    ({z : p.Fixed × p.Fixed // k z.1.val < k z.2.val} ⊕
      {z : p.Fixed × p.Fixed // k z.1.val < k z.2.val}) ≃
      (Σ i : p.Fixed, {j : p.Fixed // j.val ≠ i.val}) := by
  let Z := {z : p.Fixed × p.Fixed // k z.1.val < k z.2.val}
  let f : Z ⊕ Z → (Σ i : p.Fixed, {j : p.Fixed // j.val ≠ i.val}) :=
    fun z => match z with
    | .inl z => ⟨z.val.1, ⟨z.val.2, fun h => (ne_of_gt z.property) (congrArg k h)⟩⟩
    | .inr z => ⟨z.val.2, ⟨z.val.1, fun h => (ne_of_lt z.property) (congrArg k h)⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have he := congrArg (fun z : Σ i : p.Fixed, {j : p.Fixed // j.val ≠ i.val} =>
      (z.1, z.2.val)) h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext he)
      | inr y =>
        have h₁ : x.val.1.val = y.val.2.val := congrArg (fun z : p.Fixed × p.Fixed => z.1.val) he
        have h₂ : x.val.2.val = y.val.1.val := congrArg (fun z : p.Fixed × p.Fixed => z.2.val) he
        exact ((not_lt_of_ge y.property.le) (by simpa [h₁, h₂] using x.property)).elim
    | inr x =>
      cases y with
      | inl y =>
        have h₁ : x.val.2.val = y.val.1.val := congrArg (fun z : p.Fixed × p.Fixed => z.1.val) he
        have h₂ : x.val.1.val = y.val.2.val := congrArg (fun z : p.Fixed × p.Fixed => z.2.val) he
        exact ((not_lt_of_ge y.property.le) (by simpa [h₁, h₂] using x.property)).elim
      | inr y =>
        exact congrArg Sum.inr (Subtype.ext (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst
            he)))
  · rintro ⟨i, j, h⟩
    rcases lt_or_gt_of_ne (fun he => h (k.injective he.symm)) with hij | hij
    · exact ⟨.inl ⟨(i, j), hij⟩, rfl⟩
    · exact ⟨.inr ⟨(j, i), hij⟩, rfl⟩

/-- The sum over the pairings with two more slots: no contact with the old slots, one contact, or
two. -/
theorem sum_option_twice (k : α ≃ Fin n) (T : SlotPairing (Option (Option α)) → ℝ) :
    ∑ q, T q = ∑ p : SlotPairing α,
      ((T p.extend.extend + T p.attachBoth +
        ∑ i : p.Fixed, (T ((p.attach i.val i.property).extend) + T (p.attachSecond i))) +
      ∑ z : {z : p.Fixed × p.Fixed // k z.1.val < k z.2.val},
        (T (p.attachTwo z.val.1 z.val.2 (fun h => (ne_of_gt z.property) (congrArg k h))) +
          T (p.attachTwo z.val.2 z.val.1 (fun h => (ne_of_lt z.property) (congrArg k h))))) := by
  rw [sum_option, sum_option]
  apply Finset.sum_congr rfl
  intro p _
  have h₁ : (∑ j : p.extend.Fixed, T (p.extend.attach j.val j.property)) =
      T p.attachBoth + ∑ i : p.Fixed, T (p.attachSecond i) := by
    rw [← (fixedExtendEquiv p).sum_comp, Fintype.sum_option]
    rfl
  have h₂ (i : p.Fixed) : (∑ j : (p.attach i.val i.property).Fixed,
      T ((p.attach i.val i.property).attach j.val j.property)) =
        ∑ j : {j : p.Fixed // j.val ≠ i.val}, T (p.attachTwo i j.val j.property) := by
    rw [← (fixedAttachEquiv p i).sum_comp]
    rfl
  have h₃ :
      (∑ i : p.Fixed, ∑ j : {j : p.Fixed // j.val ≠ i.val}, T (p.attachTwo i j.val j.property)) =
        ∑ z : {z : p.Fixed × p.Fixed // k z.1.val < k z.2.val},
          (T (p.attachTwo z.val.1 z.val.2 (fun h => (ne_of_gt z.property) (congrArg k h))) +
            T (p.attachTwo z.val.2 z.val.1 (fun h => (ne_of_lt z.property) (congrArg k h)))) := by
    let R : (Σ i : p.Fixed, {j : p.Fixed // j.val ≠ i.val}) → ℝ :=
      fun z => T (p.attachTwo z.1 z.2.val z.2.property)
    change (∑ i, ∑ j, R ⟨i, j⟩) = _
    rw [← Fintype.sum_sigma R, ← (orderedFixedEquiv k p).sum_comp,
      Fintype.sum_sum_type, Finset.sum_add_distrib]
    rfl
  simp only [h₁, h₂, Finset.sum_add_distrib]
  rw [show (∑ i : p.Fixed, ∑ j : {j : p.Fixed // j.val ≠ i.val},
    T (p.attachTwo i j.val j.property)) = _ from h₃]
  rw [Finset.sum_add_distrib]
  abel

end SlotPairing

/-- The old slot from which a slot comes if the new slot is a copy of the slot `e`. -/
def oldSlot (e : α) (i : Option α) : α := i.elim e id

/-- The covariances if the new slot is a copy of the slot `e`. -/
def splitCovariance (C : α → α → ℝ) (e : α) (i j : Option α) : ℝ :=
  C (oldSlot e i) (oldSlot e j)

/-- The means if the new slot is a copy of the slot `e`. -/
def splitMean (m : α → ℝ) (e : α) (i : Option α) : ℝ :=
  m (oldSlot e i)

omit [Fintype α] [DecidableEq α] in
/-- The new slot comes from `e`. -/
@[simp] theorem oldSlot_none (e : α) : oldSlot e none = e := rfl
omit [Fintype α] [DecidableEq α] in
/-- An old slot comes from itself. -/
@[simp] theorem oldSlot_some (e i : α) : oldSlot e (some i) = i := rfl
omit [Fintype α] [DecidableEq α] in
/-- The covariance with the new slot is that with `e`. -/
@[simp] theorem splitCovariance_none (C : α → α → ℝ) (e : α) (i : Option α) :
    splitCovariance C e i none = C (oldSlot e i) e := rfl

/-- Two new slots at the same position between two parts of a word. -/
def insertTwoSlots (a c : SlotWord α) : SlotWord (Option (Option α)) :=
  insertSlot (mapSlots some a ++ [.inr none]) (mapSlots some c)

/-- A word with two new slots is of this form again. -/
theorem hasFreshSlots_insertTwoSlots {a c : SlotWord α} (h : HasFreshSlots (a ++ c)) :
    HasFreshSlots (insertTwoSlots a c) := by
  apply hasFreshSlots_insertSlot
  simpa [insertSlot, List.append_assoc] using hasFreshSlots_insertSlot h

/-- The trace of a word with additional factors between its two parts. -/
def traceBetween (d : ℝ) (a c : SlotWord α) (f : α → Factor ℝ) (b : List (Factor ℝ)) : ℝ :=
  unitMassTrace d (renderSlots a f ++ b ++ renderSlots c f)

omit [Fintype α] [DecidableEq α] in
/-- The factors of a word with a new slot. -/
theorem renderSlots_insertSlot (a c : SlotWord α) (f : Option α → Factor ℝ) :
    renderSlots (insertSlot a c) f = renderSlots a (f ∘ some) ++ [f none] ++
        renderSlots c (f ∘ some) := by
  simp only [insertSlot, renderSlots_append, renderSlots_mapSlots, List.append_assoc,
      List.singleton_append]
  change _ ++ f none :: renderSlots (mapSlots some c) f = _
  rw [renderSlots_mapSlots]

omit [Fintype α] [DecidableEq α] in
/-- The factors of a word with two new slots. -/
theorem renderSlots_insertTwoSlots (a c : SlotWord α) (f : Option (Option α) → Factor ℝ) :
    renderSlots (insertTwoSlots a c) f =
      renderSlots a (fun i => f (some (some i))) ++ [f (some none), f none] ++
        renderSlots c (fun i => f (some (some i))) := by
  rw [insertTwoSlots, renderSlots_insertSlot, renderSlots_append, renderSlots_mapSlots,
      renderSlots_mapSlots]
  simp [renderSlots, List.append_assoc, Function.comp_def]

/-- The mean of a word with one more slot: it has its mean, or it is paired with an old slot. -/
theorem slotMoment_insertSlot (d : ℝ) (k : α ≃ Fin n) (C : α → α → ℝ) (m : α → ℝ) (e : α)
    (a c : SlotWord α) :
    slotMoment d (nextNumbering k) (splitCovariance C e) (splitMean m e) (insertSlot a c) =
      ∑ p : SlotPairing α, pairProduct k C p *
        (traceBetween d a c (slotFactor k m p) [.prop (m e)] +
          ∑ i : p.Fixed, C i.val e * traceBetween d a c
            (Function.update (slotFactor k m p) i.val (.site (.idx (6 + (k i.val).val))))
            [.site (.idx (6 + (k i.val).val))]) := by
  unfold slotMoment
  rw [SlotPairing.sum_option]
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [pairProduct_extend, renderSlots_insertSlot]
    simp [traceBetween, Function.comp_def, splitCovariance, splitMean]
  · apply Finset.sum_congr rfl
    intro i _
    rw [pairProduct_attach, renderSlots_insertSlot, ← mul_assoc]
    simp only [traceBetween, slotFactor_attach_none]
    have h := slotFactor_attach_some k (splitMean m e) p i.val i.property
    change (slotFactor (nextNumbering k) (splitMean m e) (p.attach i.val i.property) ∘ some) =
      Function.update (slotFactor k m p) i.val (.site (.idx (6 + (k i.val).val))) at h
    rw [h]
    rfl

/-! ### Contraction of adjacent factors -/

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-- A part of a word may be moved without a change of the indices. -/
theorem pairedF_middle (a b c : List (Factor ℝ)) :
    PairedF (a ++ b ++ c) ↔ PairedF (b ++ (a ++ c)) := by
  apply pairedF_congr
  intro q
  simp only [countF_append]
  ac_rfl

/-- The product of two equal numerators next to each other. -/
theorem trace_prop_prop (d : ℝ) (a c : List (Factor ℝ)) (x : ℝ) (h : PairedF (a ++ c)) :
    unitMassTrace d (a ++ .prop x :: .prop x :: c) - 2 * unitMassTrace d (a ++ .prop x :: c) =
      (x ^ 2 - 1) * unitMassTrace d (a ++ c) := by
  have h₁ : PairedF (a ++ .prop x :: c) :=
    (pairedF_congr (fun q => by simp [countF_append])).mp h
  have h₂ : PairedF ((a ++ [.site (.vec (1 : ℝ))]) ++ c) :=
    (pairedF_congr (fun q => by simp [countF_append])).mp h
  rw [trace_prop_eq_sub d a (.prop x :: c) x h₁]
  have hv := trace_prop_eq_sub d (a ++ [.site (.vec (1 : ℝ))]) c x h₂
  simp only [List.append_assoc, List.singleton_append] at hv
  rw [hv, trace_prop_eq_sub d a c x h, trace_vec_vec d a c 1 h]
  ring

/-- A numerator next to an index that occurs once more: the letter with this index becomes the
vector. -/
theorem trace_prop_idx (d : ℝ) (a c : List (Factor ℝ)) (x : ℝ) (q : ℕ)
    (h : PairedF (.site (.idx q) :: (a ++ c))) :
    unitMassTrace d (a ++ .site (.idx q) :: .prop x :: c) +
      unitMassTrace d (a ++ .prop x :: .site (.idx q) :: c) -
      2 * unitMassTrace d (a ++ .site (.idx q) :: c) =
        2 * x * unitMassTrace d ((a ++ c).map (replaceIndex q (.vec 1))) := by
  have h₁ : PairedF ((a ++ [.site (.idx q)]) ++ c) :=
    (pairedF_middle a [.site (.idx q)] c).mpr h
  have h₂ : PairedF (a ++ .site (.idx q) :: c) := by
    simpa [List.append_assoc] using h₁
  have ht := trace_prop_eq_sub d (a ++ [.site (.idx q)]) c x h₁
  simp only [List.append_assoc, List.singleton_append] at ht
  rw [ht, trace_prop_eq_sub d a (.site (.idx q) :: c) x h₂]
  linear_combination -x * trace_vec_idx_add_swap d a c q 1 h

omit [Fintype α] [DecidableEq α] in
/-- A substitution for an index that the fixed factors do not use acts on the slots only. -/
theorem map_replaceIndex_renderSlots (a : SlotWord α) (f : α → Factor ℝ) (q : ℕ) (z : Letter ℝ)
    (h : countF q (fixedFactors a) = 0) :
    (renderSlots a f).map (replaceIndex q z) = renderSlots a (replaceIndex q z ∘ f) := by
  simp only [renderSlots, List.map_map]
  apply List.map_congr_left
  rintro (b | i) hi
  · cases b with
    | prop v => rfl
    | site l =>
      cases l with
      | vec v => rfl
      | idx j =>
        have hne : j ≠ q := by
          rintro rfl
          have hm : Factor.site (Letter.idx j : Letter ℝ) ∈ fixedFactors a :=
            List.mem_filterMap.mpr ⟨.inl (.site (.idx j)), hi, rfl⟩
          have hpos : 0 < countF j (fixedFactors a) :=
            List.countP_pos_iff.mpr ⟨_, hm, by simp⟩
          rw [h] at hpos
          exact Nat.lt_irrefl _ hpos
        simp [Function.comp_def, replaceIndex, Factor.sub, Letter.sub, Letter.put, hne]
  · rfl

omit [Fintype α] in
/-- The new index does not occur at the slots of the old pairing. -/
theorem replaceIndex_slotFactor (k : α ≃ Fin n) (p : SlotPairing α) (m : α → ℝ) (i : p.Fixed)
    (z : Letter ℝ) (j : α) :
    replaceIndex (6 + (k i.val).val) z (slotFactor k m p j) = slotFactor k m p j := by
  by_cases hj : p j = j
  · simp [slotFactor, hj, replaceIndex, Factor.sub]
  have he : pairIndex k j (p j) ≠ 6 + (k i.val).val := by
    intro h
    have hh : min (k j).val (k (p j)).val = (k i.val).val := Nat.add_left_cancel h
    rcases min_cases (k j).val (k (p j)).val with h₁ | h₂
    · have hi : j = i.val := k.injective (Fin.ext (h₁.1.symm.trans hh))
      exact hj (hi ▸ i.property)
    · have hi : p j = i.val := k.injective (Fin.ext (h₂.1.symm.trans hh))
      have hi' : j = i.val := p.injective (hi.trans i.property.symm)
      exact hj (hi' ▸ i.property)
  simp [slotFactor, hj, replaceIndex, Factor.sub, Letter.sub, Letter.put, he]

/-- The factors if one unpaired slot carries an index. -/
def markedFactors (k : α ≃ Fin n) (p : SlotPairing α) (m : α → ℝ) (i : α) : α → Factor ℝ :=
  Function.update (slotFactor k m p) i (.site (.idx (6 + (k i).val)))

/-- The factors if two unpaired slots carry an index. -/
def twiceMarkedFactors (k : α ≃ Fin n) (p : SlotPairing α) (m : α → ℝ) (i j : α) : α → Factor ℝ :=
  Function.update (markedFactors k p m i) j (.site (.idx (6 + (k j).val)))

omit [Fintype α] in
/-- The order of the two marked slots does not matter. -/
theorem twiceMarkedFactors_comm (k : α ≃ Fin n) (p : SlotPairing α) (m : α → ℝ) {i j : α}
    (h : i ≠ j) : twiceMarkedFactors k p m i j = twiceMarkedFactors k p m j i := by
  funext l
  by_cases hi : l = i <;> by_cases hj : l = j <;>
    simp_all only [twiceMarkedFactors, markedFactors, Function.update_apply, ite_true, ite_false,
      Ne.symm h]

omit [Fintype α] in
/-- The substitution of a vector for the index of a marked slot. -/
theorem replaceIndex_markedFactors (k : α ≃ Fin n) (p : SlotPairing α) (m : α → ℝ) (i : p.Fixed) :
    replaceIndex (6 + (k i.val).val) (.vec 1) ∘ markedFactors k p m i.val =
      Function.update (slotFactor k m p) i.val (.site (.vec 1)) := by
  funext j
  by_cases hj : j = i.val
  · subst j
    simp [markedFactors, replaceIndex, Factor.sub, Letter.sub, Letter.put]
  · simp [Function.update_of_ne hj, markedFactors, replaceIndex_slotFactor k p m i]

omit [Fintype α] in
/-- The substitution of one index for that of the other marked slot joins the two slots to a pair.
-/
theorem replaceIndex_twiceMarkedFactors (k : α ≃ Fin n) (p : SlotPairing α) (m : α → ℝ)
    (i j : p.Fixed) (h : k i.val < k j.val) :
    replaceIndex (6 + (k j.val).val) (.idx (6 + (k i.val).val)) ∘
        twiceMarkedFactors k p m i.val j.val =
      slotFactor k m (p.join i.val j.val (fun he => (ne_of_lt h) (congrArg k he)) i.property
          j.property) := by
  have hn : i.val ≠ j.val := fun he => (ne_of_lt h) (congrArg k he)
  have hl : pairIndex k i.val j.val = 6 + (k i.val).val :=
    congrArg (6 + ·) (min_eq_left (show (k i.val).val ≤ (k j.val).val from h.le))
  have hr : pairIndex k j.val i.val = 6 + (k i.val).val := by simpa [pairIndex, min_comm] using hl
  funext l
  by_cases hi : l = i.val
  · subst l
    simp [twiceMarkedFactors, markedFactors, Function.update_of_ne hn, replaceIndex, Factor.sub,
        Letter.sub,
      Letter.put, slotFactor, join_apply, hl, hn.symm]
  by_cases hj : l = j.val
  · subst l
    simp [twiceMarkedFactors, slotFactor, join_apply, hi, replaceIndex, Factor.sub, Letter.sub,
        Letter.put, hr, hn]
  · simp only [Function.comp_apply, twiceMarkedFactors, markedFactors, Function.update_of_ne hi,
      Function.update_of_ne hj, replaceIndex_slotFactor k p m j]
    simp [slotFactor, join_apply, hi, hj]

/-- The product of the covariances without the marked pair. -/
theorem prod_erase_join (k : α ≃ Fin n) (C : α → α → ℝ) (p : SlotPairing α)
    (i j : p.Fixed) (h : k i.val < k j.val) :
    (∏ l ∈ Finset.univ.erase i.val,
      pairFactor k C (p.join i.val j.val (fun he => (ne_of_lt h) (congrArg k he))
        i.property j.property) l) = pairProduct k C p := by
  rw [pairProduct, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i.val), pairFactor, i.property]
  simp only [lt_self_iff_false, ite_false, mul_one]
  apply Finset.prod_congr rfl
  intro l hl
  have hi := Finset.ne_of_mem_erase hl
  by_cases hj : l = j.val
  · subst l
    simp [pairFactor, join_apply, hi, j.property, not_lt_of_ge h.le]
  · simp [pairFactor, join_apply, hi, hj]

/-! ### Expansion of the doubly split moment -/

variable {α : Type*} {n : ℕ} [DecidableEq α]

omit [DecidableEq α] in
/-- The new slot has the mean of `e`. -/
@[simp] theorem splitMean_none (m : α → ℝ) (e : α) : splitMean m e none = m e := rfl
omit [DecidableEq α] in
/-- An old slot keeps its mean. -/
@[simp] theorem splitMean_some (m : α → ℝ) (e i : α) :
    splitMean m e (some i) = m i := rfl

/-- A new pair marks its old slot. -/
theorem slotFactor_attach_old (k : α ≃ Fin n) (m : α → ℝ) (e : α) (p : SlotPairing α)
    (i : p.Fixed) (j : α) :
    slotFactor (nextNumbering k) (splitMean m e) (p.attach i.val i.property) (some j) =
      markedFactors k p m i.val j :=
  congrFun (slotFactor_attach_some k (splitMean m e) p i.val i.property) j

/-- The factors if the two new slots are not paired. -/
theorem renderSlots_two_unpaired (k : α ≃ Fin n) (m : α → ℝ) (e : α) (p : SlotPairing α)
    (a c : SlotWord α) :
    renderSlots (insertTwoSlots a c)
      (slotFactor (nextNumbering (nextNumbering k)) (splitMean (splitMean m e) none)
          p.extend.extend) =
      renderSlots a (slotFactor k m p) ++ [.prop (m e), .prop (m e)] ++
          renderSlots c (slotFactor k m p) := by
  rw [renderSlots_insertTwoSlots]
  simp [Function.comp_def]

/-- The factors if the two new slots are paired with each other. -/
theorem renderSlots_two_paired (k : α ≃ Fin n) (m : α → ℝ) (e : α) (p : SlotPairing α)
    (a c : SlotWord α) :
    renderSlots (insertTwoSlots a c)
      (slotFactor (nextNumbering (nextNumbering k)) (splitMean (splitMean m e) none) p.attachBoth) =
      renderSlots a (slotFactor k m p) ++ [.site (.idx (6 + n)), .site (.idx (6 + n))] ++
        renderSlots c (slotFactor k m p) := by
  rw [renderSlots_insertTwoSlots]
  have hi : p.extend none = none := rfl
  have h (j : Option α) := congrFun
    (slotFactor_attach_some (nextNumbering k) (splitMean (splitMean m e) none) p.extend none hi) j
  have hnone : slotFactor (nextNumbering (nextNumbering k)) (splitMean (splitMean m e) none)
      p.attachBoth none =
      .site (.idx (6 + n)) := by
    change slotFactor (nextNumbering (nextNumbering k)) _ (p.extend.attach none hi) none = _
    rw [slotFactor_attach_none, nextNumbering_none, Fin.val_last]
  rw [hnone]
  simp only [SlotPairing.attachBoth]
  simp [h, Function.comp_def]

/-- The factors if only the first new slot is paired with an old slot. -/
theorem renderSlots_first_attached (k : α ≃ Fin n) (m : α → ℝ) (e : α) (p : SlotPairing α)
    (i : p.Fixed) (a c : SlotWord α) :
    renderSlots (insertTwoSlots a c)
      (slotFactor (nextNumbering (nextNumbering k)) (splitMean (splitMean m e) none)
        (p.attach i.val i.property).extend) =
      renderSlots a (markedFactors k p m i.val) ++ [.site (.idx (6 + (k i.val).val)), .prop (m e)]
          ++
        renderSlots c (markedFactors k p m i.val) := by
  rw [renderSlots_insertTwoSlots]
  simp [Function.comp_def, slotFactor_attach_old]

/-- The factors if only the second new slot is paired with an old slot. -/
theorem renderSlots_second_attached (k : α ≃ Fin n) (m : α → ℝ) (e : α) (p : SlotPairing α)
    (i : p.Fixed) (a c : SlotWord α) :
    renderSlots (insertTwoSlots a c)
      (slotFactor (nextNumbering (nextNumbering k)) (splitMean (splitMean m e) none) (p.attachSecond
          i)) =
      renderSlots a (markedFactors k p m i.val) ++ [.prop (m e), .site (.idx (6 + (k i.val).val))]
          ++
        renderSlots c (markedFactors k p m i.val) := by
  rw [renderSlots_insertTwoSlots]
  have hi : p.extend (some i.val) = some i.val := by simp [i.property]
  have h (j : Option α) := congrFun
    (slotFactor_attach_some (nextNumbering k) (splitMean (splitMean m e) none) p.extend (some i.val)
        hi) j
  simp only [SlotPairing.attachSecond]
  have H : (fun z : α => if z = i.val then Factor.site (Letter.idx (6 + (k i.val).val))
        else slotFactor k m p z) = markedFactors k p m i.val := by
    funext z
    simp [markedFactors, Function.update_apply]
  simp [h, Function.comp_def, Function.update_apply, H, markedFactors]

/-- The factors if the new slots are paired with two different old slots. -/
theorem renderSlots_both_attached (k : α ≃ Fin n) (m : α → ℝ) (e : α) (p : SlotPairing α)
    (i j : p.Fixed) (hij : j.val ≠ i.val) (a c : SlotWord α) :
    renderSlots (insertTwoSlots a c)
      (slotFactor (nextNumbering (nextNumbering k)) (splitMean (splitMean m e) none)
        (p.attachTwo i j hij)) =
      renderSlots a (twiceMarkedFactors k p m i.val j.val) ++
        [.site (.idx (6 + (k i.val).val)), .site (.idx (6 + (k j.val).val))] ++
        renderSlots c (twiceMarkedFactors k p m i.val j.val) := by
  rw [renderSlots_insertTwoSlots]
  have hj : p.attach i.val i.property (some j.val) = some j.val := by
    simp [attach_some_of_ne _ _ hij, j.property]
  have h (l : Option α) := congrFun
    (slotFactor_attach_some (nextNumbering k) (splitMean (splitMean m e) none)
      (p.attach i.val i.property) (some j.val) hj) l
  simp only [SlotPairing.attachTwo]
  have H : (fun z : α => if z = j.val then Factor.site (Letter.idx (6 + (k j.val).val))
        else markedFactors k p m i.val z) = twiceMarkedFactors k p m i.val j.val := by
    funext z
    simp [twiceMarkedFactors, Function.update_apply]
  simp [h, Function.comp_def, Function.update_apply, H, twiceMarkedFactors, slotFactor_attach_old]

/-- The terms in which the new slots have no contact with the old ones. -/
def newSlotsTerm (d : ℝ) (k : α ≃ Fin n) (C : α → α → ℝ) (m : α → ℝ) (e : α)
    (a c : SlotWord α) (p : SlotPairing α) : ℝ :=
  traceBetween d a c (slotFactor k m p) [.prop (m e), .prop (m e)] +
    C e e * traceBetween d a c (slotFactor k m p) [.site (.idx (6 + n)), .site (.idx (6 + n))]

/-- The terms in which one new slot is paired with an old slot. -/
def oneContactTerm (d : ℝ) (k : α ≃ Fin n) (C : α → α → ℝ) (m : α → ℝ) (e : α)
    (a c : SlotWord α) (p : SlotPairing α) (i : p.Fixed) : ℝ :=
  C i.val e * (traceBetween d a c (markedFactors k p m i.val) [.site (.idx (6 + (k i.val).val)),
      .prop (m e)] +
      traceBetween d a c (markedFactors k p m i.val) [.prop (m e),
          .site (.idx (6 + (k i.val).val))])

/-- The terms in which the new slots are paired with two different old slots. -/
def twoContactsTerm (d : ℝ) (k : α ≃ Fin n) (C : α → α → ℝ) (m : α → ℝ) (e : α)
    (a c : SlotWord α) (p : SlotPairing α) (i j : p.Fixed) : ℝ :=
  C i.val e * C j.val e *
    (traceBetween d a c (twiceMarkedFactors k p m i.val j.val)
        [.site (.idx (6 + (k i.val).val)), .site (.idx (6 + (k j.val).val))] +
      traceBetween d a c (twiceMarkedFactors k p m i.val j.val)
        [.site (.idx (6 + (k j.val).val)), .site (.idx (6 + (k i.val).val))])

variable [Fintype α]

/-- The mean of a word with two more slots, by the number of contacts with the old slots. -/
theorem slotMoment_insertTwoSlots (d : ℝ) (k : α ≃ Fin n) (C : α → α → ℝ) (m : α → ℝ) (e : α)
    (a c : SlotWord α) :
    slotMoment d (nextNumbering (nextNumbering k)) (splitCovariance (splitCovariance C e) none)
        (splitMean (splitMean m e) none)
        (insertTwoSlots a c) =
      ∑ p : SlotPairing α, pairProduct k C p *
        ((newSlotsTerm d k C m e a c p + ∑ i : p.Fixed, oneContactTerm d k C m e a c p i) +
          ∑ z : {z : p.Fixed × p.Fixed // k z.1.val < k z.2.val},
            twoContactsTerm d k C m e a c p z.val.1 z.val.2) := by
  unfold slotMoment
  rw [SlotPairing.sum_option_twice k]
  apply Finset.sum_congr rfl
  intro p _
  simp only [mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · unfold newSlotsTerm
      rw [mul_add]
      -- Expand the pairing of the two extra slots separately from the fixed slots.
      simp only [renderSlots_two_unpaired, renderSlots_two_paired, traceBetween]
      have h₁ : pairProduct (nextNumbering (nextNumbering k)) (splitCovariance (splitCovariance C e)
          none) p.extend.extend =
          pairProduct k C p := by
        rw [pairProduct_extend, pairProduct_extend]
        rfl
      have h₂ : pairProduct (nextNumbering (nextNumbering k)) (splitCovariance (splitCovariance C e)
          none) p.attachBoth =
          pairProduct k C p * C e e := by
        change pairProduct (nextNumbering (nextNumbering k)) _ (p.extend.attach none
            (extend_none p)) = _
        rw [pairProduct_attach, pairProduct_extend]
        rfl
      rw [h₁, h₂, mul_assoc]
    · apply Finset.sum_congr rfl
      intro i _
      have h₁ : pairProduct (nextNumbering (nextNumbering k)) (splitCovariance (splitCovariance C e)
          none)
          (p.attach i.val i.property).extend = pairProduct k C p * C i.val e := by
        rw [pairProduct_extend, pairProduct_attach]
        rfl
      have h₂ : pairProduct (nextNumbering (nextNumbering k)) (splitCovariance (splitCovariance C e)
          none)
          (p.attachSecond i) = pairProduct k C p * C i.val e := by
        have hfix : p.extend (some i.val) = some i.val := by simp [i.property]
        change pairProduct (nextNumbering (nextNumbering k)) _ (p.extend.attach (some i.val) hfix) =
            _
        rw [pairProduct_attach, pairProduct_extend]
        rfl
      rw [h₁, h₂, renderSlots_first_attached, renderSlots_second_attached, oneContactTerm,
          traceBetween, traceBetween]
      ring
  · apply Finset.sum_congr rfl
    rintro ⟨⟨i, j⟩, hij⟩ _
    have h : i.val ≠ j.val := fun he => (ne_of_lt hij) (congrArg k he)
    have hd (i j : p.Fixed) (h : j.val ≠ i.val) :
        pairProduct (nextNumbering (nextNumbering k)) (splitCovariance (splitCovariance C e) none)
            (p.attachTwo i j h) =
          pairProduct k C p * C i.val e * C j.val e := by
      rw [SlotPairing.attachTwo, pairProduct_attach, pairProduct_attach]
      rfl
    rw [hd, hd, renderSlots_both_attached, renderSlots_both_attached, twiceMarkedFactors_comm k p m
        h.symm,
      twoContactsTerm, traceBetween, traceBetween]
    ring

/-! ### The derivative identity for abstract slots -/

variable {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ}

/-- The change of a covariance, of rank one. -/
def covarianceChange (C : α → α → ℝ) (e i j : α) : ℝ := -2 * C i e * C j e

/-- The change of a mean. -/
def meanChange (C : α → α → ℝ) (m : α → ℝ) (e i : α) : ℝ := -(2 * C i e * m e)

/-- The terms without contact are a multiple of the trace of the old word. -/
theorem newSlotsTerm_eq (d : ℝ) (k : α ≃ Fin n) (C : α → α → ℝ) (m : α → ℝ)
    (e : α) (a c : SlotWord α) (ha : HasFreshSlots (a ++ c)) (p : SlotPairing α) :
    newSlotsTerm d k C m e a c p =
      2 * traceBetween d a c (slotFactor k m p) [.prop (m e)] +
        (m e ^ 2 - 1 - d * C e e) * unitMassTrace d (renderSlots (a ++ c) (slotFactor k m p)) := by
  have hb := pairedF_renderSlots k m p ha
  rw [renderSlots_append] at hb
  have ht := pairedF_renderSlots (nextNumbering (nextNumbering k)) (splitMean (splitMean m e) none)
    p.attachBoth (hasFreshSlots_insertTwoSlots ha)
  rw [renderSlots_two_paired] at ht
  have hq : countF (6 + n) (renderSlots a (slotFactor k m p) ++ renderSlots c (slotFactor k m p)) =
      0 := by
    have h := ht (6 + n)
    simp only [countF_append, countF_idx, countF_nil, ite_true] at h ⊢
    omega
  have hsq := trace_prop_prop d (renderSlots a (slotFactor k m p)) (renderSlots c (slotFactor k m
      p)) (m e) hb
  unfold newSlotsTerm traceBetween
  simp only [renderSlots_append, List.append_assoc, List.cons_append, List.nil_append]
  rw [trace_idx_idx d _ _ (6 + n) hb hq]
  linear_combination hsq

/-- The terms with one contact give the change of the mean of an unpaired slot. -/
theorem oneContactTerm_eq (d : ℝ) (k : α ≃ Fin n) (C : α → α → ℝ) (m : α → ℝ) (e : α)
    (a c : SlotWord α) (ha : HasFreshSlots (a ++ c)) (p : SlotPairing α) (i : p.Fixed) :
    oneContactTerm d k C m e a c p i =
      2 * (C i.val e * traceBetween d a c (markedFactors k p m i.val)
          [.site (.idx (6 + (k i.val).val))]) +
        (-meanChange C m e i.val) * vectorTerm d (slotFactor k m p) (a ++ c) i.val := by
  let q := 6 + (k i.val).val
  let f := markedFactors k p m i.val
  have hq : 6 ≤ q := by dsimp [q]; omega
  have ht := pairedF_renderSlots (nextNumbering k) (splitMean m e) (p.attach i.val i.property)
      (hasFreshSlots_insertSlot ha)
  rw [renderSlots_insertSlot, slotFactor_attach_none] at ht
  have hf : slotFactor (nextNumbering k) (splitMean m e) (p.attach i.val i.property) ∘ some =
      f := by
    funext j
    exact slotFactor_attach_old k m e p i j
  rw [hf] at ht
  have hp := (pairedF_middle (renderSlots a f) [.site (.idx q)] (renderSlots c f)).mp ht
  have h := trace_prop_idx d (renderSlots a f) (renderSlots c f) (m e) q hp
  rw [← renderSlots_append, map_replaceIndex_renderSlots (a ++ c) f q (.vec 1) (ha.2.2.2 q hq),
    replaceIndex_markedFactors] at h
  unfold oneContactTerm traceBetween vectorTerm meanChange
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  linear_combination (C i.val e) * h

/-- The terms with two contacts give the change of the covariance of a pair. -/
theorem twoContactsTerm_eq (d : ℝ) (k : α ≃ Fin n) (C : α → α → ℝ) (m : α → ℝ)
    (e : α) (a c : SlotWord α) (ha : HasFreshSlots (a ++ c)) (p : SlotPairing α)
    (i j : p.Fixed) (hij : k i.val < k j.val) :
    twoContactsTerm d k C m e a c p i j =
      covarianceChange C e i.val j.val * unitMassTrace d
        (renderSlots (a ++ c) (slotFactor k m (p.join i.val j.val
          (fun he => (ne_of_lt hij) (congrArg k he)) i.property j.property))) := by
  let qi := 6 + (k i.val).val
  let qj := 6 + (k j.val).val
  let f := twiceMarkedFactors k p m i.val j.val
  have hij' : i.val ≠ j.val := fun he => (ne_of_lt hij) (congrArg k he)
  have hqj : 6 ≤ qj := by dsimp [qj]; omega
  have hneq : qj ≠ qi := fun h =>
    (ne_of_gt hij) (Fin.ext (Nat.add_left_cancel h))
  have ht := pairedF_renderSlots (nextNumbering (nextNumbering k)) (splitMean (splitMean m e) none)
    (p.attachTwo j i hij') (hasFreshSlots_insertTwoSlots ha)
  rw [renderSlots_both_attached, twiceMarkedFactors_comm k p m hij'.symm] at ht
  have hp := (pairedF_middle (renderSlots a f) [.site (.idx qj), .site (.idx qi)] (renderSlots c
      f)).mp ht
  have hc := trace_idx_idx_add_swap d (renderSlots a f) (renderSlots c f) hneq hp
  rw [← renderSlots_append, map_replaceIndex_renderSlots (a ++ c) f qj (.idx qi) (ha.2.2.2 qj hqj),
    replaceIndex_twiceMarkedFactors k p m i j hij] at hc
  unfold twoContactsTerm traceBetween covarianceChange
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  linear_combination (C i.val e * C j.val e) * hc

/-- The sum of the terms with two contacts, as a sum over the pairings with a marked pair. -/
theorem sum_twoContactsTerm (d : ℝ) (k : α ≃ Fin n) (C : α → α → ℝ) (m : α → ℝ)
    (e : α) (a c : SlotWord α) (ha : HasFreshSlots (a ++ c)) :
    (∑ p : SlotPairing α, ∑ z : {z : p.Fixed × p.Fixed // k z.1.val < k z.2.val},
      pairProduct k C p * twoContactsTerm d k C m e a c p z.val.1 z.val.2) =
      sumMarkedPairs d k C (covarianceChange C e) m (a ++ c) := by
  let R : (Σ p : SlotPairing α, {i : α // k i < k (p i)}) → ℝ := fun z =>
    (∏ j ∈ Finset.univ.erase z.2.val, pairFactor k C z.1 j) *
      covarianceChange C e z.2.val (z.1 z.2.val) * unitMassTrace d (renderSlots (a ++ c)
          (slotFactor k m z.1))
  unfold sumMarkedPairs
  change _ = ∑ p, ∑ i, R ⟨p, i⟩
  rw [← Fintype.sum_sigma R, ← (SlotPairing.joinFixedEquiv k).sum_comp R, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  rintro ⟨⟨i, j⟩, h⟩ _
  let u := p.join i.val j.val (fun he => (ne_of_lt h) (congrArg k he)) i.property j.property
  change _ = (∏ l ∈ Finset.univ.erase i.val, pairFactor k C u l) *
    covarianceChange C e i.val (u i.val) * unitMassTrace d (renderSlots (a ++ c) (slotFactor k m u))
  have hu : u i.val = j.val := by simp [u, join_apply]
  rw [twoContactsTerm_eq d k C m e a c ha p i j h, prod_erase_join k C p i j h, hu, mul_assoc]

/-- **Two copies of a slot minus twice one copy** give the change of the mean of the word. -/
theorem slotMoment_insertion_identity (d : ℝ) (k : α ≃ Fin n) (C : α → α → ℝ) (m : α → ℝ) (e : α)
    (a c : SlotWord α) (ha : HasFreshSlots (a ++ c)) :
    slotMoment d (nextNumbering (nextNumbering k)) (splitCovariance (splitCovariance C e) none)
        (splitMean (splitMean m e) none)
        (insertTwoSlots a c) -
      2 * slotMoment d (nextNumbering k) (splitCovariance C e) (splitMean m e) (insertSlot a c) =
        (m e ^ 2 - 1 - d * C e e) * slotMoment d k C m (a ++ c) +
          sumMarkedMeans d k C m (meanChange C m e) (a ++ c) +
          sumMarkedPairs d k C (covarianceChange C e) m (a ++ c) := by
  rw [slotMoment_insertTwoSlots, slotMoment_insertSlot, ← sum_twoContactsTerm d k C m e a c ha]
  unfold sumMarkedMeans slotMoment
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have hm :
      (∑ i : p.Fixed, oneContactTerm d k C m e a c p i) =
        2 * (∑ i : p.Fixed, C i.val e *
          traceBetween d a c (markedFactors k p m i.val) [.site (.idx (6 + (k i.val).val))]) +
        ∑ i : p.Fixed,
          (-meanChange C m e i.val) * vectorTerm d (slotFactor k m p) (a ++ c) i.val := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => oneContactTerm_eq d k C m e a c ha p i
  rw [newSlotsTerm_eq d k C m e a c ha, hm]
  simp only [mul_assoc, ← Finset.mul_sum, markedFactors]
  ring

/-! ### The zero-length split of a word -/

variable {α β γ : Type*}

/-- Two renamings in succession. -/
@[simp] theorem mapSlots_mapSlots (f : α → β) (g : β → γ) (l : SlotWord α) :
    mapSlots g (mapSlots f l) = mapSlots (g ∘ f) l := by
  unfold mapSlots
  rw [List.map_map]
  apply List.map_congr_left
  rintro (a | i) _ <;> rfl

/-- Fixed factors do not change under a renaming. -/
@[simp] theorem mapSlots_map_inl (f : α → β) (l : List (Factor ℝ)) :
    mapSlots f (l.map Sum.inl) = l.map Sum.inl := by
  simp [mapSlots, List.map_map, Function.comp_def]

/-- Renaming by the identity. -/
@[simp] theorem mapSlots_id (l : SlotWord α) : mapSlots id l = l := by
  unfold mapSlots
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  rintro (a | i) _ <;> rfl

/-- At an old point, a new unit point only shifts the number of the slot. -/
theorem mapSlots_pointSlots_shift (v : PhotonWord) (pr ki : Letter ℝ) (e : ℕ) (he : e < lineCount v)
    (j : Fin (insertPoint .unit v e).length) (i : Fin v.length)
    (hij : j.val = if i.val < e + 1 then i.val else i.val + 1)
    (hpt : (insertPoint .unit v e).get j = v.get i) :
    mapSlots (splitLineEquiv v e he).symm (pointSlots (insertPoint .unit v e) pr ki j) =
      mapSlots some (pointSlots v pr ki i) := by
  have hgap := lineCount_insertPoint v .unit he
  have h : j.val < lineCount (insertPoint .unit v e) ↔ i.val < lineCount v := by
    rw [hgap, hij]
    split <;> omega
  unfold pointSlots
  rw [hpt, mapSlots_append, mapSlots_append, mapSlots_map_inl, mapSlots_map_inl]
  by_cases hi : i.val < lineCount v
  · have hj := h.mpr hi
    rw [dite_eq_left hi, dite_eq_left hj]
    have hh : (splitLineEquiv v e he) (some ⟨i.val, hi⟩) = ⟨j.val, hj⟩ := by
      apply Fin.ext
      rw [splitLineEquiv_some]
      exact hij.symm
    have hh' := (splitLineEquiv v e he).symm_apply_eq.mpr hh.symm
    simp [mapSlots, hh']
  · rw [dite_eq_right hi, dite_eq_right (fun hj => hi (h.mp hj))]
    rfl

/-- The new unit point has the slot of the new line and no fixed factors. -/
theorem mapSlots_pointSlots_insert (v : PhotonWord) (pr ki : Letter ℝ) (e : ℕ)
    (he : e < lineCount v) (j : Fin (insertPoint .unit v e).length) (hj : j.val = e + 1) :
    mapSlots (splitLineEquiv v e he).symm (pointSlots (insertPoint .unit v e) pr ki j) =
        [.inr none] := by
  have hgap := lineCount_insertPoint v .unit he
  have hi : j.val < lineCount (insertPoint .unit v e) := by rw [hgap, hj]; omega
  have hpt : (insertPoint .unit v e).get j = .unit := by
    have hp : e + 1 < (insertPoint .unit v e).length := hj ▸ j.isLt
    have h := List.getElem_insertIdx_self (l := v) (x := (.unit : Point 4)) (i := e + 1) hp
    have heq : j = (⟨e + 1, hp⟩ : Fin (insertPoint .unit v e).length) := Fin.ext hj
    rw [heq]
    exact h
  have hl : (splitLineEquiv v e he none) = ⟨j.val, hi⟩ := Fin.ext hj.symm
  have hl' := (splitLineEquiv v e he).symm_apply_eq.mpr hl.symm
  rw [pointSlots, hpt, dite_eq_left hi]
  simp [pointFactors, mapSlots, hl']

/-- The list of the slots of all points gets one new entry. -/
theorem map_pointSlotLists_insert (v : PhotonWord) (pr ki : Letter ℝ) (e : ℕ)
    (he : e < lineCount v) :
    (pointSlotLists (insertPoint .unit v e) pr ki).map (mapSlots (splitLineEquiv v e he).symm) =
      ((pointSlotLists v pr ki).map (mapSlots some)).insertIdx (e + 1) [.inr none] := by
  have hp : e + 1 ≤ v.length := by unfold lineCount at he; omega
  have hl : (insertPoint .unit v e).length = v.length + 1 :=
    List.length_insertIdx_of_le_length hp _
  apply List.ext_getElem
  · simp [pointSlotLists, List.length_insertIdx_of_le_length, hl, hp]
  · intro j hj₁ hj₂
    simp only [pointSlotLists, List.length_map, List.length_ofFn] at hj₁
    simp only [pointSlotLists, List.getElem_map, List.getElem_ofFn]
    rcases lt_trichotomy j (e + 1) with hj | hj | hj
    · rw [List.getElem_insertIdx_of_lt hj,
        List.getElem_map, List.getElem_ofFn]
      exact mapSlots_pointSlots_shift v pr ki e he ⟨j, hj₁⟩ ⟨j, by omega⟩
        (by simp [hj]) (List.getElem_insertIdx_of_lt (l := v) (x := Point.unit) hj hj₁)
    · subst j
      have hj₂' : e + 1 < (((List.ofFn (pointSlots v pr ki)).map (mapSlots some)).insertIdx
          (e + 1) [.inr none]).length := hj₂
      rw [List.getElem_insertIdx_self hj₂']
      exact mapSlots_pointSlots_insert v pr ki e he ⟨e + 1, hj₁⟩ rfl
    · rw [List.getElem_insertIdx_of_gt hj, List.getElem_map, List.getElem_ofFn]
      have h : ¬ j - 1 < e + 1 := by omega
      exact mapSlots_pointSlots_shift v pr ki e he ⟨j, hj₁⟩ ⟨j - 1, by omega⟩
        (by simp [h]; omega) (List.getElem_insertIdx_of_gt (l := v) (x := Point.unit) hj hj₁)

/-- Renaming the slots of a list of words in reverse order. -/
theorem mapSlots_reverse_flatten (l : List (SlotWord α)) (f : α → β) :
    mapSlots f l.reverse.flatten = (l.map (mapSlots f)).reverse.flatten := by
  unfold mapSlots
  rw [List.map_flatten, List.map_reverse]

/-- The part of the word after the new point. -/
theorem mapSlots_slotsAfter_insert (v : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (e : ℕ)
    (he : e < lineCount v) :
    mapSlots (splitLineEquiv v e he).symm (slotsAfter (insertPoint .unit v e) F pr ki e) =
      mapSlots some (slotsAfter v F pr ki e) ++ [.inr none] := by
  have hp : e + 1 ≤ v.length := by unfold lineCount at he; omega
  unfold slotsAfter
  simp only [mapSlots_append, mapSlots_map_inl, mapSlots_reverse_flatten, List.append_assoc,
      List.map_drop]
  rw [map_pointSlotLists_insert]
  let l := (pointSlotLists v pr ki).map (mapSlots some)
  have hh : e + 1 ≤ l.length := by simpa [l, pointSlotLists] using hp
  change _ ++ ((l.insertIdx (e + 1) [.inr none]).drop (e + 1)).reverse.flatten =
    _ ++ ((l.drop (e + 1)).reverse.flatten ++ _)
  rw [insertIdx_eq_take_append_drop _ _ _ hh, List.drop_left' (by simp [min_eq_left hh])]
  simp [List.reverse_cons, List.flatten_append]

/-- The part of the word up to the new point. -/
theorem mapSlots_slotsBefore_insert (v : PhotonWord) (pr ki : Letter ℝ) (e : ℕ)
    (he : e < lineCount v) :
    mapSlots (splitLineEquiv v e he).symm (slotsBefore (insertPoint .unit v e) pr ki e) =
      mapSlots some (slotsBefore v pr ki e) := by
  unfold slotsBefore
  simp only [mapSlots_reverse_flatten, List.map_take]
  rw [map_pointSlotLists_insert, List.take_insertIdx_eq_take_of_le _ _ _ _ le_rfl]

/-- The word with a new unit point is the word with a new slot. -/
theorem mapSlots_wordSlots_insert (v : PhotonWord) (F : List (Factor ℝ)) (pr ki : Letter ℝ) (e : ℕ)
    (he : e < lineCount v) :
    mapSlots (splitLineEquiv v e he).symm (wordSlots (insertPoint .unit v e) F pr ki) =
      insertSlot (slotsAfter v F pr ki e) (slotsBefore v pr ki e) := by
  rw [wordSlots_split (insertPoint .unit v e) F pr ki e, mapSlots_append,
      mapSlots_slotsAfter_insert, mapSlots_slotsBefore_insert]
  simp [insertSlot, List.append_assoc]

/-- A new line of length zero does not change the Gaussian weight. -/
theorem gaussianWeight_insertUnit (v : PhotonWord) (d : ℝ) (t : Times) (e : ℕ)
    (he : e < lineCount v) (s : ℕ → ℝ) :
    gaussianWeight (insertPoint .unit v e) d t 1 (fun j => insertZeroLine (e + 1) s j) =
      gaussianWeight v d t 1 (fun j => s j) := by
  obtain ⟨hA, hr⟩ := gram_source_insertUnit v e he t s
  simp [gaussianWeight, exponent, gramInv, hA, hr]

/-- The covariances of the lines with the new line. -/
theorem lineCovariance_insertUnit (v : PhotonWord) (t : Times) (e : Fin (lineCount v)) (s : ℕ → ℝ)
    (i j : Option (Fin (lineCount v))) :
    lineCovariance (insertPoint .unit v e) t (fun l => insertZeroLine (e.val + 1) s l)
        (splitLineEquiv v e e.isLt i) (splitLineEquiv v e e.isLt j) =
      splitCovariance (lineCovariance v t (fun l => s l)) e i j := by
  unfold lineCovariance splitCovariance gramInv
  rw [lineVector_insertUnit, lineVector_insertUnit, (gram_source_insertUnit v e e.isLt t s).1]
  cases i <;> cases j <;> rfl

/-- The means of the lines with the new line. -/
theorem lineMean_insertUnit (v : PhotonWord) (t : Times) (e : Fin (lineCount v)) (s : ℕ → ℝ)
    (i : Option (Fin (lineCount v))) :
    lineMean (insertPoint .unit v e) t (fun l => insertZeroLine (e.val + 1) s l) (splitLineEquiv v e
        e.isLt i) =
      splitMean (lineMean v t (fun l => s l)) e i := by
  obtain ⟨hA, hr⟩ := gram_source_insertUnit v e e.isLt t s
  unfold lineMean splitMean gramInv
  rw [lineVector_insertUnit, hA, hr]
  cases i <;> rfl

/-! ### Transport back to the word moments -/

/-- A renaming of the slots does not change the position of a new slot. -/
theorem mapSlots_insertSlot {α β : Type*} (f : α ≃ β) (a c : SlotWord α) :
    mapSlots (Equiv.optionCongr f) (insertSlot a c) = insertSlot (mapSlots f a) (mapSlots f c) := by
  unfold insertSlot
  rw [show Sum.inr (none : Option α) :: mapSlots some c = [.inr none] ++ mapSlots some c from rfl]
  rw [show Sum.inr (none : Option β) :: mapSlots some (mapSlots f c) =
    [.inr none] ++ mapSlots some (mapSlots f c) from rfl]
  simp only [mapSlots_append, mapSlots_mapSlots]
  rfl

/-- The mean of a word for any numbering of its lines. -/
theorem traceMoment_eq_slotMoment {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (v : PhotonWord) (d : ℝ) (t : Times) (s : Fin (lineCount v) → ℝ)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (k : α ≃ Fin n)
    (C : α → α → ℝ) (m : α → ℝ) (l : SlotWord α) (f : α ≃ Fin (lineCount v))
    (hl : mapSlots f.symm (wordSlots v F pr ki) = l)
    (hC : ∀ i j, lineCovariance v t s (f i) (f j) = C i j)
    (hm : ∀ i, lineMean v t s (f i) = m i)
    (hsym : ∀ i j, C i j = C j i) (hfresh : ∀ q ≥ 6, countF q (fixedFactors l) = 0) :
    traceMoment v d F pr ki t 1 s = slotMoment d k C m l := by
  have hl' : mapSlots f l = wordSlots v F pr ki := by
    rw [← hl, mapSlots_mapSlots, show f ∘ f.symm = id from funext f.apply_symm_apply, mapSlots_id]
  have hn : n = lineCount v := by
    simpa using Fintype.card_congr (k.symm.trans f)
  subst n
  rw [← slotMoment_wordSlots, ← hl', slotMoment_reindex d f]
  simp only [Equiv.trans_refl]
  rw [show (fun i j => lineCovariance v t s (f i) (f j)) = C from funext fun i => funext (hC i),
    show lineMean v t s ∘ f = m from funext hm]
  exact slotMoment_renumber d f k C hsym m l hfresh

/-- The mean of the word with a new unit point is that of the word with a new slot. -/
theorem traceMoment_insertUnit (v : PhotonWord) (d : ℝ) (t : Times) (s : ℕ → ℝ)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (e : Fin (lineCount v))
    (ha : HasFreshSlots (wordSlots v F pr ki))
    (hsym : ∀ i j, lineCovariance v t (fun l => s l) i j = lineCovariance v t (fun l => s l) j i) :
    traceMoment (insertPoint .unit v e) d F pr ki t 1 (fun j => insertZeroLine (e.val + 1) s j) =
      slotMoment d (nextNumbering (Equiv.refl (Fin (lineCount v)))) (splitCovariance (lineCovariance
          v t (fun l => s l)) e)
        (splitMean (lineMean v t (fun l => s l)) e) (insertSlot (slotsAfter v F pr ki e)
            (slotsBefore v pr ki e)) := by
  rw [wordSlots_split v F pr ki e] at ha
  refine traceMoment_eq_slotMoment _ _ _ _ _ _ _ _ _ _ _ (splitLineEquiv v e e.isLt)
    (mapSlots_wordSlots_insert v F pr ki e e.isLt) (lineCovariance_insertUnit v t e s)
        (lineMean_insertUnit v t e s) ?_
    (hasFreshSlots_insertSlot ha).2.2.2
  intro i j
  exact hsym _ _

/-- The line that is split keeps its number. -/
theorem splitLineEquiv_some_self (v : PhotonWord) (e : Fin (lineCount v)) :
    (splitLineEquiv v e e.isLt (some e)).val = e.val := by
  rw [splitLineEquiv_some, ite_eq_left (Nat.lt_succ_self _)]

/-- The mean of the word with two new unit points is that of the word with two new slots. -/
theorem traceMoment_insertUnit_twice (v : PhotonWord) (d : ℝ) (t : Times) (s : ℕ → ℝ)
    (F : List (Factor ℝ)) (pr ki : Letter ℝ) (e : Fin (lineCount v))
    (ha : HasFreshSlots (wordSlots v F pr ki))
    (hsym : ∀ i j, lineCovariance v t (fun l => s l) i j = lineCovariance v t (fun l => s l) j i) :
    traceMoment (insertPoint .unit (insertPoint .unit v e) e) d F pr ki t 1
        (fun j => insertZeroLine (e.val + 1) (insertZeroLine (e.val + 1) s) j) =
      slotMoment d (nextNumbering (nextNumbering (Equiv.refl (Fin (lineCount v)))))
        (splitCovariance (splitCovariance (lineCovariance v t (fun l => s l)) e) none)
        (splitMean (splitMean (lineMean v t (fun l => s l)) e) none)
        (insertTwoSlots (slotsAfter v F pr ki e) (slotsBefore v pr ki e)) := by
  rw [wordSlots_split v F pr ki e] at ha
  let v₁ := insertPoint .unit v e
  let s₁ := insertZeroLine (e.val + 1) s
  let f₁ := splitLineEquiv v e e.isLt
  let e₁ := f₁ (some e)
  let f₂ := splitLineEquiv v₁ e₁ e₁.isLt
  let f := (Equiv.optionCongr f₁).trans f₂
  have he₁ : e₁.val = e.val := splitLineEquiv_some_self v e
  have hn : mapSlots f.symm (wordSlots (insertPoint .unit v₁ e₁) F pr ki) =
      insertTwoSlots (slotsAfter v F pr ki e) (slotsBefore v pr ki e) := by
    have hf : (f.symm : _ → _) = (Equiv.optionCongr f₁.symm) ∘ f₂.symm := rfl
    rw [hf, ← mapSlots_mapSlots, mapSlots_wordSlots_insert v₁ F pr ki e₁ e₁.isLt,
        mapSlots_insertSlot]
    dsimp only [f₁, v₁]
    rw [he₁]
    rw [mapSlots_slotsAfter_insert v F pr ki e e.isLt, mapSlots_slotsBefore_insert v pr ki e e.isLt]
    rfl
  have hequiv (i : Option (Option (Fin (lineCount v)))) :
      oldSlot e₁ ((Equiv.optionCongr f₁) i) = f₁ (i.elim (some e) id) := by
    cases i <;> rfl
  have hcollapse (i : Option (Option (Fin (lineCount v)))) :
      oldSlot e (i.elim (some e) id) = oldSlot e (oldSlot none i) := by
    cases i <;> rfl
  have hcov (i j : Option (Option (Fin (lineCount v)))) :
      lineCovariance (insertPoint .unit v₁ e₁) t (fun l => insertZeroLine (e₁.val + 1) s₁ l) (f i)
          (f j) =
        splitCovariance (splitCovariance (lineCovariance v t (fun l => s l)) e) none i j := by
    change lineCovariance (insertPoint .unit v₁ e₁) t _ (f₂ ((Equiv.optionCongr f₁) i))
      (f₂ ((Equiv.optionCongr f₁) j)) = _
    rw [lineCovariance_insertUnit]
    unfold splitCovariance
    rw [hequiv, hequiv]
    change lineCovariance v₁ t (fun l => s₁ l) (splitLineEquiv v e e.isLt (i.elim (some e) id))
      (splitLineEquiv v e e.isLt (j.elim (some e) id)) = _
    rw [lineCovariance_insertUnit]
    unfold splitCovariance
    rw [hcollapse, hcollapse]
  have hmean (i : Option (Option (Fin (lineCount v)))) :
      lineMean (insertPoint .unit v₁ e₁) t (fun l => insertZeroLine (e₁.val + 1) s₁ l) (f i) =
        splitMean (splitMean (lineMean v t (fun l => s l)) e) none i := by
    change lineMean (insertPoint .unit v₁ e₁) t _ (f₂ ((Equiv.optionCongr f₁) i)) = _
    rw [lineMean_insertUnit]
    unfold splitMean
    rw [hequiv]
    change lineMean v₁ t (fun l => s₁ l) (splitLineEquiv v e e.isLt (i.elim (some e) id)) = _
    rw [lineMean_insertUnit]
    unfold splitMean
    rw [hcollapse]
  have ht := traceMoment_eq_slotMoment (insertPoint .unit v₁ e₁) d t (fun l =>
      insertZeroLine (e₁.val + 1) s₁ l)
    F pr ki (nextNumbering (nextNumbering (Equiv.refl (Fin (lineCount v))))) _ _ _ f hn hcov hmean
    (fun _ _ => hsym _ _) (hasFreshSlots_insertTwoSlots ha).2.2.2
  exact (congrArg (fun x : ℕ => traceMoment (insertPoint .unit v₁ x) d F pr ki t 1
    (fun l => insertZeroLine (x + 1) s₁ l)) he₁).symm.trans ht

/-! ### The derivative in one length -/

/-- **The derivative in the length of a line** inserts unit points in this line. -/
theorem hasDerivAt_slowIntegrand :
    ∀ v (d : ℝ), ∀ t ∈ orth Photon, ∀ F pr ki,
      (∀ i, v.count (.photon i) = 0 ∨ v.count (.photon i) = 2) → HasClosedIndices F pr ki v →
      ∀ s : ℕ → ℝ, (∀ e, 0 ≤ s e) → ∀ e < lineCount v,
      HasDerivAt (fun x => slowIntegrand v d t F pr ki (Function.update s e x))
        (slowIntegrand (insertPoint .unit (insertPoint .unit v e) e) d t F pr ki
            (insertZeroLine (e + 1) (insertZeroLine (e + 1) s)) -
          2 * slowIntegrand (insertPoint .unit v e) d t F pr ki
            (insertZeroLine (e + 1) s)) (s e) := by
  intro v d t ht F pr ki _ hF s hs e he
  let i : Fin (lineCount v) := ⟨e, he⟩
  let s₀ : Fin (lineCount v) → ℝ := fun j => s j
  let S (x : ℝ) := Function.update s₀ i x
  let a := slotsAfter v F pr ki e
  let c := slotsBefore v pr ki e
  have hv : 0 < v.length := by unfold lineCount at he; omega
  have ha := hasFreshSlots_wordSlots v F pr ki hv hF
  have hw : wordSlots v F pr ki = a ++ c := wordSlots_split v F pr ki e
  have hok : HasFreshSlots (a ++ c) := hw ▸ ha
  have hup (x : ℝ) : (fun j : Fin (lineCount v) => Function.update s e x j.val) = S x := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [S, i]
    · have hj' : j.val ≠ e := fun h => hj (Fin.ext h)
      simp [S, Function.update_of_ne hj, Function.update_of_ne hj', s₀]
  have hp : (gram v t s₀).PosDef := gram_posDef v ht fun j => hs j
  have hsym (j l : Fin (lineCount v)) : lineCovariance v t s₀ j l = lineCovariance v t s₀ l j := by
    unfold lineCovariance
    rw [gramInv_comm v t s₀]
  have hC (j l : Fin (lineCount v)) :
      HasDerivAt (fun x => lineCovariance v t (S x) j l)
        (covarianceChange (lineCovariance v t s₀) i j l) (s e) := by
    refine ((hasDerivAt_gramInv i hp (lineVector v j) (lineVector v l)).div_const 2).congr_deriv ?_
    simp only [lineCovariance, covarianceChange]
    rw [gramInv_comm v t s₀ (lineVector v i) (lineVector v l)]
    ring
  have hm (j : Fin (lineCount v)) :
      HasDerivAt (fun x => lineMean v t (S x) j)
        (meanChange (lineCovariance v t s₀) (lineMean v t s₀) i j) (s e) := by
    refine (hasDerivAt_lineMean i hp j).congr_deriv ?_
    unfold meanChange lineCovariance
    ring
  have hW := hasDerivAt_gaussianWeight i d hp
  have hM := hasDerivAt_slotMoment d (Equiv.refl _) (a ++ c) hok hC hm
  have hD := hW.mul hM
  refine hD.congr_of_eventuallyEq (Eventually.of_forall (fun x => ?_)) |>.congr_deriv ?_
  · change gaussianWeight v d t 1 (fun j => Function.update s e x j.val) *
      traceMoment v d F pr ki t 1 (fun j => Function.update s e x j.val) = _
    rw [hup, ← slotMoment_wordSlots, hw]
    rfl
  · have hS : S (s e) = s₀ := Function.update_eq_self i s₀
    simp only [show s₀ i = s e from rfl, hS,
      show Function.update s₀ i (s e) = s₀ from hS]
    unfold slowIntegrand
    rw [gaussianWeight_insertUnit (insertPoint .unit v e) d t e
        (by rw [lineCount_insertPoint v .unit he]; omega),
      gaussianWeight_insertUnit v d t e he]
    rw [traceMoment_insertUnit_twice v d t s F pr ki i ha hsym, traceMoment_insertUnit v d t s F pr
        ki i ha hsym]
    change _ = gaussianWeight v d t 1 s₀ *
      slotMoment d (nextNumbering (nextNumbering (Equiv.refl (Fin (lineCount v)))))
        (splitCovariance (splitCovariance (lineCovariance v t s₀) i) none)
            (splitMean (splitMean (lineMean v t s₀) i) none)
        (insertTwoSlots a c) -
      2 * (gaussianWeight v d t 1 s₀ * slotMoment d (nextNumbering (Equiv.refl (Fin (lineCount v))))
        (splitCovariance (lineCovariance v t s₀) i) (splitMean (lineMean v t s₀) i) (insertSlot a
            c))
    let P := slotMoment_insertion_identity d (Equiv.refl _) (lineCovariance v t s₀) (lineMean v t
        s₀) i a c hok
    unfold lineCovariance at P ⊢
    linear_combination -(gaussianWeight v d t 1 s₀) * P

end

end QED.FourLoop.GroupV.Word

end
