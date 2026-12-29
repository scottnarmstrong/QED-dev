/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.WordTerms

/-!
# A self-energy is the sum over its skeletons with strings in the gaps

A renaming of the photons brings the first ends of the photons of a word into a fixed order. So it
is enough to compare the terms in which they have this order, and this is done by evaluation.

* `FormalWords.proper_eq_sum_skeletons`: the sum over the irreducible words with all
  powers of the mass is the sum over the skeletons with a string in each gap.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical List

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

namespace WordSum

section FirstOccurrences

/-- The photons of a word in the order of their first ends. -/
private def firsts : List Photon → List Photon
  | [] => []
  | i :: w => i :: (firsts w).filter (· != i)

/-- `firsts` has the same photons as the word. -/
private theorem mem_firsts (w : List Photon) (i : Photon) : i ∈ firsts w ↔ i ∈ w :=
    by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [firsts, List.mem_cons, List.mem_filter, bne_iff_ne, ih]
    by_cases h : i = j <;> simp [h]

/-- The order of the first ends for a part of the photons. -/
private theorem firsts_filter (w : List Photon) (p : Photon → Bool) :
    firsts (w.filter p) = (firsts w).filter p := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases hi : p i
    · simp only [List.filter_cons_of_pos hi, firsts, ih, List.filter_filter, Bool.and_comm]
    · simp only [List.filter_cons_of_neg hi, firsts, ih, List.filter_filter]
      have h : (fun j : Photon => p j && (j != i)) = p := by
        funext j
        by_cases he : j = i <;> simp [he, hi]
      rw [h]

/-- `firsts` has no repetition. -/
private theorem nodup_firsts (w : List Photon) : (firsts w).Nodup := by
  induction w with
  | nil => exact List.nodup_nil
  | cons i w ih =>
    exact List.nodup_cons.mpr ⟨by simp, ih.filter _⟩

/-- The meaning of `inOrder`. -/
private theorem inOrder_iff (w fresh : List Photon) (hn : fresh.Nodup) :
    inOrder w fresh = true ↔ (firsts w).filter fresh.contains = fresh := by
  induction w generalizing fresh with
  | nil => cases fresh <;> simp [inOrder, firsts]
  | cons i w ih =>
    by_cases hi : i ∈ fresh
    · cases fresh with
      | nil => simp at hi
      | cons j fresh =>
        by_cases he : j = i
        · subst j
          obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
          have hf : (fun x : Photon => (i :: fresh).contains x && (x != i)) = fresh.contains := by
            funext x
            by_cases hx : x = i
            · subst x
              simp [hnot]
            · simp [hx]
          simp only [inOrder, nextFresh, List.head?_cons, beq_self_eq_true,
              ite_true,
            List.tail_cons, firsts, List.filter_cons_of_pos (List.contains_iff_mem.mpr hi),
            List.filter_filter, hf, List.cons.injEq, true_and]
          exact ih fresh htail
        · have hh : ((some j : Option Photon) == some i) = false :=
            beq_eq_false_iff_ne.mpr (by simpa)
          have hc := List.contains_iff_mem.mpr hi
          simp only [inOrder, nextFresh, List.head?_cons, hh, Bool.false_eq_true,
              ite_false, hc,
            ite_true, firsts, List.filter_cons_of_pos hc, List.cons.injEq]
          simp [Ne.symm he]
    · have hcn : ¬ fresh.contains i := fun h => hi (List.contains_iff_mem.mp h)
      have hc : fresh.contains i = false := Bool.eq_false_iff.mpr hcn
      have hh : (fresh.head? == some i) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hi (List.mem_of_head? h))
      have hf : (fun x : Photon => fresh.contains x && (x != i)) = fresh.contains := by
        funext x
        by_cases hx : x = i <;> simp [hx, hi]
      simp only [inOrder, nextFresh, hh, hc, Bool.false_eq_true, ite_false,
          firsts,
        List.filter_cons_of_neg hcn, List.filter_filter, hf]
      exact ih fresh hn

/-- The meaning of `inOrderPrefix`. -/
private theorem inOrderPrefix_iff (w fresh : List Photon) (hn : fresh.Nodup) :
    inOrderPrefix w fresh = true ↔ (firsts w).filter fresh.contains <+: fresh := by
  induction w generalizing fresh with
  | nil => cases fresh <;> simp [inOrderPrefix, firsts]
  | cons i w ih =>
    by_cases hi : i ∈ fresh
    · cases fresh with
      | nil => simp at hi
      | cons j fresh =>
        by_cases he : j = i
        · subst j
          obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
          have hf : (fun x : Photon => (i :: fresh).contains x && (x != i)) = fresh.contains := by
            funext x
            by_cases hx : x = i
            · subst x
              simp [hnot]
            · simp [hx]
          simp only [inOrderPrefix, nextFresh, List.head?_cons, beq_self_eq_true,
              ite_true,
            List.tail_cons, firsts, List.filter_cons_of_pos (List.contains_iff_mem.mpr hi),
            List.filter_filter, hf, List.cons_prefix_cons, true_and]
          exact ih fresh htail
        · have hh : ((some j : Option Photon) == some i) = false :=
            beq_eq_false_iff_ne.mpr (by simpa)
          have hc := List.contains_iff_mem.mpr hi
          simp only [inOrderPrefix, nextFresh, List.head?_cons, hh,
              Bool.false_eq_true, ite_false, hc,
            ite_true, firsts, List.filter_cons_of_pos hc, List.cons_prefix_cons]
          simp [Ne.symm he]
    · have hcn : ¬ fresh.contains i := fun h => hi (List.contains_iff_mem.mp h)
      have hc : fresh.contains i = false := Bool.eq_false_iff.mpr hcn
      have hh : (fresh.head? == some i) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hi (List.mem_of_head? h))
      have hf : (fun x : Photon => fresh.contains x && (x != i)) = fresh.contains := by
        funext x
        by_cases hx : x = i <;> simp [hx, hi]
      simp only [inOrderPrefix, nextFresh, hh, hc, Bool.false_eq_true, ite_false,
          firsts,
        List.filter_cons_of_neg hcn, List.filter_filter, hf]
      exact ih fresh hn

/-- `ordersFresh` is a part of `orders`. -/
private theorem ordersFresh_eq (n : ℕ) (xs fresh : List Photon) :
    ordersFresh n xs fresh = (orders n xs).filter (fun w => inOrder w
        fresh) := by
  induction n generalizing xs fresh with
  | zero => cases fresh <;> rfl
  | succ n ih =>
    rw [ordersFresh, orders, List.filter_flatMap]
    apply congrArg (fun f => xs.dedup.flatMap f)
    funext i
    rw [List.filter_map]
    cases h : nextFresh fresh i with
    | none => simp [Function.comp_def, inOrder, h]
    | some rest => simp [Function.comp_def, inOrder, h, ih]

/-- A photon has at most two ends in the orders of `T ++ T`. -/
private theorem count_le_two_of_mem_orders {T w : List Photon} (hT : T.Nodup)
    (hw : w ∈ orders (2 * T.length) (T ++ T)) (j : Photon) : w.count j ≤ 2 := by
  have hl : (T ++ T).length = 2 * T.length := by simp [Nat.two_mul]
  rw [((mem_orders hl).mp hw).count_eq, List.count_append]
  by_cases hj : j ∈ T
  · simp [List.count_eq_one_of_mem hT hj]
  · simp [List.count_eq_zero.mpr hj]

/-- An irreducible word on `T` has exactly the photons of `T`. -/
private theorem mem_iff_of_mem_irreducibleLists {T w : List Photon} (hT : T.Nodup) (hw :
    w ∈ irreducibleLists T)
    (i : Photon) : i ∈ w ↔ i ∈ T := by
  simpa only [List.mem_toFinset] using Finset.ext_iff.mp ((mem_irreducibleLists hT).mp
      hw).2.1 i

/-- A photon has at most two ends in an irreducible word. -/
private theorem count_le_two_of_mem_irreducibleLists {T w : List Photon} (hT :
    T.Nodup) (hw : w ∈ irreducibleLists T)
    (i : Photon) : w.count i ≤ 2 := by
  have h := (mem_irreducibleLists hT).mp hw
  by_cases hi : i ∈ w
  · rw [h.2.2.1 i (List.mem_toFinset.mpr ((mem_iff_of_mem_irreducibleLists hT hw i).mp hi))]
  · simp [List.count_eq_zero.mpr hi]

/-- `irreducibleListsFresh` is a part of `irreducibleLists`. -/
private theorem irreducibleListsFresh_eq {T : List Photon} (hT : T.Nodup) :
    irreducibleListsFresh T = (irreducibleLists T).filter fun w => firsts w
        == T := by
  have hcover : (orders (2 * T.length) (T ++ T)).filter isCoveredFast =
      (orders (2 * T.length) (T ++ T)).filter isCovered :=
    List.filter_congr (fun w hw => isCoveredFast_eq (count_le_two_of_mem_orders hT
        hw))
  have hfirst (w : List Photon) (hw : w ∈ irreducibleLists T) :
      inOrder w T = (firsts w == T) := by
    apply Bool.eq_iff_iff.mpr
    rw [inOrder_iff w T hT, beq_iff_eq]
    have hfilter : (firsts w).filter T.contains = firsts w :=
      List.filter_eq_self.mpr fun i hi => List.contains_iff_mem.mpr
        ((mem_iff_of_mem_irreducibleLists hT hw i).mp ((mem_firsts w i).mp hi))
    rw [hfilter]
  unfold irreducibleListsFresh
  split
  · rename_i h
    simp [irreducibleLists, h]
  · rename_i h
    rw [ordersFresh_eq]
    have he :
        (((orders (2 * T.length) (T ++ T)).filter fun w => inOrder w T).filter
            isCoveredFast) =
        (((orders (2 * T.length) (T ++ T)).filter isCoveredFast).filter fun w =>
            inOrder w T) := by
      simp only [List.filter_filter, Bool.and_comm]
    rw [he, hcover]
    have hp : irreducibleLists T = (orders (2 * T.length) (T ++ T)).filter
        isCovered := by
      simp [irreducibleLists, h]
    rw [← hp]
    exact List.filter_congr hfirst

/-- The irreducible skeletons in which the photons occur for the first time in the given order. -/
private theorem skeletonsFresh_eq {T : List Photon} (hT : T.Nodup) :
    (irreducibleListsFresh T).filter isSkeletonFast =
      ((irreducibleLists T).filter isSkeletonList).filter fun w => firsts w
          == T := by
  have he : (irreducibleListsFresh T).filter isSkeletonFast =
      (irreducibleListsFresh T).filter isSkeletonList := by
    apply List.filter_congr
    intro w hw
    rw [irreducibleListsFresh_eq hT] at hw
    exact isSkeletonFast_eq (count_le_two_of_mem_irreducibleLists hT
        (List.mem_filter.mp hw).1)
  rw [he, irreducibleListsFresh_eq hT]
  simp only [List.filter_filter, Bool.and_comm]

end FirstOccurrences

/-- The terms of a skeleton with strings begin with the first photon of the skeleton. -/
private theorem head_of_mem_fillTerms {w T : List Photon} {q : Term} (h :
    q ∈ fillTerms w T) :
    q.1.head? = w.head?.map Word.Point.photon := by
  cases w with
  | nil =>
    by_cases he : T = [] <;> simp [fillTerms, he, List.isEmpty_eq_false_iff.mpr] at h
    subst q
    rfl
  | cons i w =>
    by_cases hw : w = []
    · subst w
      by_cases he : T = [] <;> simp [fillTerms, he, List.isEmpty_eq_false_iff.mpr] at h
      subst q
      rfl
    · rw [fillTerms, ite_eq_right (by simp [hw])] at h
      obtain ⟨⟨S, R⟩, _, he⟩ := List.mem_flatMap.mp h
      simp only [mulTerms, List.flatMap_cons, List.flatMap_nil, List.append_nil] at he
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
      rfl

section PhotonProjection

/-- The units do not change the photons of a word. -/
private theorem filterMap_of_mem_spreads {w : List Photon} {j : ℕ} {v :
    List (Point 4)} (hv : v ∈ spreads w j) :
    v.filterMap photonOf = w := by
  induction w generalizing j v with
  | nil =>
    by_cases h : j = 0 <;> simp [spreads, h] at hv
    subst v
    rfl
  | cons i w ih =>
    by_cases hw : w = []
    · subst w
      by_cases h : j = 0 <;> simp [spreads, h] at hv
      subst v
      rfl
    · rw [spreads, ite_eq_right (by simp [hw])] at hv
      obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hk
      simp only [List.cons_append, List.filterMap_cons, photonOf, List.filterMap_append,
        List.filterMap_replicate_of_none (show photonOf Word.Point.unit = none from rfl),
        List.nil_append, ih hu]

/-- The words of the self-energies on `T` have only photons of `T`. -/
private theorem photon_mem_of_mem_selfEnergyTerms {T : List Photon} (hT : T.Nodup) {q :
    Term}
    (hq : q ∈ selfEnergyTerms T) {i : Photon} (hi : i ∈ q.1.filterMap photonOf) :
        i ∈ T := by
  obtain ⟨⟨U, X⟩, hp, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨j, _, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨labels, _, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨w, hw, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
  have hs := (splits_complement hT hp).1
  rw [filterMap_of_mem_spreads hv] at hi
  exact hs.subset ((mem_iff_of_mem_irreducibleLists (hs.nodup hT) hw i).mp hi)

/-- The words of the strings on `T` have only photons of `T`. -/
private theorem photon_mem_of_mem_stringTerms {n : ℕ} {T : List Photon} (hT : T.Nodup) {q :
    Term}
    (hq : q ∈ stringTerms n T) {i : Photon} (hi : i ∈ q.1.filterMap photonOf) :
        i ∈ T := by
  induction n generalizing T q with
  | zero =>
    by_cases h : T = [] <;> simp [stringTerms, h, List.isEmpty_eq_false_iff.mpr] at hq
    subst q
    exact (List.not_mem_nil hi).elim
  | succ n ih =>
    by_cases h : T = []
    · subst T
      simp [stringTerms] at hq
      subst q
      exact (List.not_mem_nil hi).elim
    · rw [stringTerms, ite_eq_right (by simp [h])] at hq
      obtain ⟨⟨U, R⟩, hp, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨hu, hr, _⟩ := splits_complement hT hp
      change q ∈ (if U.isEmpty then [] else _) at hq
      split at hq
      · exact (List.not_mem_nil hq).elim
      · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
        obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hq
        simp only [List.filterMap_append, List.mem_append] at hi
        rcases hi with hi | hi
        · exact hr.subset (ih (hr.nodup hT) hp hi)
        · rcases List.mem_append.mp hr' with hr' | hr'
          · exact hu.subset (photon_mem_of_mem_selfEnergyTerms (hu.nodup hT) hr' hi)
          · have he := List.mem_singleton.mp hr'
            subst r
            exact (List.not_mem_nil hi).elim

/-- Without the photons of the strings the skeleton is left. -/
private theorem filter_of_mem_fillTerms {U X w : List Photon} (hX : X.Nodup)
    (hd : ∀ i ∈ X, i ∉ U) (hw : ∀ i ∈ w, i ∈ U) {q : Term} (hq :
        q ∈ fillTerms w X) :
    (q.1.filterMap photonOf).filter U.contains = w := by
  induction w generalizing X q with
  | nil =>
    by_cases h : X = [] <;> simp [fillTerms, h, List.isEmpty_eq_false_iff.mpr] at hq
    subst q
    rfl
  | cons i w ih =>
    have hi : U.contains i = true := List.contains_iff_mem.mpr (hw i (List.mem_cons_self ..))
    by_cases h0 : w = []
    · subst w
      by_cases h : X = [] <;> simp [fillTerms, h, List.isEmpty_eq_false_iff.mpr] at hq
      subst q
      simp [photonOf, List.contains_iff_mem.mp hi]
    · rw [fillTerms, ite_eq_right (by simp [h0])] at hq
      obtain ⟨⟨S, R⟩, hp, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨hs, hr, _⟩ := splits_complement hX hp
      simp only [mulTerms, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
      have he : (a.1.filterMap photonOf).filter U.contains = [] :=
        List.filter_eq_nil_iff.mpr fun j hj hjU =>
          hd j (hs.subset (photon_mem_of_mem_stringTerms (hs.nodup hX) ha hj))
              (List.contains_iff_mem.mp hjU)
      have ht := ih (hr.nodup hX) (fun j hj => hd j (hr.subset hj))
        (fun j hj => hw j (List.mem_cons_of_mem _ hj)) hb
      simp only [List.singleton_append, List.filterMap_cons, photonOf,
          List.filterMap_append,
        List.filter_cons_of_pos hi, List.filter_append, he, List.nil_append, ht]

/-- Without photons for the gaps there are no strings. -/
private theorem fillTerms_nil (w : List Photon) : fillTerms w [] =
    [(w.map Word.Point.photon, [])] := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases w with
    | nil => rfl
    | cons j w =>
      rw [fillTerms]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, splits,
          List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_nil, stringTerms, List.isEmpty_nil,
            ite_true]
      rw [ih]
      rfl

/-- Without units there is only the word itself. -/
private theorem spreads_zero (w : List Photon) : spreads w 0 =
    [w.map Word.Point.photon] := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [spreads]
    split
    · rename_i h
      have he : w = [] := List.isEmpty_iff.mp h
      subst w
      rfl
    · rw [show List.range (0 + 1) = [0] from rfl, List.flatMap_singleton]
      simp [ih]

/-- Without photons for the mass there are no units. -/
private theorem selfEnergyBlock_nil (wordsFor : List Photon → List (List Photon)) (U :
    List Photon) :
    selfEnergyBlock wordsFor U [] = (wordsFor U).map fun w => (w.map Word.Point.photon,
        []) := by
  have hr : List.range 5 = [0, 1, 2, 3, 4] := rfl
  simp only [selfEnergyBlock, hr, List.flatMap_cons, List.flatMap_nil, massLabels,
      splits,
    List.isEmpty_nil, ite_true, List.append_nil, spreads_zero, List.map_cons, List.map_nil,
    ← List.map_eq_flatMap]

end PhotonProjection

section CanonicalComparison

/-- A sublist of a list without repetition is found by the photons of a word on it. -/
private theorem filter_contains_eq {T U w : List Photon} (hT : T.Nodup) (hs : U <+ T)
    (hw : ∀ i, i ∈ w ↔ i ∈ U) : T.filter w.contains = U := by
  rw [← filter_mem_eq_of_sublist hT hs]
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, decide_eq_true_eq, hw]

/-- The two forms of the test agree. -/
private theorem isCanonicalFast_eq {T : List Photon} (hT : T.Nodup) (q : Term) :
    isCanonicalFast T q = isCanonical T q := by
  let v := q.1.filterMap photonOf
  let V := T.filter v.contains
  let front := (firsts v).filter T.contains
  have hh : (firsts v).filter V.contains = front := by
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    simp [V, (mem_firsts v i).mp hi]
  have hV : V.Nodup := hT.filter _
  apply Bool.eq_iff_iff.mpr
  change inOrderPrefix v T = true ↔ ((V == T.take V.length) && inOrder v V) = true
  rw [inOrderPrefix_iff v T hT, Bool.and_eq_true, beq_iff_eq, inOrder_iff v V hV,
      hh]
  change front <+: T ↔ V = T.take V.length ∧ front = V
  constructor
  · intro hp
    have he : V = front := by
      have hfil : T.filter (fun i => decide (i ∈ front)) = front :=
        filter_mem_eq_of_sublist hT hp.sublist
      rw [← hfil]
      apply List.filter_congr
      intro i hi
      apply Bool.eq_iff_iff.mpr
      simp [front, hi, mem_firsts]
    exact ⟨by simpa only [he] using List.prefix_iff_eq_take.mp hp, he.symm⟩
  · rintro ⟨hp, he⟩
    rw [he]
    exact List.prefix_iff_eq_take.mpr hp

/-- The test for a word with units. -/
private theorem isCanonical_spread {T U X : List Photon} (hT : T.Nodup) (hp : (U,
    X) ∈ splits T)
    {w : List Photon} (hw : w ∈ irreducibleLists U) {v : List (Point 4)} {j : ℕ} (hv :
        v ∈ spreads w j)
    (ls : List (List Photon)) :
    isCanonical T (v, ls) = ((U == T.take U.length) && (firsts w == U)) := by
  have hs := (splits_complement hT hp).1
  have hU := hs.nodup hT
  have he : (firsts w).filter U.contains = firsts w :=
    List.filter_eq_self.mpr fun i hi =>
      List.contains_iff_mem.mpr ((mem_iff_of_mem_irreducibleLists hU hw i).mp
          ((mem_firsts w i).mp hi))
  have ho : inOrder w U = (firsts w == U) := by
    apply Bool.eq_iff_iff.mpr
    rw [inOrder_iff w U hU, he, beq_iff_eq]
  simp only [isCanonical, filterMap_of_mem_spreads hv,
      filter_contains_eq hT hs (mem_iff_of_mem_irreducibleLists hU hw), ho]

/-- The canonical terms of a block come from the words with the right order. -/
private theorem filter_selfEnergyBlock {T U X : List Photon} (hT : T.Nodup) (hp : (U,
    X) ∈ splits T) :
    (selfEnergyBlock irreducibleLists U X).filter (isCanonical T) =
      if U == T.take U.length then selfEnergyBlock irreducibleListsFresh U X else
          [] := by
  unfold selfEnergyBlock
  simp only [List.filter_flatMap]
  by_cases h : U == T.take U.length
  · rw [ite_eq_left h]
    apply congrArg (fun f => (List.range 5).flatMap f)
    funext j
    apply congrArg (fun f => (massLabels j X).flatMap f)
    funext labels
    rw [← List.filter_flatMap, filter_flatMap_of_key _ _ _ (fun w => firsts w == U)]
    · rw [← irreducibleListsFresh_eq ((splits_complement hT hp).1.nodup hT)]
    · intro w hw q hq
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
      simp only [isCanonical_spread hT hp hw hv, h, Bool.true_and]
  · rw [ite_eq_right h]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q hq
    obtain ⟨j, _, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨ls, _, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨w, hw, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨hq, hc⟩ := List.mem_filter.mp hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    have he : (U == T.take U.length) = true ∧ (firsts w == U) = true := by
      simpa only [isCanonical_spread hT hp hw hv ls, Bool.and_eq_true] using hc
    exact h he.1

/-- `canonicalSelfEnergyTerms` is the canonical part of `selfEnergyTerms`. -/
private theorem canonicalSelfEnergyTerms_eq {T : List Photon} (hT : T.Nodup) :
    canonicalSelfEnergyTerms T = (selfEnergyTerms T).filter (isCanonical T)
        := by
  unfold canonicalSelfEnergyTerms selfEnergyTerms selfEnergyTermsOf
  rw [List.filter_flatMap]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨U, X⟩ hp
  have h := (filter_selfEnergyBlock hT hp).symm
  change (if U == T.take U.length then
      if X.isEmpty then (irreducibleListsFresh U).map (fun w => (w.map Word.Point.photon,
          []))
      else selfEnergyBlock irreducibleListsFresh U X else []) =
    (selfEnergyBlock irreducibleLists U X).filter (isCanonical T)
  rw [← h]
  split
  · split
    · rename_i he
      have hnil : X = [] := List.isEmpty_iff.mp he
      subst X
      exact (selfEnergyBlock_nil irreducibleListsFresh U).symm
    · rfl
  · rfl

/-- The skeleton of a canonical term is in the right order. -/
private theorem inOrder_skeleton_of_isCanonical {T U X w : List Photon} (hT : T.Nodup)
    (hp : (U, X) ∈ splits T) (hw : w ∈ irreducibleLists U) {q : Term} (hq :
        q ∈ fillTerms w X)
    (hc : isCanonical T q = true) : firsts w = U := by
  obtain ⟨hs, hx, hxcomp⟩ := splits_complement hT hp
  have hd : ∀ i ∈ X, i ∉ U := fun i hi hu =>
    (Finset.mem_sdiff.mp (hxcomp ▸ List.mem_toFinset.mpr hi)).2 (List.mem_toFinset.mpr hu)
  have hU := hs.nodup hT
  let v := q.1.filterMap photonOf
  let V := T.filter v.contains
  have hproj : v.filter U.contains = w :=
    filter_of_mem_fillTerms (hx.nodup hT) hd (fun i hi =>
        (mem_iff_of_mem_irreducibleLists hU hw i).mp hi) hq
  have hsub : U <+ V := by
    have ha : U.filter v.contains = U := by
      apply List.filter_eq_self.mpr
      intro i hi
      have hiw := (mem_iff_of_mem_irreducibleLists hU hw i).mpr hi
      rw [← hproj] at hiw
      exact List.contains_iff_mem.mpr (List.mem_filter.mp hiw).1
    exact ha ▸ hs.filter v.contains
  have hV := (List.filter_sublist (l := T) (p := v.contains)).nodup hT
  have ho : (V == T.take V.length) = true ∧ inOrder v V = true := by
    simpa only [isCanonical, Bool.and_eq_true] using hc
  have horder : (firsts v).filter V.contains = V := (inOrder_iff v V hV).mp ho.2
  have hf : (fun i : Photon => U.contains i && V.contains i) = U.contains := by
    funext i
    by_cases hi : i ∈ U
    · simp [hi, hsub.subset hi]
    · simp [hi]
  calc
    firsts w = (firsts v).filter U.contains := by rw [← hproj,
        firsts_filter]
    _ = ((firsts v).filter V.contains).filter U.contains := by rw [List.filter_filter, hf]
    _ = U := by
      rw [horder]
      have hc' : U.contains = (fun i => decide (i ∈ U)) := by
        funext i
        exact List.contains_eq_mem i U
      rw [hc']
      exact filter_mem_eq_of_sublist hV hsub

/-- The skeleton of a canonical term begins with the first photon of `T`. -/
private theorem head_of_isCanonical {T U X w : List Photon} (hT : T.Nodup)
    (hp : (U, X) ∈ splits T) (hw : w ∈ irreducibleLists U) {q : Term}
    (hq : q ∈ fillTerms w X) (hc : isCanonical T q = true) : U.head? = T.head? := by
  have hs := (splits_complement hT hp).1
  have hU := hs.nodup hT
  have hf := inOrder_skeleton_of_isCanonical hT hp hw hq hc
  cases w with
  | nil =>
    have he : U = [] := hf.symm
    subst U
    exact (Finset.not_nonempty_empty ((mem_irreducibleLists hU).mp hw).1).elim
  | cons i w =>
    have hvhead : q.1.head? = some (.photon i) := head_of_mem_fillTerms hq
    obtain ⟨rest, hr⟩ := List.head?_eq_some_iff.mp hvhead
    let v := q.1.filterMap photonOf
    let V := T.filter v.contains
    have hv : v = i :: rest.filterMap photonOf := by
      simp only [v, hr, List.filterMap_cons, photonOf]
    have hiU : i ∈ U := (mem_iff_of_mem_irreducibleLists hU hw i).mp (List.mem_cons_self ..)
    have hiV : V.contains i = true := List.contains_iff_mem.mpr
      (List.mem_filter.mpr ⟨hs.subset hiU, by simp [hv]⟩)
    have ht : V.Nodup := hT.filter _
    have ho : (V == T.take V.length) = true ∧ inOrder v V = true := by
      simpa only [isCanonical, Bool.and_eq_true] using hc
    have hhead : V.head? = some i := by
      rw [← (inOrder_iff v V ht).mp ho.2]
      simp only [hv, firsts, List.filter_cons_of_pos hiV, List.head?_cons]
    obtain ⟨tail, htail⟩ := List.prefix_iff_eq_take.mpr (beq_iff_eq.mp ho.1)
    rw [← hf, firsts, List.head?_cons, ← htail, List.head?_append, hhead]
    rfl

/-- A condition that follows from the filter can be applied before the expansion. -/
private theorem filter_flatMap_of_imp {α β : Type*} (xs : List α) (f : α → List β)
    (keep : β → Bool) (ok : α → Bool)
    (h : ∀ a ∈ xs, ∀ b ∈ f a, keep b = true → ok a = true) :
    (xs.flatMap f).filter keep = ((xs.filter ok).flatMap f).filter keep := by
  simp only [List.filter_flatMap]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases ha : ok a
    · have he : (f a).filter keep = [] := List.filter_eq_nil_iff.mpr fun b hb hk => by
        simpa [ha] using h a (List.mem_cons_self ..) b hb hk
      simp [ha, he, ht]
    · simp [ha, ht]

/-- If the second part is empty, the first part is the whole list. -/
private theorem eq_of_mem_splits_nil {T U : List Photon} (hT : T.Nodup) (hp : (U,
    []) ∈ splits T) :
    U = T := by
  obtain ⟨hs, _, hc⟩ := splits_complement hT hp
  have he : T.toFinset ⊆ U.toFinset := Finset.sdiff_eq_empty_iff_subset.mp hc.symm
  apply hs.eq_of_length
  rw [← List.toFinset_card_of_nodup (hs.nodup hT), ← List.toFinset_card_of_nodup hT]
  exact congrArg Finset.card (Finset.Subset.antisymm (fun i hi =>
    List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp hi))) he)

/-- A word of photons in the right order is canonical. -/
private theorem isCanonical_map_photon {U w : List Photon} (hU : U.Nodup)
    (hw : w ∈ irreducibleLists U) (hf : firsts w = U) :
    isCanonical U (w.map Word.Point.photon, []) = true := by
  have hph : (w.map Word.Point.photon).filterMap photonOf = w := by
    rw [List.filterMap_map]
    exact List.filterMap_some
  have hu : U.filter w.contains = U :=
    List.filter_eq_self.mpr fun i hi => List.contains_iff_mem.mpr
        ((mem_iff_of_mem_irreducibleLists hU hw i).mpr hi)
  have he : (firsts w).filter U.contains = U := by
    rw [hf]
    simp
  simp only [isCanonical, hph, hu, List.take_length, beq_self_eq_true, Bool.true_and]
  exact (inOrder_iff w U hU).mpr he

/-- The canonical terms of a block come from the skeletons with the right order. -/
private theorem filter_skeletonBlock {T U X : List Photon} (hT : T.Nodup) (hp : (U,
    X) ∈ splits T) :
    ((((irreducibleLists U).filter isSkeletonList).flatMap fun w =>
        fillTerms w X).filter (isCanonical T)) =
      if X.isEmpty then ((irreducibleListsFresh U).filter isSkeletonFast).map fun w
          => (w.map Word.Point.photon, [])
      else (((irreducibleListsFresh U).filter isSkeletonFast).flatMap fun w =>
          fillTerms w X).filter
        (isCanonical T) := by
  have hU := (splits_complement hT hp).1.nodup hT
  rw [filter_flatMap_of_imp _ _ _ (fun w => firsts w == U)]
  · rw [← skeletonsFresh_eq hU]
    split
    · rename_i he
      have hnil : X = [] := List.isEmpty_iff.mp he
      subst X
      have hsame := eq_of_mem_splits_nil hT hp
      subst U
      have hfill :
          (((irreducibleListsFresh T).filter isSkeletonFast).flatMap fun w =>
              fillTerms w []) =
            ((irreducibleListsFresh T).filter isSkeletonFast).map fun w => (w.map
                Word.Point.photon, []) := by
        simp only [fillTerms_nil, ← List.map_eq_flatMap]
      rw [hfill, List.filter_eq_self]
      intro q hq
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
      rw [skeletonsFresh_eq hT] at hw
      obtain ⟨hw, hf⟩ := List.mem_filter.mp hw
      exact isCanonical_map_photon hT (List.mem_filter.mp hw).1 (beq_iff_eq.mp hf)
    · rfl
  · intro w hw q hq hc
    exact beq_iff_eq.mpr (inOrder_skeleton_of_isCanonical hT hp (List.mem_filter.mp hw).1
        hq hc)

/-- `canonicalSkeletonTerms` is the canonical part of `skeletonTerms`. -/
private theorem canonicalSkeletonTerms_eq {T : List Photon} (hT : T.Nodup) :
    canonicalSkeletonTerms T = (skeletonTerms T).filter (isCanonical T) :=
        by
  unfold canonicalSkeletonTerms skeletonTerms skeletonTermsOf
  rw [filter_flatMap_of_imp _ _ _ (fun p : List Photon × List Photon => p.1.head? ==
      T.head?)]
  · rw [List.filter_flatMap]
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨U, X⟩ hp
    have he : isCanonicalFast T = isCanonical T :=
        funext (isCanonicalFast_eq hT)
    simpa only [he] using (filter_skeletonBlock hT (List.mem_filter.mp hp).1).symm
  · rintro ⟨U, X⟩ hp q hq hc
    obtain ⟨w, hw, hq⟩ := List.mem_flatMap.mp hq
    exact beq_iff_eq.mpr (head_of_isCanonical hT hp (List.mem_filter.mp hw).1 hq hc)

end CanonicalComparison

section Renaming

/-- A permutation of the photons, for a point. -/
def renamePoint (e : Equiv.Perm Photon) : Point 4 → Point 4
  | .photon i => .photon (e i)
  | .external => .external
  | .unit => .unit
  | .transfer => .transfer

/-- A permutation of the photons, for a splitting. -/
private def renameSplit (e : Equiv.Perm Photon) (p : List Photon × List Photon) :
    List Photon × List Photon :=
  (p.1.map e, p.2.map e)

/-- A permutation of the photons, for a term. -/
private def renameTerm (e : Equiv.Perm Photon) (q : Term) : Term :=
  (q.1.map (renamePoint e), q.2.map (List.map e))

/-- An expansion is compatible with a map of the indices and of the terms. -/
private theorem map_flatMap_of_map {α β γ δ : Type*} {xs : List α} {ys : List β}
    {a : α → β} {b : γ → δ} {f : α → List γ} {g : β → List δ}
    (h : xs.map a = ys) (hf : ∀ x, (f x).map b = g (a x)) :
    (xs.flatMap f).map b = ys.flatMap g := by
  rw [← h, List.map_flatMap, List.flatMap_map]
  simp only [hf]

/-- `splits` and a permutation of the photons. -/
private theorem splits_map (e : Equiv.Perm Photon) (T : List Photon) :
    (splits T).map (renameSplit e) = splits (T.map e) := by
  induction T with
  | nil => rfl
  | cons i T ih =>
    rw [List.map_cons, splits, splits]
    exact map_flatMap_of_map ih (fun _ => rfl)

/-- `orders` and a permutation of the photons. -/
private theorem orders_map (e : Equiv.Perm Photon) (n : ℕ) (xs : List Photon) :
    (orders n xs).map (List.map e) = orders n (xs.map e) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [orders, orders]
    apply map_flatMap_of_map (List.dedup_map_of_injective e.injective xs).symm
    intro i
    rw [← List.map_erase e.injective, ← ih, List.map_map, List.map_map]
    rfl

/-- `isCovered` and a permutation of the photons. -/
private theorem isCovered_map (e : Equiv.Perm Photon) (w : List Photon) :
    isCovered (w.map e) = isCovered w := by
  simp only [isCovered, List.length_map, List.any_map, Function.comp_def,
    ← List.map_take, List.count_map_of_injective _ e e.injective]

/-- `isSkeletonList` and a permutation of the photons. -/
private theorem isSkeletonList_map (e : Equiv.Perm Photon) (w : List Photon) :
    isSkeletonList (w.map e) = isSkeletonList w := by
  simp only [isSkeletonList, List.length_map, ← List.map_drop, ← List.map_take,
      List.any_map,
    Function.comp_def, List.count_map_of_injective _ e e.injective]

/-- `irreducibleLists` and a permutation of the photons. -/
private theorem irreducibleLists_map (e : Equiv.Perm Photon) (T : List Photon) :
    (irreducibleLists T).map (List.map e) = irreducibleLists (T.map e) := by
  simp only [irreducibleLists, List.isEmpty_map, List.length_map]
  split
  · rfl
  · rw [← List.map_append, ← orders_map, List.filter_map]
    simp only [Function.comp_def, isCovered_map]

/-- `spreads` and a permutation of the photons. -/
private theorem spreads_map (e : Equiv.Perm Photon) (w : List Photon) (j : ℕ) :
    (spreads w j).map (List.map (renamePoint e)) = spreads (w.map e) j := by
  induction w generalizing j with
  | nil =>
    simp only [List.map_nil, spreads]
    split <;> rfl
  | cons i w ih =>
    simp only [List.map_cons, spreads, List.isEmpty_map]
    split
    · split <;> rfl
    · apply map_flatMap_of_map (List.map_id _)
      intro k
      simp only [id_eq]
      rw [← ih (j - k), List.map_map, List.map_map]
      simp only [Function.comp_def, List.map_append, List.map_cons, List.map_replicate,
        renamePoint]

/-- `massLabels` and a permutation of the photons. -/
private theorem massLabels_map (e : Equiv.Perm Photon) (n : ℕ) (T : List Photon) :
    (massLabels n T).map (List.map (List.map e)) = massLabels n (T.map e) := by
  induction n generalizing T with
  | zero =>
    simp only [massLabels, List.isEmpty_map]
    split <;> rfl
  | succ n ih =>
    rw [massLabels, massLabels]
    apply map_flatMap_of_map (splits_map e T)
    rintro ⟨S, R⟩
    simp only [renameSplit, List.isEmpty_map]
    split
    · rfl
    · rw [← ih R, List.map_map, List.map_map]
      rfl

/-- `mulTerms` and a permutation of the photons. -/
private theorem mulTerms_map (e : Equiv.Perm Photon) (xs ys : Terms) :
    (mulTerms xs ys).map (renameTerm e) =
        mulTerms (xs.map (renameTerm e)) (ys.map (renameTerm e)) := by
  simp only [mulTerms, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
    renameTerm, List.map_append]

/-- `selfEnergyTerms` and a permutation of the photons. -/
private theorem selfEnergyTerms_map (e : Equiv.Perm Photon) (T : List Photon) :
    (selfEnergyTerms T).map (renameTerm e) = selfEnergyTerms (T.map e) := by
  unfold selfEnergyTerms selfEnergyTermsOf
  apply map_flatMap_of_map (splits_map e T)
  rintro ⟨U, X⟩
  apply map_flatMap_of_map (List.map_id _)
  intro j
  apply map_flatMap_of_map (massLabels_map e j X)
  intro labels
  apply map_flatMap_of_map (irreducibleLists_map e U)
  intro w
  rw [← spreads_map, List.map_map, List.map_map]
  rfl

/-- `stringTerms` and a permutation of the photons. -/
private theorem stringTerms_map (e : Equiv.Perm Photon) (n : ℕ) (T : List Photon) :
    (stringTerms n T).map (renameTerm e) = stringTerms n (T.map e) := by
  induction n generalizing T with
  | zero =>
    simp only [stringTerms, List.isEmpty_map]
    split <;> rfl
  | succ n ih =>
    simp only [stringTerms, List.isEmpty_map]
    split
    · rfl
    · apply map_flatMap_of_map (splits_map e T)
      rintro ⟨U, R⟩
      simp only [renameSplit, List.isEmpty_map]
      split
      · rfl
      · rw [mulTerms_map, ih R, List.map_append, selfEnergyTerms_map]
        rfl

/-- `fillTerms` and a permutation of the photons. -/
private theorem fillTerms_map (e : Equiv.Perm Photon) (w T : List Photon) :
    (fillTerms w T).map (renameTerm e) = fillTerms (w.map e) (T.map e) := by
  induction w generalizing T with
  | nil =>
    simp only [List.map_nil, fillTerms, List.isEmpty_map]
    split <;> rfl
  | cons i w ih =>
    simp only [List.map_cons, fillTerms, List.isEmpty_map]
    split
    · split <;> rfl
    · apply map_flatMap_of_map (splits_map e T)
      rintro ⟨S, R⟩
      rw [mulTerms_map, mulTerms_map, stringTerms_map, ih]
      simp only [renameSplit, List.length_map]
      rfl

/-- `skeletonTerms` and a permutation of the photons. -/
private theorem skeletonTerms_map (e : Equiv.Perm Photon) (T : List Photon) :
    (skeletonTerms T).map (renameTerm e) = skeletonTerms (T.map e) := by
  unfold skeletonTerms skeletonTermsOf
  apply map_flatMap_of_map (splits_map e T)
  rintro ⟨U, X⟩
  apply map_flatMap_of_map (a := List.map e)
  · change ((irreducibleLists U).filter isSkeletonList).map (List.map e) =
      (irreducibleLists (U.map e)).filter isSkeletonList
    rw [← irreducibleLists_map, List.filter_map]
    simp only [Function.comp_def, isSkeletonList_map]
  · exact fun w => fillTerms_map e w X

end Renaming

section TransportComparison

/-- Membership in a list and a permutation of the photons. -/
private theorem contains_map (e : Equiv.Perm Photon) (w : List Photon) (i : Photon) :
    (w.map e).contains (e i) = w.contains i := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map, e.injective.eq_iff, exists_eq_right]

/-- `nextFresh` and a permutation of the photons. -/
private theorem nextFresh_map (e : Equiv.Perm Photon) (fresh : List Photon) (i : Photon) :
    nextFresh (fresh.map e) (e i) = (nextFresh fresh i).map (List.map e) := by
  have hh : ((fresh.head?.map e) == some (e i)) = (fresh.head? == some i) := by
    cases fresh.head? <;> simp [e.injective.eq_iff]
  simp only [nextFresh, List.head?_map, hh, contains_map, ← List.map_tail]
  split
  · rfl
  · split <;> rfl

/-- `inOrder` and a permutation of the photons. -/
private theorem inOrder_map (e : Equiv.Perm Photon) (w fresh : List Photon) :
    inOrder (w.map e) (fresh.map e) = inOrder w fresh := by
  induction w generalizing fresh with
  | nil => simp [inOrder]
  | cons i w ih =>
    simp only [List.map_cons, inOrder, nextFresh_map]
    cases nextFresh fresh i <;> simp [ih]

/-- `isCanonical` and a permutation of the photons. -/
private theorem isCanonical_map (e : Equiv.Perm Photon) (T : List Photon) (q :
    Term) :
    isCanonical (T.map e) (renameTerm e q) = isCanonical T q := by
  have hw : ((q.1.map (renamePoint e)).filterMap photonOf) =
      (q.1.filterMap photonOf).map e := by
    rw [List.filterMap_map, List.map_filterMap]
    congr 1
    funext x
    cases x <;> rfl
  simp only [isCanonical, renameTerm, hw, List.filter_map, Function.comp_def,
      contains_map,
    List.length_map, ← List.map_take, inOrder_map]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact (List.map_injective_iff.mpr e.injective).eq_iff

/-- The canonical terms and a permutation of the photons. -/
private theorem map_filter_isCanonical (e : Equiv.Perm Photon) (T : List Photon) (xs :
    Terms) :
    (xs.filter (isCanonical T)).map (renameTerm e) =
      (xs.map (renameTerm e)).filter (isCanonical (T.map e)) := by
  rw [List.filter_map]
  simp only [Function.comp_def, isCanonical_map]

/-- The first `n` photons. -/
private def firstPhotons (n : ℕ) : List Photon := (List.finRange 4).take n

/-- `firstPhotons` has no repetition. -/
private theorem nodup_firstPhotons (n : ℕ) : (firstPhotons n).Nodup :=
  (List.take_sublist _ _).nodup (List.nodup_finRange _)

/-- Every list without repetition is the image of `firstPhotons` under a permutation. -/
private theorem exists_map_firstPhotons {T : List Photon} (hT : T.Nodup) :
    ∃ e : Equiv.Perm Photon, (firstPhotons T.length).map e = T := by
  have h4 : T.length ≤ 4 := by
    simpa only [Fintype.card_fin] using hT.length_le_card
  have hI : firstPhotons T.length = List.ofFn (Fin.castLEEmb h4 : Fin T.length → Photon) :=
      by
    apply List.ext_getElem
    · simp [firstPhotons, Nat.min_eq_left h4]
    · intro j hj hj'
      apply Fin.ext
      simp [firstPhotons, List.getElem_take, List.getElem_ofFn]
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (Fin.castLEEmb h4) T.get
    (Fin.castLEEmb h4).injective (List.nodup_iff_injective_get.mp hT)
  refine ⟨e, ?_⟩
  rw [hI, List.map_ofFn]
  exact (congrArg List.ofFn (funext he)).trans (List.ofFn_get T)

/-- For a given word the set `B` can be ordered so that all terms with this word are canonical. -/
private theorem exists_order_isCanonical (B : Finset Photon) (v : List (Point 4)) :
    ∃ T : List Photon, T.Nodup ∧ T.toFinset = B ∧ isCanonical T (v, []) = true := by
  let w := v.filterMap photonOf
  let front := (firsts w).filter fun i => decide (i ∈ B)
  let rest := B.toList.filter fun i => !(w.contains i)
  let T := front ++ rest
  have hfront (i : Photon) : i ∈ front ↔ i ∈ w ∧ i ∈ B := by
    simp only [front, List.mem_filter, mem_firsts, decide_eq_true_eq]
  have hrest (i : Photon) : i ∈ rest ↔ i ∈ B ∧ i ∉ w := by
    simp [rest]
  have hT : T.Nodup := by
    apply ((nodup_firsts w).filter _).append (B.nodup_toList.filter _)
    exact List.disjoint_left.mpr fun i hi hj => ((hrest i).mp hj).2 ((hfront i).mp hi).1
  have hset : T.toFinset = B := by
    ext i
    simp only [List.mem_toFinset, T, List.mem_append, hfront, hrest]
    by_cases hi : i ∈ w <;> simp [hi]
  have hvisible : T.filter w.contains = front := by
    have hf : front.filter w.contains = front := List.filter_eq_self.mpr fun i hi =>
      List.contains_iff_mem.mpr ((hfront i).mp hi).1
    rw [List.filter_append, hf]
    have hr : rest.filter w.contains = [] := List.filter_eq_nil_iff.mpr fun i hi h =>
      ((hrest i).mp hi).2 (List.contains_iff_mem.mp h)
    rw [hr, List.append_nil]
  have horder : inOrder w front = true := by
    apply (inOrder_iff _ _ ((nodup_firsts w).filter _)).mpr
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    change front.contains i = true ↔ decide (i ∈ B) = true
    rw [List.contains_iff_mem]
    simp only [hfront, decide_eq_true_eq, (mem_firsts w i).mp hi, true_and]
  refine ⟨T, hT, hset, ?_⟩
  change (T.filter w.contains == T.take (T.filter w.contains).length) &&
    inOrder w (T.filter w.contains) = true
  rw [hvisible, horder]
  simp [T]

/-- The coefficient of a word is the sum of the masses over the terms with this word. -/
private theorem termSum_apply (m : Series) (xs : Terms) (v : List (Point 4)) :
    (termSum m xs).coeff (FreeMonoid.ofList v) =
      ((xs.filter fun q => q.1 == v).map fun q => massValue m q.2).sum := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    classical
    change (termValue m q + termSum m xs).coeff (FreeMonoid.ofList v) = _
    have hf : FreeMonoid.ofList q.1 = FreeMonoid.ofList v ↔ q.1 = v :=
      FreeMonoid.toList.symm.injective.eq_iff
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, termValue,
      MonoidAlgebra.coeff_smul_apply, FormalWords.single, MonoidAlgebra.coeff_single,
          Finsupp.single_apply]
    by_cases h : q.1 = v <;> simp [hf, h]

/-- For this coefficient the canonical terms are enough. -/
private theorem termSum_filter_apply (m : Series) (xs : Terms) {T :
    List Photon} {v : List (Point 4)}
    (hv : isCanonical T (v, []) = true) :
    (termSum m (xs.filter (isCanonical T))).coeff (FreeMonoid.ofList v) =
      (termSum m xs).coeff (FreeMonoid.ofList v) := by
  rw [termSum_apply, termSum_apply, List.filter_filter]
  have he : (fun q : Term => (q.1 == v) && isCanonical T q) =
      (fun q => q.1 == v) := by
    funext q
    by_cases h : q.1 = v
    · have hq : isCanonical T q = true := by simpa only [isCanonical, h] using hv
      simp [h, hq]
    · simp [h]
  rw [he]

end TransportComparison

/-- A digit for each kind of point. -/
private def pointDigit : Point 4 → Fin 7
  | .photon i => Fin.castLE (by decide) i
  | .external => 4
  | .unit => 5
  | .transfer => 6

/-- Different points have different digits. -/
private theorem pointDigit_injective : Function.Injective pointDigit := by
  intro p q h
  cases p <;> cases q <;> simp [pointDigit, Fin.ext_iff] at h ⊢ <;> omega

/-- A list of digits as a number in base eight. -/
private def digitCode : List (Fin 7) → ℕ
  | [] => 0
  | a :: as => (a.val + 1) + 8 * digitCode as

/-- Different lists of digits have different numbers. -/
private theorem digitCode_injective : Function.Injective digitCode := by
  have hmod (d : Fin 7) (k : ℕ) : ((d.val + 1) + 8 * k) % 8 = d.val + 1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp only [digitCode] at h
      omega
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp only [digitCode] at h
      omega
    | cons b ys =>
      have he := congrArg (· % 8) h
      simp only [digitCode, hmod, Nat.add_right_cancel_iff] at he
      cases Fin.ext he
      simp only [digitCode] at h
      exact congrArg (List.cons a) (ih (by omega))

/-- The list of parts as a number. -/
private def labelsCode : List (List Photon) → ℕ
  | [] => 0
  | S :: R => (Nat.pair (digitCode (S.map (Fin.castLE (by decide)))) (labelsCode
      R)).succ

/-- Different lists of parts have different numbers. -/
private theorem labelsCode_injective : Function.Injective labelsCode := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp [labelsCode] at h
  | cons a xs ih =>
    cases ys with
    | nil => simp [labelsCode] at h
    | cons b ys =>
      obtain ⟨ha, ht⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj h)
      have hc : Function.Injective (Fin.castLE (show 4 ≤ 7 by decide)) := fun _ _ he =>
        Fin.ext (congrArg (fun i : Fin 7 => i.val) he)
      exact congrArg₂ List.cons ((List.map_injective_iff.mpr hc) (digitCode_injective ha))
          (ih ht)

/-- A term as a number. -/
private def termCode (q : Term) : ℕ :=
  Nat.pair (digitCode (q.1.map pointDigit)) (labelsCode q.2)

/-- Different terms have different numbers. -/
private theorem termCode_injective : Function.Injective termCode := by
  intro q r h
  obtain ⟨hp, hl⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext ((List.map_injective_iff.mpr pointDigit_injective)
      (digitCode_injective hp))
    (labelsCode_injective hl)

/-- The numbers of the canonical terms of the self-energies on four photons. -/
private def selfEnergyCodes : List ℕ := [
    6369157362, 2528494336321, 2012099696170, 894694, 244247478741, 1450561, 1608769, 39215096385,
    916825442, 38864187201, 57785722, 875516522, 57785616, 128721631, 82911391, 78882303,
    53488543, 30488223, 28064767, 8698453935, 8285642095, 5344414575, 8244912847, 5311713487,
    5053717455, 3667695727, 3453854575, 1974336367, 3427576015, 1954480335, 1799244751, 8698453664,
    8285641824, 5344414304, 8244912576, 5311713216, 5053717184, 3667695456, 3453854304, 1974336096,
    3427575744, 1954480064, 1799244480, 985750129671, 771167620103, 752399240711, 748518263751,
        748130717991,
    539933244423, 420922625031, 407086747143, 404233374663, 403948589351, 977760048327,
        714798384327, 696733271751,
    693744898503, 693371803431, 223465616583, 149541143751, 141341034183, 139996828103,
        139829253927, 983971746183,
    769594757511, 738474688391, 736166574023, 735782239527, 538617282951, 419760804231,
        396861570951, 395170019271,
    394888445223, 976874268551, 714041055111, 690018463623, 687787419591, 687415930151,
        223042258823, 149194856327,
    138325602183, 137327683527, 137161714983, 528147393927, 340329307527, 327899963271,
        326362552263, 326106668327,
    219669847431, 125317062023, 117820219271, 116899370951, 116746247463, 86786393394162,
        55964066794482, 82045072342002,
    29029008440306, 85721257323506, 55109384121330, 81526479727602, 28720869223410, 48508682808306,
        26314945506290, 86711286060210,
    55903756965042, 77365983294642, 10829163902130, 85116741838002, 54624892839090, 76862419395762,
        10641280099506, 44926689993906,
    9197399696562, 86769700065650, 55950661800306, 82028841435506, 29019354202482, 85704666755442,
        55096081887602, 81510300201330,
    28711266365810, 48496202658162, 26305753690482, 86702942807922, 55897057879922, 77358102464370,
        10826215573362, 85108475656050,
    54618270824306, 76854564255602, 10638357460850, 44920684541810, 9194682578802, 81899051986290,
        28942178102642, 77295070272882,
    10802643393906, 80349593910642, 28024080219506, 76290049064306, 10428982377842, 21212007316850,
        7676454321522, 85505705177970,
    54936580322162, 81316271125362, 28596157313906, 48346566095730, 26195577140082, 84976271336306,
        54512373179250, 76728936604530,
    10591649833842, 44824651899762, 9151263286130, 80285354283890, 27986147267442, 76227453604722,
        10405846930290, 21179006866290,
    7656607208306, 47157797192562, 25322488333170, 44060090139506, 8807608320882, 20915928105842,
        7498755146610]

/-- The numbers in `selfEnergyCodes` are correct. -/
private theorem selfEnergyCodes_eq :
    ((canonicalSelfEnergyTerms [0, 1, 2, 3]).map termCode ==
        selfEnergyCodes) = true := by
  decide +kernel

/-- The numbers of the canonical terms of the skeletons on four photons. -/
private def skeletonCodes : List ℕ := [
    1799244480, 57785616, 1799244751, 57785722, 28064767, 1608769, 139829253927, 3427575744,
    875516522, 141341034183, 3667695456, 916825442, 139996828103, 3453854304, 1450561, 1954480064,
    137161714983, 116746247463, 244247478741, 3427576015, 38864187201, 10829163902130,
        223465616583, 3667695727,
    39215096385, 3453854575, 10826215573362, 223042258823, 10802643393906, 219669847431, 894694,
        1954480335,
    2012099696170, 149541143751, 10641280099506, 9197399696562, 53488543, 2528494336321, 30488223,
        1974336367,
    1974336096, 149194856327, 138325602183, 137327683527, 125317062023, 117820219271, 116899370951,
        10638357460850,
    9194682578802, 10428982377842, 7676454321522, 10591649833842, 9151263286130, 10405846930290,
        7656607208306, 8807608320882,
    7498755146610, 6369157362, 407086747143, 8698453664, 29029008440306, 539933244423, 8698453935,
        420922625031,
    28720869223410, 26314945506290, 128721631, 28942178102642, 528147393927, 8285642095,
        404233374663, 8285641824,
    326362552263, 5344414304, 21212007316850, 340329307527, 5344414575, 327899963271,
        21179006866290, 20915928105842,
    82911391, 8244912847, 5311713487, 403948589351, 8244912576, 326106668327, 5311713216,
        5053717184,
    5053717455, 78882303, 55903756965042, 977760048327, 44926689993906, 714798384327, 693371803431,
        696733271751,
    693744898503, 55964066794482, 985750129671, 48508682808306, 771167620103, 752399240711,
        748518263751, 748130717991,
    55950661800306, 983971746183, 48496202658162, 769594757511, 47157797192562, 738474688391,
        736166574023, 735782239527,
    29019354202482, 538617282951, 26305753690482, 419760804231, 25322488333170, 396861570951,
        395170019271, 394888445223,
    55897057879922, 976874268551, 44920684541810, 714041055111, 44060090139506, 690018463623,
        687787419591, 687415930151,
    77365983294642, 77358102464370, 77295070272882, 82045072342002, 81899051986290, 80349593910642,
        28024080219506, 76290049064306,
    86711286060210, 85116741838002, 54624892839090, 76862419395762, 86786393394162, 85721257323506,
        55109384121330, 81526479727602,
    86769700065650, 82028841435506, 85704666755442, 55096081887602, 81510300201330, 28711266365810,
        86702942807922, 85108475656050,
    54618270824306, 76854564255602, 85505705177970, 54936580322162, 81316271125362, 28596157313906,
        48346566095730, 26195577140082,
    84976271336306, 54512373179250, 76728936604530, 44824651899762, 80285354283890, 27986147267442,
        76227453604722]

/-- The numbers in `skeletonCodes` are correct. -/
private theorem skeletonCodes_eq :
    ((canonicalSkeletonTerms [0, 1, 2, 3]).map termCode == skeletonCodes) =
        true := by
  decide +kernel

/-- For four photons the canonical terms agree. -/
private theorem perm_four_photons :
    (canonicalSelfEnergyTerms [0, 1, 2, 3]).Perm (canonicalSkeletonTerms [0, 1, 2,
        3]) := by
  apply (List.map_perm_map_iff termCode_injective).mp
  rw [beq_iff_eq.mp selfEnergyCodes_eq, beq_iff_eq.mp skeletonCodes_eq]
  exact List.isPerm_iff.mp (by decide +kernel)

/-- For `n ≤ 4` photons the canonical terms agree. -/
private theorem perm_canonicalTerms (n : ℕ) (h : n ≤ 4) :
    (canonicalSelfEnergyTerms (firstPhotons n)).Perm
        (canonicalSkeletonTerms (firstPhotons n)) := by
  interval_cases n
  on_goal 5 =>
    rw [show firstPhotons 4 = [0, 1, 2, 3] by decide]
    exact perm_four_photons
  all_goals
    apply (List.map_perm_map_iff termCode_injective).mp
    exact List.isPerm_iff.mp (by decide +kernel)

end WordSum

/-- **Every proper word is a skeleton with strings in its gaps.** -/
theorem FormalWords.proper_eq_sum_skeletons (m : Series) (hm : m ∅ = 0) (B : Finset Photon) :
    FormalWords.proper m B = ∑ U ∈ B.powerset,
      ∑ f ∈ irreducibleWords U with IsSkeleton ((List.ofFn f).map Point.photon),
        ∑ A ∈ gapFillings (2 * U.card - 1) (B \ U), FormalWords.filled m (List.ofFn f) _ A := by
  have hmatch := WordSum.perm_canonicalTerms
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  let v := FreeMonoid.toList k
  rw [← FreeMonoid.ofList_toList k]
  change (FormalWords.proper m B).coeff (FreeMonoid.ofList v) = _
  obtain ⟨T, hT, hB, hv⟩ := WordSum.exists_order_isCanonical B v
  obtain ⟨e, he⟩ := WordSum.exists_map_firstPhotons hT
  have hl : T.length ≤ 4 := by
    simpa only [Fintype.card_fin] using hT.length_le_card
  have hp := hmatch T.length hl
  rw [WordSum.canonicalSelfEnergyTerms_eq (WordSum.nodup_firstPhotons _),
      WordSum.canonicalSkeletonTerms_eq (WordSum.nodup_firstPhotons _)] at hp
  have ht := hp.map (WordSum.renameTerm e)
  simp only [WordSum.map_filter_isCanonical, WordSum.selfEnergyTerms_map,
      WordSum.skeletonTerms_map, he] at ht
  rw [← hB, ← WordSum.termSum_selfEnergyTerms m hm hT, ← WordSum.termSum_skeletonTerms m hm hT]
  have hcoeff := congrArg (fun x : FormalWords => x.coeff (FreeMonoid.ofList v))
    ((ht.map (WordSum.termValue m)).sum_eq)
  exact (WordSum.termSum_filter_apply m _ hv).symm.trans
    (hcoeff.trans (WordSum.termSum_filter_apply m _ hv))

end

end QED.FourLoop.GroupV.SoftLimit
