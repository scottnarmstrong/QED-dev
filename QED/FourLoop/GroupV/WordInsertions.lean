/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordMatrices

/-!
# Unit points and transfer points keep the photons of a word

`isCovered_hasEnds`: after insertion of unit points and of one transfer point every line of an
irreducible word still lies under a photon, and each photon still has its two ends.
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

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- Read the photon name at a point, if present. -/
private def photonName : Point 4 → Option Photon
  | .photon i => some i
  | _ => none

/-- Reading photon names preserves the count of each photon end. -/
private theorem count_photon (v : List (Point 4)) (i : Photon) :
    v.count (.photon i) = (v.filterMap photonName).count i := by
  rw [List.count_filterMap, List.count_eq_countP]
  apply List.countP_congr
  intro x _
  cases x <;> simp [photonName]

/-- Removing the external vertex from a marked word recovers the original names. -/
private theorem filterMap_mark (w : List Photon) (p : Option ℕ) :
    (markedWord w p).filterMap id = w := by
  cases p <;> simp [markedWord, List.filterMap_map, -List.map_take, -List.map_drop]

/-- A legal external vertex leaves the first and last letters unchanged. -/
private theorem mark_endpoints {w : List Photon} {p : Option ℕ} (hw : w ≠ [])
    (hp : IsPosition w p) :
    (markedWord w p).head? = w.head?.map some ∧ (markedWord w p).getLast? = w.getLast?.map some :=
        by
  cases p with
  | none => simp [markedWord]
  | some n =>
    obtain ⟨hn, hn'⟩ := hp
    constructor
    · simp [markedWord, List.head?_take, Nat.ne_of_gt hn, List.head?_eq_some_head hw]
    · have hd : ((w.drop n).map some) ≠ [] := by
        simp [List.drop_eq_nil_iff, Nat.not_le.mpr hn']
      rw [markedWord, List.getLast?_append_of_ne_nil _ hd,
        List.getLast?_map, List.getLast?_drop, ite_eq_right (Nat.not_le.mpr hn')]

/-- Reading the photon names of a spread word erases its unit points and external vertex. -/
private theorem filterMap_spread (v : List (Option Photon)) (a : Fin v.length → Fin 5) :
    (insertUnits v a).filterMap photonName = v.filterMap id := by
  have block (letter : Option Photon) (n : ℕ) :
      (Point.ofMark letter :: List.replicate n Point.unit).filterMap photonName = letter.toList :=
          by
    have hu : (List.replicate n Point.unit).filterMap photonName = [] :=
      List.filterMap_replicate_of_none rfl
    cases letter <;> simp [List.filterMap_cons, Point.ofMark, photonName, hu]
  rw [insertUnits, List.filterMap_flatten, List.map_ofFn]
  change (List.ofFn fun i : Fin v.length =>
    (Point.ofMark (v.get i) :: List.replicate (a i).val Point.unit).filterMap photonName).flatten =
        _
  simp only [block]
  rw [List.ofFn_comp', List.ofFn_get, ← List.flatMap_def]
  exact (List.filterMap_eq_flatMap_toList id v).symm

/-- The first point of a spread word comes from its first letter. -/
private theorem head_spread (v : List (Option Photon)) (a : Fin v.length → Fin 5) :
    (insertUnits v a).head? = v.head?.map Point.ofMark := by
  cases v <;> simp [insertUnits]

/-- With zero units after the last letter, that letter gives the last point. -/
private theorem last_spread (v : List (Option Photon)) (a : Fin v.length → Fin 5)
    (ha : ∀ i, i.val + 1 = v.length → a i = 0) :
    (insertUnits v a).getLast? = v.getLast?.map Point.ofMark := by
  cases v with
  | nil => simp [insertUnits]
  | cons x xs =>
    have hzero : a (Fin.last xs.length) = 0 := ha _ rfl
    have hlast : (x :: xs).getLast? = some ((x :: xs).get (Fin.last xs.length)) := by
      rw [List.getLast?_eq_getElem?]
      simp [Fin.last]
    rw [insertUnits, List.ofFn_succ_last, List.flatten_append]
    simp [hzero, hlast]

/-- Both sides of an interior cut still contain photon ends after erasing the other points. -/
private theorem covered_of_photons {T : Finset Photon} {w : List Photon} {v : List (Point 4)}
    {first last : Photon} (hw : IsIrreducibleWord T w) (hword : v.filterMap photonName = w)
    (hfirst : v.head? = some (.photon first)) (hlast : v.getLast? = some (.photon last)) :
        IsCovered v := by
  intro e he
  have he' : e + 1 < v.length := by
    unfold lineCount at he
    omega
  let beforeCut := (v.take (e + 1)).filterMap photonName
  let afterCut := (v.drop (e + 1)).filterMap photonName
  have hsplit : beforeCut ++ afterCut = w := by
    dsimp [beforeCut, afterCut]
    rw [← List.filterMap_append, List.take_append_drop, hword]
  have hprefix : 0 < beforeCut.length := by
    apply List.length_pos_of_mem (a := first)
    exact List.mem_filterMap.mpr ⟨.photon first, List.mem_of_head? (by simp [List.head?_take,
        hfirst]), rfl⟩
  have hsuffix : 0 < afterCut.length := by
    apply List.length_pos_of_mem (a := last)
    exact List.mem_filterMap.mpr ⟨.photon last,
      List.mem_of_getLast? (by simp [List.getLast?_drop, Nat.not_le.mpr he', hlast]), rfl⟩
  have hlen : beforeCut.length < w.length := by
    simpa only [← hsplit, List.length_append, Nat.lt_add_right_iff_pos] using hsuffix
  have htake : w.take beforeCut.length = beforeCut := by rw [← hsplit, List.take_left]
  obtain ⟨i, _, hi⟩ := hw.2.2.2 _ hprefix hlen
  rw [htake] at hi
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (count_photon _ i).trans hi⟩⟩

/-- The photon counts of the original proper word give the required ends. -/
private theorem ends_of_photons {T : Finset Photon} {w : List Photon} {v : List (Point 4)}
    (hw : IsIrreducibleWord T w) (hword : v.filterMap photonName = w) : HasEnds T v := by
  intro i
  rw [count_photon, hword]
  by_cases hi : i ∈ T
  · simpa [hi] using hw.2.2.1 i hi
  · rw [ite_eq_right hi, List.count_eq_zero]
    intro himem
    apply hi
    rw [← hw.2.1]
    exact List.mem_toFinset.mpr himem

/-- A mass insertion assignment keeps both end photons and all photon names. -/
private theorem covered_ends_spread {T : Finset Photon} {w : List Photon} (hw :
    IsIrreducibleWord T w)
    {p : Option ℕ} (hp : IsPosition w p) {j k : ℕ} {a : Fin (markedWord w p).length → Fin 5}
    (ha : a ∈ Reference.massOrders (markedWord w p) (p.getD (markedWord w p).length) j k) :
    IsCovered (insertUnits (markedWord w p) a) ∧ HasEnds T (insertUnits (markedWord w p) a) := by
  have hw' : w ≠ [] := by
    obtain ⟨i, hi⟩ := hw.1
    rw [← hw.2.1] at hi
    exact List.ne_nil_of_mem (List.mem_toFinset.mp hi)
  have hzero : ∀ i, i.val + 1 = (markedWord w p).length → a i = 0 := by
    unfold Reference.massOrders at ha
    exact (Finset.mem_filter.mp ha).2.1
  obtain ⟨hfirst, hlast⟩ := mark_endpoints hw' hp
  have hword := (filterMap_spread (markedWord w p) a).trans (filterMap_mark w p)
  refine ⟨covered_of_photons (first := w.head hw') (last := w.getLast hw') hw hword ?_ ?_,
    ends_of_photons hw hword⟩
  · simp [head_spread, hfirst, List.head?_eq_some_head hw', Point.ofMark]
  · simp [last_spread _ _ hzero, hlast, List.getLast?_eq_some_getLast hw', Point.ofMark]

/-- An in-range insertion places a point between the corresponding prefix and suffix. -/
theorem insertIdx_at_split {α : Type*} (v : List α) (x : α) {n : ℕ}
    (hn : n ≤ v.length) : v.insertIdx n x = v.take n ++ x :: v.drop n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    cases v with
    | nil => simp at hn
    | cons y ys =>
      have h : n ≤ ys.length := by simpa using hn
      simpa using congrArg (List.cons y) (ih ys h)

/-- Past an inserted transfer point, erasing it shifts the prefix length by one. -/
private theorem photons_past_kick (v : List (Point 4)) {n e : ℕ} (hn : n ≤ v.length)
    (he : n ≤ e) :
    ((v.insertIdx n .transfer).take (e + 1)).filterMap photonName =
        (v.take e).filterMap photonName := by
  have hlen : (v.take n).length = n := List.length_take_of_le hn
  have hshift : (v.take n).length + (e - n + 1) = e + 1 := by omega
  have htake : v.take e = v.take n ++ (v.drop n).take (e - n) := by
    conv_lhs => rw [show e = n + (e - n) by omega, List.take_add]
  rw [insertIdx_at_split v .transfer hn, ← hshift, List.take_length_add_append, List.take_succ_cons,
    htake]
  simp [List.filterMap_cons, photonName]

/-- An interior transfer point preserves the covered gaps and all photon ends. -/
private theorem covered_ends_insert_kick {T : Finset Photon} {v : List (Point 4)}
    (hCovered : IsCovered v) (hEnds : HasEnds T v) {g : ℕ} (hg : g < lineCount v) :
    IsCovered (v.insertIdx (g + 1) .transfer) ∧ HasEnds T (v.insertIdx (g + 1) .transfer) := by
  have hg' : g + 1 < v.length := by
    unfold lineCount at hg
    omega
  have hn : g + 1 ≤ v.length := hg'.le
  constructor
  · intro e he
    have hlen := List.length_insertIdx_of_le_length hn (Point.transfer : Point 4)
    unfold lineCount at he
    by_cases h : e < g + 1
    · have he' : e < lineCount v := by unfold lineCount; omega
      have htake := List.take_insertIdx_eq_take_of_le v (Point.transfer : Point 4) (e + 1) (g +
          1) (by omega)
      simpa only [photonsOver, htake] using hCovered e he'
    · have he' : e - 1 < lineCount v := by unfold lineCount; omega
      have hindex : e - 1 + 1 = e := by omega
      have htake := photons_past_kick v hn (Nat.le_of_not_gt h)
      simpa only [photonsOver, count_photon, hindex, htake] using hCovered (e - 1) he'
  · have hword : (v.insertIdx (g + 1) .transfer).filterMap photonName = v.filterMap photonName := by
      rw [insertIdx_at_split v .transfer hn, List.filterMap_append,
        List.filterMap_cons_none (rfl : photonName .transfer = none), ← List.filterMap_append,
        List.take_append_drop]
    intro i
    simpa only [count_photon, hword] using hEnds i

/-- **The words with unit points and a transfer point are covered.** -/
theorem isCovered_hasEnds :
    (∀ T w, IsIrreducibleWord T w → ∀ p, IsPosition w p → ∀ j k,
        ∀ a ∈ Reference.massOrders (markedWord w p) (p.getD (markedWord w p).length) j k,
    IsCovered (insertUnits (markedWord w p) a) ∧ HasEnds T (insertUnits (markedWord w p) a)) ∧
  ∀ T v, IsCovered v → HasEnds T v → ∀ g < lineCount v,
    IsCovered (v.insertIdx (g + 1) .transfer) ∧ HasEnds T (v.insertIdx (g + 1) .transfer) := by
  constructor
  · intro T w hw p hp j k a ha
    exact covered_ends_spread hw hp ha
  · intro T v hCovered hEnds g hg
    exact covered_ends_insert_kick hCovered hEnds hg

end

end QED.FourLoop.GroupV.Word

end
