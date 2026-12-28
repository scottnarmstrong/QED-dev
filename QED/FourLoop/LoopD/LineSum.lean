/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineCompare
public import QED.FourLoop.LoopD.LineCheck0
public import QED.FourLoop.LoopD.LineCheck1
public import QED.FourLoop.LoopD.LineCheck2

/-!
# Group IV(d): the open line is the table

* `sum_words`: for a closed word with each of the photons once and no other index, the combination
  of the diagrams is the sum over the table `lineWords`;
* `sum_line`: **the same for the closed loops of the three families.**
-/

public section

open QED.DimReg.FormalTrace
open QED.FourLoop.LoopC (Mom siteLetter)

namespace QED.FourLoop.LoopD.LineRun

variable {R : Type*} [CommRing R] (d : R) {B : Mom → Mom → R}

/-- The conditions on the table hold. -/
theorem table_ok : TableOk lineWords := by
  unfold TableOk
  decide +kernel

theorem check_classes (cl : ℕ) (h : cl ∈ Finset.range 3) :
    lineCheck cl lineTerms lineWords = true := by
  have h := Finset.mem_range.1 h
  interval_cases cl
  exacts [check_class0, check_class1, check_class2]

/-- **The combination of the diagrams is the sum over the table.** -/
theorem sum_words (hB : ∀ v w, B v w = B w v) (hp : B LoopC.ext LoopC.ext = -1)
    {L : List (Factor Mom)} (hL : Closed4 L) :
    lineTotal d B L = (lineWords.map fun w => lineCoef d B w.2 *
      wordTrace d B 1 (L.map (Factor.sub (siteLetter lineVec w.1)))).sum := by
  have hA : Four [4, 5, 6, 7] := ⟨rfl, by decide⟩
  have h1 : L.map (Factor.sub (place vec [4, 5, 6, 7])) = L := by
    refine (List.map_congr_left fun x hx => ?_).trans L.map_id
    rcases x with (v | r) | v
    · rfl
    · have h := lt_of_photon hL hx
      interval_cases r <;> rfl
    · rfl
  have h2 (l : List ℕ) : letterVal d B L (l.map (dec vec)) = openS d B vec L l [4, 5, 6, 7] := by
    conv_lhs => rw [← h1]
    rw [letterVal, ev_map_sub, openS]
  have h3 (α : Type) (K : List α) (f : ℕ → α → R) :
      (K.map fun t => ∑ cl ∈ Finset.range 3, f cl t).sum =
        ∑ cl ∈ Finset.range 3, (K.map (f cl)).sum := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.sum_map_add, zero_add]
  rw [sum_lineTerms hB hL]
  trans (lineTerms.map fun t => ∑ cl ∈ Finset.range 3, (t.1 : R) * mono d B vec t.2.1 *
    sumS d B vec (onClass cl fun A => 4 * word d B vec L A) 6 t.2.2 [4, 5, 6, 7]).sum
  · refine congrArg _ (List.map_congr_left fun t ht => ?_)
    obtain ⟨h4, h5, -⟩ := terms_check t ht
    rw [← Finset.mul_sum, sum_classes _ 6 _ _ h5 hA, h2,
      openS_eq_sumS (fun q hq => by rw [hL q, ite_eq_right (by omega)]) 6 _ _ h4 h5 hA]
  · rw [h3, Finset.sum_congr rfl fun cl hcl =>
      class_eq hB hp hL terms_check table_ok (check_classes cl hcl), ← h3]
    refine congrArg _ (List.map_congr_left fun w _ => ?_)
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (cls_lt _))]

end QED.FourLoop.LoopD.LineRun

namespace QED.FourLoop.LoopD

open LineRun

/-- **The open line in the closed loops of the three families is the table.** -/
theorem sum_line {R : Type*} [CommRing R] (d : R) {B : Mom → Mom → R}
    (hB : ∀ v w, B v w = B w v) (hp : B LoopC.ext LoopC.ext = -1) (F : Fin 3) :
    lineTotal d B (loopWord F) = (lineWords.map fun w => lineCoef d B w.2 *
      wordTrace d B 1 ((loopWord F).map (Factor.sub (siteLetter lineVec w.1)))).sum :=
  sum_words d hB hp fun q => by
    by_cases h : q < 4
    · rw [ite_eq_left h]
      interval_cases q <;> fin_cases F <;> rfl
    · rw [ite_eq_right h]
      have h1 (j : Fin 4) : ord F j < 4 := by revert F j; decide
      have h2 (j : Fin 4) : countF q [LoopC.ix (ord F j), .prop (ring F j)] = 0 := by
        have := h1 j
        rw [LoopC.ix, countF_idx, countF_prop, ite_eq_right (by omega)]
        rfl
      simp only [loopWord, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, countF_append, h2]
      rfl

end QED.FourLoop.LoopD

end
