/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimWordFactors
import Mathlib.Algebra.BigOperators.Fin

/-! # The admissible factor choices in the centered word expansion -/

public section

open QED.ChainProof.SetDNest (sdSlots)

namespace QED.ChainProof.SetDWard

/-- Position of one closed slot among the seven affine factors. -/
@[expose] def sdSoftClosedIndex (i : Fin 4) : Fin 7 := (i.natAdd 2).castSucc

/-- Whether a closed entry is a slash factor. -/
@[expose] def SdSoftWord.flip (w : SdSoftWord) (i : Fin 4) : Bool :=
  sdWeylBlock (w.closedPair i).1 != sdWeylBlock (w.closedPair i).2

/-- Read the state of a closed slot from the choice of centered factors. -/
@[expose] def sdSoftChoiceState (w : SdSoftWord) (T : Finset (Fin 7)) (i : Fin 4) : Fin 3 :=
  if w.flip i then if sdSoftClosedIndex i ∈ T then 1 else 2 else 0

/-- A nonzero selection includes the centered reciprocal derivative precisely in the
denominator mode, and each centered closed entry is an undifferentiated slash entry. -/
theorem sd_softChoice_filter_center (w : SdSoftWord) (T : Finset (Fin 7))
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true) :
    (sdMomentClosed w.j w.bump).filter (fun i => sdSoftChoiceState w T i == 1) =
      (List.finRange 4).filter (fun i => decide (sdSoftClosedIndex i ∈ T)) := by
  simp only [sdMomentClosed, List.filter_filter]
  apply congrArg (fun p => (List.finRange 4).filter p)
  funext i
  by_cases hi : sdSoftClosedIndex i ∈ T
  · obtain ⟨hnum, hf⟩ := hT i hi
    have he : (w.bump || (i != w.j)) = true := by
      cases hb : w.bump
      · simpa [SdSoftWord.isNumDeriv, hb] using hnum
      · simp
    simp [sdSoftChoiceState, hi, hf, he]
  · simp [sdSoftChoiceState, hi]
    cases w.flip i <;> simp

private theorem sd_length_filter_finRange {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = ∑ i, if p i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.filter_cons, Fin.sum_univ_succ]
    cases p 0 <;> simp [List.filter_map, ih, add_comm]

/-- Every permitted choice has a number of centered factors equal to the
cardinality of its selection. -/
theorem sd_softChoice_center_length (w : SdSoftWord) (T : Finset (Fin 7))
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true)
    (hExtra : (Fin.last 6 ∈ T ↔ w.bump = true)) :
    (sdMomentCenter w.g w.j w.bump (sdSoftChoiceState w T)
      (decide (0 ∈ T)) (decide (1 ∈ T))).length = T.card := by
  have hc : T.card = ∑ i : Fin 7, if i ∈ T then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hc, Fin.sum_univ_castSucc, Fin.sum_univ_add (a := 2) (b := 4)]
  simp only [sdMomentCenter, List.length_append, List.length_map,
    sd_softChoice_filter_center w T hT,
    sd_length_filter_finRange, Fin.sum_univ_two, decide_eq_true_eq]
  have hi (i : Fin 4) : (i.natAdd 2).castSucc = sdSoftClosedIndex i := rfl
  simp_rw [hi]
  by_cases h₀ : (0 : Fin 7) ∈ T <;> by_cases h₁ : (1 : Fin 7) ∈ T <;>
    cases hb : w.bump <;> simp_all

/-- The selected centered and shifted rows meet the parity check used in the
sector certificate. -/
theorem sd_softChoice_admissible (w : SdSoftWord) (T : Finset (Fin 7))
    (hslot : (sdSlots w.g w.j).2 = true)
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true)
    (hExtra : (Fin.last 6 ∈ T ↔ w.bump = true))
    (hEven : Even T.card)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0)
    (hDeriv : w.bump = false → w.flip w.j = true) :
    sdMomentAdmissible w.g w.j w.bump (sdSoftChoiceState w T)
      (decide (0 ∈ T)) (decide (1 ∈ T)) = true := by
  have hcenter := sd_softChoice_center_length w T hT hExtra
  have hC : T.card % 2 = 0 := Nat.even_iff.mp hEven
  simp only [sdMomentAdmissible, hslot, Bool.true_and, hcenter, hC, beq_self_eq_true,
    Bool.and_true, beq_iff_eq]
  have hstate (i : Fin 4) : (sdSoftChoiceState w T i != 0) = w.flip i := by
    by_cases h : sdSoftClosedIndex i ∈ T <;>
      cases hb : w.flip i <;> simp [sdSoftChoiceState, h, hb]
  simp_rw [hstate]
  simp only [sdMomentClosed, List.filter_filter, sd_length_filter_finRange]
  cases hb : w.bump
  · have hs (i : Fin 4) :
        (if (w.flip i && (false || (i != w.j))) then 1 else 0 : ℕ) =
          if i ∈ Finset.univ.erase w.j then (if w.flip i then 1 else 0) else 0 := by
      by_cases h : i = w.j <;> simp [h]
    simp_rw [hs]
    rw [← Finset.sum_filter]
    have hsum : ∑ i ∈ Finset.univ.erase w.j, (if w.flip i then 1 else 0 : ℕ) + 1 =
        ∑ i : Fin 4, if w.flip i then 1 else 0 := by
      simpa only [hDeriv hb, ↓reduceIte] using
        (Finset.sum_erase_add _ (fun i : Fin 4 => if w.flip i then 1 else 0)
          (Finset.mem_univ w.j))
    have hfilter : Finset.univ.filter (· ∈ (Finset.univ.erase w.j)) =
        Finset.univ.erase w.j := by ext i; simp
    rw [hfilter]
    simp only [Bool.false_eq_true, ite_false]
    omega
  · simpa only [hb, Bool.true_or, Bool.and_true, ↓reduceIte] using hFlip

end QED.ChainProof.SetDWard

end
