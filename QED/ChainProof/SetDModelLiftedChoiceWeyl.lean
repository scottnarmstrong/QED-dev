/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedChoiceBound
public import QED.ChainProof.SetDWardSlots

/-!
# Weyl selection before lifted reflection

The Weyl rule controls the closed spin entries independently of the
reflection parity of the complete numerator.
-/

public section

open QED.ChainProof.SetDWard QED.ChainProof.SetDNest

namespace QED.ChainProof.SetDModel

private theorem length_filter_finRange {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = ∑ i, if p i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.filter_cons, Fin.sum_univ_succ]
    cases p 0 <;> simp [List.filter_map, ih, add_comm]

/-- The state selected by a word with an even number of Weyl flips meets
the Weyl condition of the lifted margin certificate. -/
theorem sdModel_liftChoice_of_weyl (w : SdSoftWord) (T : Finset (Fin 7))
    (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0)
    (hDeriv : w.bump = false → w.flip w.j = true) :
    sdModelLiftChoice w.g w.j w.bump (sdSoftChoiceState w T) = true := by
  have hstate (i : Fin 4) : (sdSoftChoiceState w T i != 0) = w.flip i := by
    by_cases h : sdSoftClosedIndex i ∈ T <;>
      cases hb : w.flip i <;> simp [sdSoftChoiceState, h, hb]
  simp only [sdModelLiftChoice, hslot, Bool.true_and, beq_iff_eq]
  simp_rw [hstate]
  simp only [sdMomentClosed, List.filter_filter, length_filter_finRange]
  cases hb : w.bump
  · have hs (i : Fin 4) :
        (if (w.flip i && (false || (i != w.j))) then 1 else 0 : ℕ) =
          if i ∈ Finset.univ.erase w.j then (if w.flip i then 1 else 0) else 0 := by
      by_cases h : i = w.j <;> simp [h]
    simp_rw [hs]
    rw [← Finset.sum_filter]
    have hsum : ∑ i ∈ Finset.univ.erase w.j, (if w.flip i then 1 else 0 : ℕ) + 1 =
        ∑ i : Fin 4, if w.flip i then 1 else 0 := by
      simpa only [hDeriv hb, ite_true] using
        (Finset.sum_erase_add _ (fun i : Fin 4 => if w.flip i then 1 else 0)
          (Finset.mem_univ w.j))
    have hfilter : Finset.univ.filter (· ∈ (Finset.univ.erase w.j)) =
        Finset.univ.erase w.j := by ext i; simp
    rw [hfilter]
    simp only [Bool.false_eq_true, ite_false]
    omega
  · simpa only [hb, Bool.true_or, Bool.and_true, ite_true] using hFlip

/-- Incompatible selections of the reciprocal derivative vanish. -/
theorem sdModel_liftedChoice_extra_zero (w : SdSoftWord) (T : Finset (Fin 7))
    (h : ¬(Fin.last 6 ∈ T ↔ w.bump = true)) (l : List (Fin 8 × Fin 4))
    (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdModelLiftedChoiceKernel w T l z ℓ = 0 := by
  by_cases ht : Fin.last 6 ∈ T
  · have hb : w.bump = false := Bool.eq_false_of_not_eq_true (fun hb => h (iff_of_true ht hb))
    have hg : sdSoftWordLinear w ℓ (Fin.last 6) = 0 := by
      simp only [sdSoftWordLinear, Fin.snoc_last, hb, Bool.false_eq_true, ite_false]
    simp only [sdModelLiftedChoiceKernel, sdSoftChoiceKernel, Finset.prod_eq_zero ht hg, zero_mul]
  · have hb : w.bump = true := by
      by_contra hb
      exact h (iff_of_false ht hb)
    have hg : sdSoftWordConst w z (Fin.last 6) = 0 := by
      simp only [sdSoftWordConst, Fin.snoc_last, hb, ite_true]
    have hh := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩
    simp only [sdModelLiftedChoiceKernel, sdSoftChoiceKernel,
      Finset.prod_eq_zero hh hg, mul_zero, zero_mul]

/-- A differentiated or same-block centered electron factor vanishes. -/
theorem sdModel_liftedChoice_bad_center_zero (w : SdSoftWord) (T : Finset (Fin 7))
    (i : Fin 4) (hi : sdSoftClosedIndex i ∈ T)
    (h : ¬(w.isNumDeriv i = false ∧ w.flip i = true))
    (l : List (Fin 8 × Fin 4)) (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdModelLiftedChoiceKernel w T l z ℓ = 0 := by
  have hzero : sdSoftWordLinear w ℓ (sdSoftClosedIndex i) = 0 := by
    simp only [sdSoftWordLinear, sdSoftClosedIndex, Fin.snoc_castSucc, Fin.addCases_right,
      sdSoftClosedLinear]
    by_cases hd : w.isNumDeriv i = false
    · have hnot : ¬w.flip i = true := fun hh => h ⟨hd, hh⟩
      have hsame : sdWeylBlock (w.closedPair i).1 = sdWeylBlock (w.closedPair i).2 := by
        by_contra hh
        exact hnot (bne_iff_ne.mpr hh)
      simp only [hd, Bool.false_eq_true, ite_false, sd_softElectronLinear_same_block _ hsame]
    · simp [Bool.eq_true_of_not_eq_false hd]
  simp only [sdModelLiftedChoiceKernel, sdSoftChoiceKernel,
    Finset.prod_eq_zero hi hzero, zero_mul]

end QED.ChainProof.SetDModel
