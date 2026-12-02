/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimAssignment
public import QED.ChainProof.SetDPhotonLimRemainder
public import QED.ChainProof.SetDWardParamGapWord
import QED.ChainProof.SetDWardParamWordBounds

/-! # Photon assignments for the nine- and ten-line derivative words -/

public section

open Complex Filter MeasureTheory MvPolynomial
open scoped Topology
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexSet)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDWard

private def sdPhotonWordMark (s : Fin 3 → Bool) : Fin 9 → Option Bool :=
  ![some (s 0), some (s 1), some (s 2), none, none, none, none, none, none]

private theorem sd_photonWordMark_mass (s : Fin 3 → Bool) (m M : ℝ) (r : ℝ × ℝ) :
    sdPhotonAssignment (sdParamMasses 0 m M) (sdPhotonWordMark s) r =
      sdParamMasses (sdParamPhotonMass r.1 r.2 s) m M := by
  funext i
  fin_cases i <;> simp [sdPhotonAssignment, sdPhotonWordMark, sdParamMasses, sdParamPhotonMass]
  · cases s 0 <;> rfl
  · cases s 1 <;> rfl
  · cases s 2 <;> rfl

private theorem sd_photonWordMark_zero (s : Fin 3 → Bool) (m M : ℝ) (i : Fin 9)
    (hi : sdPhotonWordMark s i ≠ none) : sdParamMasses 0 m M i = 0 := by
  fin_cases i <;> first | rfl | exact (hi rfl).elim

private theorem sd_photonWordMark_heavy (s : Fin 3 → Bool) :
    (∃ i : Fin 9, sdPhotonWordMark s i = some true) ↔ s ≠ fun _ => false := by
  constructor
  · rintro ⟨i, hi⟩ h
    subst s
    fin_cases i <;> cases hi
  · intro hs
    have hex : ∃ k : Fin 3, s k = true := by
      by_contra! h
      exact hs (funext fun k => Bool.eq_false_of_not_eq_true (h k))
    obtain ⟨k, hk⟩ := hex
    refine ⟨k.castLE (by decide), ?_⟩
    fin_cases k <;> simpa [sdPhotonWordMark] using hk

/-- A nine-line derivative word has the required assignment limit once its
massless even kernel has a joint integrable majorant. -/
theorem sd_tendsto_paramWord_nine_photon (o : Bool) (g : Fin 3) (j : Fin 4)
    (s : Fin 3 → Bool) (m M : ℝ) (v : Fin 4 → ℝ)
    (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) (hM : 0 < M)
    (hInt : Integrable (fun z : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdEvenWickKernel (sdParamAlpha o g) (sdParamOffsets g (restMomentum m) 0)
        (sdParamMasses 0 m M)
        (sdProductPoly (sdParamAlpha o g) (sdParamOffsets g (restMomentum m) 0)
          (sdParamWordPoly m M v false g (some false) j rs) K) z.1 z.2)
      ((volume.restrict (simplexSet 8)).prod volume)) :
    Tendsto (fun r : ℝ × ℝ =>
      sdParamWordValue o g (sdParamPhotonMass r.1 r.2 s) m M (restMomentum m) 0 v
        false (some false) j rs K) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (if s = (fun _ => false) then
        sdParamWordValue o g 0 m M (restMomentum m) 0 v false (some false) j rs K
        else 0)) := by
  let a := sdParamAlpha o g
  let p := sdParamOffsets g (restMomentum m) 0
  let P := sdProductPoly a p (sdParamWordPoly m M v false g (some false) j rs) K
  have hd : P.totalDegree + 4 * 3 < 2 * (8 + 1) :=
    (Nat.add_le_add_right
      (sd_productPoly_degree_le a p _ K _ fun i =>
        sd_paramWordPoly_degree m M v false g (some false) j rs i) _).trans_lt
      (sd_paramWordDegree_num_total false g j)
  have hh := sd_tendsto_pvL_photonAssignment (by decide : 0 < 8) a p
    (sdParamMasses 0 m M) (sdPhotonWordMark s) P (sd_photonWordMark_zero s m M)
    (sd_paramAlpha_span o g) (sd_zero_photon_remainder_ae o g hM) hd hInt
  by_cases hs : s = (fun _ => false)
  · have hn := mt (sd_photonWordMark_heavy s).mp (not_not_intro hs)
    simpa only [sd_photonWordMark_mass, ite_eq_right hn, ite_eq_left hs,
      sdParamWordValue, Option.some.injEq, ite_eq_right Bool.false_ne_true, P, a, p] using hh
  · have h := (sd_photonWordMark_heavy s).mpr hs
    simpa only [sd_photonWordMark_mass, ite_eq_left h, ite_eq_right hs,
      sdParamWordValue, Option.some.injEq, ite_eq_right Bool.false_ne_true, P, a, p] using hh

private def sdPhotonWordMarkRepeat (s : Fin 3 → Bool) : Fin 10 → Option Bool :=
  Fin.snoc (sdPhotonWordMark s) none

private theorem sd_photonRepeatWordMark_mass (s : Fin 3 → Bool) (m M : ℝ) (r : ℝ × ℝ)
    (j : Fin 4) :
    sdPhotonAssignment (sdParamRepeat (sdParamMasses 0 m M) j) (sdPhotonWordMarkRepeat s) r =
      sdParamRepeat (sdParamMasses (sdParamPhotonMass r.1 r.2 s) m M) j := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [sdPhotonAssignment, sdPhotonWordMarkRepeat, Fin.snoc_last, sdParamRepeat]
    fin_cases j <;> rfl
  | cast i =>
    have h := congrFun (sd_photonWordMark_mass s m M r) i
    simpa only [sdPhotonAssignment, sdPhotonWordMarkRepeat, Fin.snoc_castSucc,
      sdParamRepeat] using h

private theorem sd_photonRepeatWordMark_zero (s : Fin 3 → Bool) (m M : ℝ) (j : Fin 4)
    (i : Fin 10) (hi : sdPhotonWordMarkRepeat s i ≠ none) :
    sdParamRepeat (sdParamMasses 0 m M) j i = 0 := by
  induction i using Fin.lastCases with
  | last => exact (hi rfl).elim
  | cast i =>
    simp only [sdPhotonWordMarkRepeat, Fin.snoc_castSucc] at hi
    simpa only [sdParamRepeat, Fin.snoc_castSucc] using sd_photonWordMark_zero s m M i hi

private theorem sd_photonRepeatWordMark_heavy (s : Fin 3 → Bool) :
    (∃ i : Fin 10, sdPhotonWordMarkRepeat s i = some true) ↔ s ≠ fun _ => false := by
  rw [← sd_photonWordMark_heavy]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => cases hi
    | cast i =>
      exact ⟨i, by simpa only [sdPhotonWordMarkRepeat, Fin.snoc_castSucc] using hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.castSucc, by simpa only [sdPhotonWordMarkRepeat, Fin.snoc_castSucc] using hi⟩

/-- A ten-line derivative word has the required assignment limit once its
massless even kernel has a joint integrable majorant. -/
theorem sd_tendsto_paramWord_ten_photon (o : Bool) (g : Fin 3) (j : Fin 4)
    (s : Fin 3 → Bool) (m M : ℝ) (v : Fin 4 → ℝ)
    (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) (hM : 0 < M)
    (hInt : Integrable (fun z : (Fin 9 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdEvenWickKernel (sdParamRepeat (sdParamAlpha o g) j)
        (sdParamRepeat (sdParamOffsets g (restMomentum m) 0) j)
        (sdParamRepeat (sdParamMasses 0 m M) j)
        (sdProductPoly (sdParamRepeat (sdParamAlpha o g) j)
          (sdParamRepeat (sdParamOffsets g (restMomentum m) 0) j)
          (Fin.snoc (sdParamWordPoly m M v false g (some true) j rs) 1) K) z.1 z.2)
      ((volume.restrict (simplexSet 9)).prod volume)) :
    Tendsto (fun r : ℝ × ℝ =>
      sdParamWordValue o g (sdParamPhotonMass r.1 r.2 s) m M (restMomentum m) 0 v
        false (some true) j rs K) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (if s = (fun _ => false) then
        sdParamWordValue o g 0 m M (restMomentum m) 0 v false (some true) j rs K
        else 0)) := by
  let a := sdParamRepeat (sdParamAlpha o g) j
  let p := sdParamRepeat (sdParamOffsets g (restMomentum m) 0) j
  let M₀ := sdParamRepeat (sdParamMasses 0 m M) j
  let R : Fin 10 → MvPolynomial (Fin 4) ℂ :=
    Fin.snoc (sdParamWordPoly m M v false g (some true) j rs) 1
  let P := sdProductPoly a p R K
  let d : Fin 10 → ℕ := Fin.snoc (sdParamWordDegree false g (some true) j) 0
  have hD (i : Fin 10) : (R i).totalDegree ≤ d i := by
    induction i using Fin.lastCases with
    | last => simp only [R, d, Fin.snoc_last, totalDegree_one, le_refl]
    | cast i =>
      simpa only [R, d, Fin.snoc_castSucc] using
        sd_paramWordPoly_degree m M v false g (some true) j rs i
  have hd : P.totalDegree + 4 * 3 < 2 * (9 + 1) :=
    (Nat.add_le_add_right (sd_productPoly_degree_le a p R K d hD) _).trans_lt
      (sd_paramWordDegree_den_total false g j)
  have hspan (y : Fin 3 → ℝ) (h : ∀ i, ∑ k, a i k * y k = 0) : y = 0 :=
    sd_paramAlpha_span o g y fun i => by
      simpa only [a, sdParamRepeat, Fin.snoc_castSucc] using h i.castSucc
  have hh := sd_tendsto_pvL_photonAssignment (by decide : 0 < 9) a p M₀
    (sdPhotonWordMarkRepeat s) P (sd_photonRepeatWordMark_zero s m M j) hspan
    (sd_zero_photon_repeat_remainder_ae o g j hM) hd hInt
  by_cases hs : s = (fun _ => false)
  · have hn := mt (sd_photonRepeatWordMark_heavy s).mp (not_not_intro hs)
    simpa only [sd_photonRepeatWordMark_mass, ite_eq_right hn, ite_eq_left hs,
      sdParamWordValue, ↓reduceIte, M₀, P, R, a, p] using hh
  · have h := (sd_photonRepeatWordMark_heavy s).mpr hs
    simpa only [sd_photonRepeatWordMark_mass, ite_eq_left h, ite_eq_right hs,
      sdParamWordValue, ↓reduceIte, M₀, P, R, a, p] using hh

end QED.ChainProof.SetDWard

end
