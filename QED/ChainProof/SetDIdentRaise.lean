/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDIdentConv
public import QED.ChainProof.SetDModelMerged
import QED.DimReg.LPLiftOrthant

/-!
# Raising the face labels to the parent

A negative derivative in one of the eight face coordinates raises the corresponding integer label
by one in the Gamma-normalized face integral. The derivatives are applied one coordinate at a
time in the order of `sdModelSchwingerDiff`, so no exchange of derivatives is used.
-/

public section

open Complex MvPolynomial Filter MeasureTheory Set
open QED.DimReg QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.DimReg.LPLift
open QED.DimReg.TwoLoopSESector (atRe eventually_re_gt)
open QED.ChainProof.SetDModel (sdModelNegativePartial)

namespace QED.ChainProof.SetDIdent

/-- The Gamma-normalized face integral of a jet family at an integer label on the line. -/
@[expose] noncomputable def faceIntegral (g : ℂ → (Fin 9 → ℝ) → ℂ) (n : Fin 8 → ℤ)
    (d₀ l : ℂ) : ℂ :=
  (∏ i, Gamma (lineNu w8 n l i))⁻¹ * ∫ x in posOrthant 8,
    (∏ i, (x i : ℂ) ^ (lineNu w8 n l i - 1)) * g (lineD h8 d₀ l) (Fin.snoc x 0)

theorem IsSetDJet.negativePartial {g : ℂ → (Fin 9 → ℝ) → ℂ} (hg : IsSetDJet g) (i : Fin 9) :
    IsSetDJet fun d => sdModelNegativePartial i (g d) :=
  (IsJet.negDeriv _ _ hg i).1

theorem IsSetDJet.iterate {g : ℂ → (Fin 9 → ℝ) → ℂ} (hg : IsSetDJet g) (i : Fin 9) (k : ℕ) :
    IsSetDJet fun d => (sdModelNegativePartial i)^[k] (g d) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.negativePartial i

private theorem lineNu_re_pos (n : Fin 8 → ℤ) :
    ∀ᶠ l in atRe, ∀ i, 0 < (lineNu w8 n l i).re := by
  refine eventually_all.2 fun i => ?_
  filter_upwards [eventually_re_gt |(n i : ℝ)|] with l hl
  have hw : w8 i = 2 := by fin_cases i <;> rfl
  have h : (lineNu w8 n l i).re = n i + 2 * l.re := by simp [lineNu, hw]
  rw [h]
  linarith [neg_abs_le (n i : ℝ), abs_nonneg (n i : ℝ)]

private theorem lineNu_update (n : Fin 8 → ℤ) (i : Fin 8) (l : ℂ) :
    lineNu w8 (Function.update n i (n i + 1)) l =
      fun j => lineNu w8 n l j + ((Pi.single i 1 : Fin 8 → ℕ) j : ℂ) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [lineNu]
    ring
  · simp [lineNu, h]

/-- One negative derivative raises one label by one. -/
theorem eventually_faceIntegral_step {g : ℂ → (Fin 9 → ℝ) → ℂ} (hg : IsSetDJet g)
    (n : Fin 8 → ℤ) (i : Fin 8) (d₀ : ℂ) :
    ∀ᶠ l in atRe, faceIntegral g n d₀ l =
      faceIntegral (fun d => sdModelNegativePartial i.castSucc (g d))
        (Function.update n i (n i + 1)) d₀ l := by
  filter_upwards [lineNu_re_pos n, hg.eventually_integrable n d₀,
    (hg.negativePartial i.castSucc).eventually_integrable (Function.update n i (n i + 1)) d₀]
    with l hpos h0 h1
  let r : Fin 8 → ℕ := Pi.single i 1
  let G := g (lineD h8 d₀ l)
  let D (k : Fin 8 → ℕ) (x : Fin 8 → ℝ) : ℂ :=
    if k i = 0 then G (Fin.snoc x 0) else sdModelNegativePartial i.castSucc G (Fin.snoc x 0)
  have hk (k : Fin 8 → ℕ) (hkr : k ≤ r) : k = 0 ∨ k = r := by
    have hj (j : Fin 8) (hj : j ≠ i) : k j = 0 := by
      have := hkr j
      simpa [r, hj] using this
    have hi : k i ≤ 1 := by simpa [r] using hkr i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h | h
    · refine .inl (funext fun j => ?_)
      by_cases hji : j = i
      · rw [hji, h]; rfl
      · exact hj j hji
    · refine .inr (funext fun j => ?_)
      by_cases hji : j = i
      · rw [hji, h]; simp [r]
      · rw [hj j hji]; simp [r, hji]
  have hD0 : D 0 = fun x => G (Fin.snoc x 0) := by simp [D]
  have hDr : D r = fun x => sdModelNegativePartial i.castSucc G (Fin.snoc x 0) := by
    simp [D, r]
  have h := orthant_gamma_multi (lineNu w8 n l) r hpos D (fun k j hkj hkr x hx => ?_)
    (fun k hkr => ?_)
  · rw [hD0, hDr] at h
    rw [faceIntegral, faceIntegral, lineNu_update n i l]
    exact h
  · have hji : j = i := by
      by_contra hne
      simp [r, hne] at hkj
    subst hji
    have hk0 : k = 0 := (hk k hkr).resolve_right fun h => by rw [h] at hkj; exact lt_irrefl _ hkj
    subst hk0
    have hd := (IsJet.negDeriv _ _ hg j.castSucc).2 (lineD h8 d₀ l) (Fin.snoc x 0)
      (setDProjectiveFamily_U_pos_snoc hx le_rfl)
    rw [hD0]
    have hup (t : ℝ) : (Fin.snoc (Function.update x j t) 0 : Fin 9 → ℝ) =
        Function.update (Fin.snoc x 0) j.castSucc t := Fin.snoc_update ..
    simp only [hup]
    have hv : -D (Function.update (0 : Fin 8 → ℕ) j ((0 : Fin 8 → ℕ) j + 1)) x =
        deriv (fun t => G (Function.update (Fin.snoc x 0) j.castSucc t))
          ((Fin.snoc x 0 : Fin 9 → ℝ) j.castSucc) := by
      simp [D, sdModelNegativePartial]
    rw [hv]
    simpa only [Fin.snoc_castSucc] using hd
  · rcases hk k hkr with rfl | rfl
    · rw [hD0]
      simpa using h0
    · rw [hDr]
      have h2 := h1
      rw [lineNu_update n i l] at h2
      exact h2

private theorem eventually_faceIntegral_iterate {g : ℂ → (Fin 9 → ℝ) → ℂ} (hg : IsSetDJet g)
    (n : Fin 8 → ℤ) (i : Fin 8) (k : ℕ) (d₀ : ℂ) :
    ∀ᶠ l in atRe, faceIntegral g n d₀ l =
      faceIntegral (fun d => (sdModelNegativePartial i.castSucc)^[k] (g d))
        (Function.update n i (n i + k)) d₀ l := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih, eventually_faceIntegral_step (hg.iterate i.castSucc k)
      (Function.update n i (n i + k)) i d₀] with l h1 h2
    rw [h1, h2]
    simp only [Function.iterate_succ_apply', Function.update_self, Function.update_idem]
    push_cast
    rw [add_assoc]

/-- The ordered product of derivatives along a list of face coordinates. -/
@[expose] noncomputable def faceDiff (a : Fin 9 → ℕ) (L : List (Fin 8))
    (f : (Fin 9 → ℝ) → ℂ) : (Fin 9 → ℝ) → ℂ :=
  L.foldr (fun i g => (sdModelNegativePartial i.castSucc)^[a i.castSucc] g) f

theorem IsSetDJet.faceDiff {g : ℂ → (Fin 9 → ℝ) → ℂ} (hg : IsSetDJet g) (a : Fin 9 → ℕ)
    (L : List (Fin 8)) : IsSetDJet fun d => faceDiff a L (g d) := by
  induction L with
  | nil => exact hg
  | cons i L ih => exact ih.iterate i.castSucc (a i.castSucc)

private theorem eventually_faceIntegral_list {g : ℂ → (Fin 9 → ℝ) → ℂ} (hg : IsSetDJet g)
    (a : Fin 9 → ℕ) (n : Fin 8 → ℤ) (d₀ : ℂ) (L : List (Fin 8)) :
    ∀ᶠ l in atRe, faceIntegral g n d₀ l =
      faceIntegral (fun d => faceDiff a L (g d))
        (fun j => n j + (L.count j * a j.castSucc : ℕ)) d₀ l := by
  induction L with
  | nil => simp [faceDiff]
  | cons i L ih =>
    filter_upwards [ih, eventually_faceIntegral_iterate (hg.faceDiff a L)
      (fun j => n j + (L.count j * a j.castSucc : ℕ)) i (a i.castSucc) d₀] with l h1 h2
    rw [h1, h2]
    congr 1
    funext j
    by_cases h : j = i
    · subst h
      simp only [Function.update_self, List.count_cons_self]
      push_cast
      ring
    · rw [Function.update_of_ne h, List.count_cons_of_ne (Ne.symm h)]

/-- All eight face derivatives together. -/
theorem eventually_faceIntegral_raise {g : ℂ → (Fin 9 → ℝ) → ℂ} (hg : IsSetDJet g)
    (a : Fin 9 → ℕ) (n : Fin 8 → ℤ) (d₀ : ℂ) :
    ∀ᶠ l in atRe, faceIntegral g n d₀ l =
      faceIntegral (fun d => faceDiff a (List.finRange 8) (g d))
        (fun j => n j + (a j.castSucc : ℕ)) d₀ l := by
  have hc (j : Fin 8) : (List.finRange 8).count j = 1 :=
    List.count_eq_one_of_mem (List.nodup_finRange 8) (List.mem_finRange j)
  simpa only [hc, one_mul] using eventually_faceIntegral_list hg a n d₀ (List.finRange 8)

end QED.ChainProof.SetDIdent
