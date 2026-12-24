/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLabels
public import QED.ChainProof.SetEThreeCont
public import QED.ChainProof.SetEThreeIns
import QED.ChainProof.SetEThreeShift
import QED.ChainProof.SetEThreeFubBound
import QED.ChainProof.SetEThreeFubSwap

/-!
# The Schwinger form of f3c

`f3c_schwinger`: the field `schwinger` of `SetEThreeOpen` holds for f3c, with the data for which the
density is `cBare 4` (`densThree_f3c`). `familyDiagLink_f3c_of_contour`: the value of the diagrams
of f3c is `setEConst 4` times the regulated integral of `cBare 4`, from the field `contour` only:
the limits `ε → 0`, their covariance and the contour integral of the projected integrand, which
`contourForm` proves in `SetEThreeContour.lean`.
-/

@[expose] public section

open Complex MeasureTheory
open QED.WickModel (Params)
open QED.Algebra.IBPCert QED.Algebra.DiracTrace
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3c
open QED.ThreeLoopE.SetEShp (setERegulator setEConst)
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj QED.ChainProof.SetEFixed

namespace QED.ChainProof.SetEThree

/-- The momentum integral of the lifted numerator, as a sum over the labels. -/
theorem integral_numThree (f : Fin 10) (sg : List ℤ → ℂ) (kk : List ℤ → Fin 9 → ℕ) {β : Fin 9 → ℝ}
    (hβ : β ∈ gaussDom) : ∫ ℓ, MvPolynomial.eval (wickDen f ℓ) (numThree f sg kk) *
        exp (-∑ i, (β i : ℂ) * wickDen f ℓ i) =
      ((labelsThree f).map fun t =>
        Poly.eval 4 t.2 * sg t.1 * gInsPow (kk t.1) (gaussMom f) β).sum := by
  simp only [eval_numThree]
  suffices h : ∀ T : LinComb, Integrable (fun ℓ => (T.map fun t => Poly.eval 4 t.2 * sg t.1 *
      ∏ i, wickDen f ℓ i ^ kk t.1 i).sum * exp (-∑ i, (β i : ℂ) * wickDen f ℓ i)) ∧
      ∫ ℓ, (T.map fun t => Poly.eval 4 t.2 * sg t.1 * ∏ i, wickDen f ℓ i ^ kk t.1 i).sum *
        exp (-∑ i, (β i : ℂ) * wickDen f ℓ i) = (T.map fun t =>
          Poly.eval 4 t.2 * sg t.1 * gInsPow (kk t.1) (gaussMom f) β).sum from (h _).2
  intro T
  induction T with
  | nil => simp
  | cons t T ih =>
    have h1 := (integrable_insertions f (kk t.1) hβ).const_mul (Poly.eval 4 t.2 * sg t.1)
    simp only [List.map_cons, List.sum_cons, add_mul, mul_assoc] at ih h1 ⊢
    exact ⟨h1.add ih.1, by
      rw [integral_add h1 ih.1, ih.2, gInsPow_gaussMom_eq_integral f _ hβ]
      simp only [integral_const_mul]⟩

theorem massive_two : (Finset.univ.filter fun i => seTraceMassSq 2 i = 1) = {3, 4, 5, 6, 7} := by
  decide

/-- The integrand of f3c over its denominators. -/
theorem unitThree_two (lam Lam : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (hD : ∀ i, denW 2 (fun s => cx (ℓ s)) i ≠ 0) : unitThree 2 lam Lam ℓ =
      kernThree 2 nuC lam Lam (numThree 2 (fun t => (cLiftSign t : ℂ)) cLiftPow)
        (denW 2 fun s => cx (ℓ s)) := by
  have hp : ∀ c : Fin 3, dotV (cx (ℓ c)) (cx (ℓ c)) * QED.TwoLoop.Insertion.photonScalar lam Lam 0
      (ℓ c) = denW 2 (fun s => cx (ℓ s)) (c.castLE (by decide)) *
        ((denW 2 (fun s => cx (ℓ s)) (c.castLE (by decide)) + (lam : ℂ) ^ 2)⁻¹ -
          (denW 2 (fun s => cx (ℓ s)) (c.castLE (by decide)) + (Lam : ℂ) ^ 2)⁻¹) := fun c => by
    have h : ((Minkowski.dot (ℓ c) (ℓ c) : ℝ) : ℂ) = dotV (cx (ℓ c)) (cx (ℓ c)) := by
      simp [Minkowski.dot, dotV, cx]
    rw [show denW 2 (fun s => cx (ℓ s)) (c.castLE (by decide)) = dotV (cx (ℓ c)) (cx (ℓ c)) from
      den_photon 2 _ c]
    simp [QED.TwoLoop.Insertion.photonScalar, h]
  rw [kernThree, ← eval_labels_two hD, massive_two, unitThree]
  simp only [hp]
  change _ * LinComb.eval (seTraceEvalKiraLabel (denW 2 fun s => cx (ℓ s))) 4 _ = _
  generalize denW 2 (fun s => cx (ℓ s)) = D at hD ⊢
  have h3 := hD 3; have h4 := hD 4; have h5 := hD 5; have h6 := hD 6; have h7 := hD 7
  simp [Fin.prod_univ_succ, nuC]
  field_simp

/-- `kernThree` for f3c in the form of the eight parameters. -/
theorem kernThree_two (lam Lam : ℝ) (P : MvPolynomial (Fin 9) ℂ) (D : Fin 9 → ℂ) :
    kernThree 2 nuC lam Lam P D = MvPolynomial.eval D P *
      ((∏ i ∈ cPhotons, ((D i.castSucc + (lam : ℂ) ^ 2)⁻¹ - (D i.castSucc + (Lam : ℂ) ^ 2)⁻¹)) *
        ∏ i ∈ cPhotonsᶜ, (D i.castSucc ^ cNu i)⁻¹) := by
  have h : cPhotonsᶜ = ({3, 4, 5, 6, 7} : Finset (Fin 8)) := by decide
  rw [kernThree, massive_two, h, cPhotons]
  simp [Fin.prod_univ_succ, nuC, cNu]

/-- **The Schwinger form of f3c.** -/
theorem f3c_schwinger {P₀ : Params} (hm : 0 < P₀.m) :
    SchwingerForm P₀ 2 cPhotons cOrth cExtend cW (fun t => (cLiftSign t : ℂ)) cLiftPow := by
  intro mγ Λ hmγ hΛ _ β hβ R v hR hv
  set P := numThree 2 (fun t => (cLiftSign t : ℂ)) cLiftPow with hP
  have hlt : mγ / P₀.m < Λ / P₀.m := div_lt_div_of_pos_right hΛ hm
  obtain ⟨hint, hval⟩ := contourValue_kern 2 nuC hlt P hβ hv fun ℓ hD =>
    (hR ℓ hD).trans (unitThree_two _ _ ℓ hD)
  obtain ⟨C, -, hb⟩ := exists_contour_bound 2 (div_pos hmγ hm) hlt hβ
  have hcD : ∀ i, Continuous fun k => denW 2 (shiftPt I β k) i := fun i =>
    continuous_iff_continuousAt.2 fun k => (analyticAt_denW 2 i _).continuousAt.comp
      (continuous_shiftPt I β).continuousAt
  simp only [kernThree_two] at hint hval
  have hmem : ∀ i : Fin 8, i ∉ cPhotons → seTraceMassSq 2 i.castSucc = 1 := by decide
  have hmem' : ∀ i : Fin 8, i ∈ cPhotons → ∃ c : Fin 3, i.castSucc = c.castLE (by decide) := by
    decide
  have h := integral_schwinger_swap cPhotons cNu (by decide) (by decide) hm hmγ hΛ
    (N := fun k => MvPolynomial.eval (denW 2 (shiftPt I β k)) P)
    (D := fun k i => denW 2 (shiftPt I β k) i.castSucc) (C := C)
    ((MvPolynomial.continuous_eval P).comp (continuous_pi hcD)).measurable
    (fun i => (hcD _).measurable) (fun k i hi => (hb k).1 _ (hmem i hi))
    (fun k i hi s hs => by obtain ⟨c, hc⟩ := hmem' i hi; rw [hc]; exact (hb k).2 c s hs) hint
  have h1 : ∏ i, ((cNu i - 1).factorial : ℂ) = 1 := by
    simp [Fin.prod_univ_succ, cNu]
  rw [h1, one_mul] at h
  rw [hval, h]
  congr 1
  refine setIntegral_congr_fun cSharp_interior.meas_set fun α hα => ?_
  have hg : cExtend α ∈ gaussDom := cExtend_mem hα
  have hs : ∀ k, ∑ i : Fin 8, (α i : ℂ) * denW 2 (shiftPt I β k) i.castSucc =
      ∑ i, (cExtend α i : ℂ) * denW 2 (shiftPt I β k) i := fun k => by
    simp [Fin.sum_univ_succ, cExtend]
  simp only [hs, integral_shift_gauss 2 hg, hP, integral_numThree 2 _ _ hg]
  rfl

/-- **The link of f3c, from the contour part.** The value of the diagrams of f3c is
`setEConst 4 = 1/3072` times the regulated integral of `cBare 4`. The hypothesis `H` is
proved in `contourForm`. -/
theorem familyDiagLink_f3c_of_contour {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (H : ContourForm P₀ 2) {a : ℝ → ℝ → ℝ}
    (ha : ∀ mγ Λ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (a mγ Λ : ℂ) = setEConst 4 *
      ∫ α in cOrth, (setERegulator cPhotons P₀.m (mγ, Λ) α : ℂ) * cBare 4 α) :
    FamilyDiagLink P₀ 2 a :=
  familyDiagLink_of_open he hm ⟨H, f3c_schwinger hm⟩ cSharp_interior.meas_set
    (fun _ hα => cExtend_mem hα) fun mγ Λ h1 h2 h3 => (ha mγ Λ h1 h2 h3).trans (congrArg _
      (setIntegral_congr_fun cSharp_interior.meas_set fun _ hα =>
        congrArg _ (densThree_f3c hα).symm))

end QED.ChainProof.SetEThree

end
