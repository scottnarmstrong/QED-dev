/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FixedCheck
public import QED.DimReg.SchwingerJetVal
public import QED.ThreeLoopE.SetEF3hJet9
public import QED.ThreeLoopE.SetEF3hSharpLift

/-!
# The value of the unsubtracted density of `f3h`

`f3h_gU`, `f3h_gF`: the generated polynomials of `f3hSplit9` are the Symanzik polynomials of the
nine denominators of `f3h`. `hasVal_fhRho`: the density `fhBare`, integrated over the three electron
parameters, has as value the combination of the values `jetVal` at the labels `fhLabels`.
-/

public section

open QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEF3h QED.Algebra.IBPCert QED.DimReg.F3cJet
open MeasureTheory QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

theorem f3h_gU (β : Fin 9 → ℝ) : gU fhLine β = ZPoly.eval f3hU9 β := by
  simp [gU, gMat, fhLine, Matrix.det_fin_three, Fin.sum_univ_succ, f3hU9, mono, Fin.prod_univ_succ]
  ring

theorem f3h_gF (β : Fin 9 → ℝ) : gF fhLine fhExt β = ZPoly.eval f3hΦ9 β := by
  simp [gF, gVec, gMat, fhLine, fhExt, Matrix.adjugate_fin_three, Fin.sum_univ_succ, f3hΦ9, mono,
    Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

theorem f3h_fixOk : fixOk 6 3 2 f3hSplit.U f3hSplit.Φ = true := by decide +kernel

/-- The powers `fhNu` as integers. -/
@[expose] def fhNuZ : Fin 6 → ℤ := fun i => fhNu i

/-- Every label is at most the powers to which it is lifted, and its sum is at most 8. -/
private theorem fhLabels_ok : (fhLabels.all fun t => (List.finRange 9).all (fun b =>
    t.1.getD b 0 ≤ fhNuL.getD b 0) && decide (∑ b : Fin 9, t.1.getD b 0 ≤ 8)) = true := by
  decide +kernel

private theorem pow_fhNu (b : Fin 9) : f3hSplit9.pow fhNuZ b = fhNuL.getD b 0 := by
  by_cases hb : ∃ i : Fin 6, f3hSplit9.g i = b
  · obtain ⟨i, rfl⟩ := hb
    rw [f3hSplit9.pow_face]
    revert i
    decide
  · rw [f3hSplit9.pow_off _ (by simpa using hb)]
    revert b
    decide

private theorem fhPad_eq (α : Fin 6 → ℝ) : mellinZeroExtend f3hSplit9.g α = fhPad α := by
  funext b
  by_cases hb : ∃ i : Fin 6, f3hSplit9.g i = b
  · obtain ⟨i, rfl⟩ := hb
    rw [mellinZeroExtend_apply]
    fin_cases i <;> rfl
  · rw [mellinZeroExtend_off _ _ (by simpa using hb)]
    have : ∀ b : Fin 9, (¬∃ i : Fin 6, f3hSplit9.g i = b) → b = 6 ∨ b = 7 ∨ b = 8 := by decide
    rcases this b hb with rfl | rfl | rfl <;> rfl

private theorem gauss_eq (d : ℝ) : f3hSplit9.gauss d = gGauss fhLine fhExt d := by
  funext β
  rw [FacetFamily.Split.Jet.gauss, gGauss, f3h_gU, f3h_gF]
  rfl

/-- The unsubtracted density as a combination of the densities of the labels. -/
theorem fhBare_eq_dens (d : ℝ) {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) : fhBare d α =
    (fhLabels.map fun t => 6 * (Poly.eval (d : ℂ) t.2 * (fhLiftSign t.1 : ℂ)) *
      f3hSplit9.dens (toVec 9 t.1) fhNuZ d α).sum := by
  have h0 := gGauss_ne_zero (L := fhLine) (e := fhExt) d (gU_fh_pos h)
  have hΓ : ∏ i, (Complex.Gamma (fhNuZ i))⁻¹ = (6 : ℂ)⁻¹ := by
    simp [Fin.prod_univ_succ, fhNuZ, fhNu, Nat.factorial]
  rw [fhBare_eq d h, fhLiftNum, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  have h1 : f3hSplit9.ord (toVec 9 t.1) fhNuZ = gPow fhNuL t.1 := funext fun b => by
    rw [FacetFamily.Split.Jet.ord, pow_fhNu]
    rfl
  have h2 : f3hSplit9.dens (toVec 9 t.1) fhNuZ d α = (∏ i, (α i : ℂ) ^ (fhNu i - 1)) * 6⁻¹ *
      gInsPow (gPow fhNuL t.1) (gGauss fhLine fhExt d) (fhPad α) := by
    rw [FacetFamily.Split.Jet.dens, h1, gauss_eq, fhPad_eq, Finset.prod_mul_distrib, hΓ]
    congr 2
  rw [h2]
  field_simp

private theorem fhLabels_lift {t : List ℤ × Poly} (ht : t ∈ fhLabels) :
    f3hSplit9.Lift (toVec 9 t.1) fhNuZ ∧ ∑ b, toVec 9 t.1 b ≤ 8 := by
  have h := List.all_eq_true.1 fhLabels_ok t ht
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  exact ⟨⟨by decide, fun b => (h.1 b).trans (pow_fhNu b).ge⟩, h.2⟩

private theorem append_eq {m n : ℕ} (a : Fin m → ℝ) (y : Fin n → ℝ) :
    Fin.append a y = Sum.elim a y ∘ finSumFinEquiv.symm := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- **The value of the unsubtracted density of `f3h`**, after the integration over the electron
parameters: the combination of the values at the labels of the certificate and of the completion.
Here `6 = Γ(4) Γ(2) Γ(2)`. -/
theorem hasVal_fhRho {d : ℝ} (hd : Irr d) (h4 : 4 < d) :
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 3), fhBare d (Fin.append a y))
      (6 * (fhLabels.map fun t => Poly.eval (d : ℂ) t.2 * (fhLiftSign t.1 : ℂ) *
        f3hSplit9.jet.jetVal (toVec 9 t.1) d).sum) := by
  have h0 : 0 < d := by linarith
  obtain ⟨hU, c, hc, hΦ⟩ := f3hSplit.fixed_of_fixOk (p := 3) (q := 3) two_pos f3h_fixOk
  have hs {t : List ℤ × Poly} (ht : t ∈ fhLabels) : 0 < f3hSplit9.s (toVec 9 t.1) d := by
    have h1 : ((∑ b, toVec 9 t.1 b : ℤ) : ℝ) ≤ 8 := by exact_mod_cast (fhLabels_lift ht).2
    have h2 : (f3hFacet.Lp : ℝ) = 4 := by norm_num [f3hFacet]
    rw [FacetFamily.Split.Jet.s, h2]
    push_cast at h1
    linarith
  have h1 := HasVal.list_sum fhLabels fun t ht =>
    (FacetFamily.Split.Jet.hasVal_dens (fhLabels_lift ht).1 hd h0 (hs ht)).const_mul
      (6 * (Poly.eval (d : ℂ) t.2 * (fhLiftSign t.1 : ℂ)))
  have h2 (L : List (List ℤ × Poly)) (hL : ∀ t ∈ L, t ∈ fhLabels) {a : Fin 3 → ℝ}
      (ha : a ∈ orth (Fin 3)) : IntegrableOn (fun y => (L.map fun t =>
        6 * (Poly.eval (d : ℂ) t.2 * (fhLiftSign t.1 : ℂ)) * f3hSplit9.dens (toVec 9 t.1) fhNuZ d
          (Sum.elim a y ∘ (finSumFinEquiv (m := 3) (n := 3)).symm)).sum) (orth (Fin 3)) := by
    induction L with
    | nil => exact integrableOn_zero
    | cons t L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((FacetFamily.Split.Jet.integrableOn_fixed_dens finSumFinEquiv.symm
        (fhLabels_lift (hL t List.mem_cons_self)).1 h0 ha (hU a ha) ⟨c, hc, hΦ a ha⟩).const_mul
          _).add (ih fun u hu => hL u (List.mem_cons_of_mem _ hu))
  have h3 := (h1.comp_equiv (finSumFinEquiv (m := 3) (n := 3)).symm).proj fun a ha =>
    h2 fhLabels (fun _ h => h) ha
  rw [← List.sum_map_mul_left]
  simp only [← mul_assoc] at h3 ⊢
  refine h3.congr fun a ha => setIntegral_congr_fun measurableSet_orth fun y hy => ?_
  simp only [append_eq, mul_assoc,
    fhBare_eq_dens d (mem_orth.1 (FacetFamily.Split.elim_mem finSumFinEquiv.symm ha hy))]

end QED.ThreeLoopE
