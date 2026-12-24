/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FixedCheck
public import QED.DimReg.SchwingerJetVal
public import QED.ThreeLoopE.SetEGaussLift
public import QED.ThreeLoopE.SetEGaussRun

/-!
# The value of an unsubtracted density with three photon parameters

`hasVal_liftRho`: a density that is the parametric integrand of a list of lifted labels, integrated
over the electron parameters, has as value the combination of the values `jetVal` of the labels. All
hypotheses on the data are finite checks.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- The check of a list of labels: `n ≤ ν` in every entry, and `Σ n ≤ 8`. -/
@[expose] def labelsOk (labels : LinComb) (νL : List ℤ) : Bool := labels.all fun t =>
  (List.finRange 9).all (fun b => t.1.getD b 0 ≤ νL.getD b 0) &&
    decide (∑ b : Fin 9, t.1.getD b 0 ≤ 8)

/-- The powers of the parent lines, when these are the first `N` of the nine denominators. -/
theorem pow_castLE {N : ℕ} {F : FacetFamily N} {S : F.Split} (T : S.Jet 9) {hN : N ≤ 9}
    (hg : T.g = Fin.castLEEmb hN) {ν : Fin N → ℕ} {νL : List ℤ}
    (h : ∀ b : Fin 9, (if h : b.val < N then (ν ⟨b, h⟩ : ℤ) else 0) = νL.getD b 0) (b : Fin 9) :
    T.pow (fun i => ν i) b = νL.getD b 0 := by
  rw [← h b]
  split_ifs with hb
  · have h1 : T.g ⟨b, hb⟩ = b := by rw [hg]; rfl
    rw [← congrArg (T.pow fun i => (ν i : ℤ)) h1, T.pow_face]
  · refine T.pow_off _ ?_
    rintro ⟨i, rfl⟩
    exact hb (by rw [hg]; exact i.2)

/-- The extension by zero to the numerator lines. -/
theorem extend_castLE {N : ℕ} {F : FacetFamily N} {S : F.Split} (T : S.Jet 9) {hN : N ≤ 9}
    (hg : T.g = Fin.castLEEmb hN) (α : Fin N → ℝ) :
    mellinZeroExtend T.g α = fun b : Fin 9 => if h : b.val < N then α ⟨b, h⟩ else 0 := by
  funext b
  split_ifs with hb
  · have h1 : T.g ⟨b, hb⟩ = b := by rw [hg]; rfl
    rw [← congrArg (mellinZeroExtend T.g α) h1, mellinZeroExtend_apply]
  · refine mellinZeroExtend_off _ _ ?_
    rintro ⟨i, rfl⟩
    exact hb (by rw [hg]; exact i.2)

/-- **The value of a density of lifted labels**, after the integration over the electron
parameters. -/
theorem hasVal_liftRho {q : ℕ} {F : FacetFamily (3 + q)} {S : F.Split} (T : S.Jet 9)
    (hLp : F.Lp = 4) {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}
    (hU : ∀ β, gU L β = ZPoly.eval T.U β) (hF : ∀ β, gF L e β = ZPoly.eval T.Φ β)
    {c : ℕ} (hc : 0 < c) (hfix : fixOk (3 + q) 3 c S.U S.Φ = true)
    {ν : Fin (3 + q) → ℕ} (hν : ∀ i, 1 ≤ ν i) {νL : List ℤ}
    (hνL : ∀ b : Fin 9, T.pow (fun i => ν i) b = νL.getD b 0)
    {labels : LinComb} (hl : labelsOk labels νL = true) (sg : List ℤ → ℤ)
    {f : (Fin (3 + q) → ℝ) → ℂ} {d : ℝ}
    (hf : ∀ α, (∀ i, 0 < α i) → f α = (∏ i, (α i : ℂ) ^ (ν i - 1)) *
      gGauss L e d (mellinZeroExtend T.g α) * (labels.map fun t => Poly.eval (d : ℂ) t.2 *
        (sg t.1 : ℂ) * (gInsPow (gPow νL t.1) (gGauss L e d) (mellinZeroExtend T.g α) /
          gGauss L e d (mellinZeroExtend T.g α))).sum) (hd : Irr d) (h4 : 4 < d) :
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin q), f (Fin.append a y))
      ((∏ i, Complex.Gamma (ν i)) * (labels.map fun t => Poly.eval (d : ℂ) t.2 * (sg t.1 : ℂ) *
        T.jet.jetVal (toVec 9 t.1) d).sum) := by
  have h0 : 0 < d := by linarith
  have hG : T.gauss d = gGauss L e d := funext fun β => by
    rw [FacetFamily.Split.Jet.gauss, gGauss, hU, hF]
  have hord (t : List ℤ) : T.ord (toVec 9 t) (fun i => ν i) = gPow νL t := funext fun b => by
    rw [FacetFamily.Split.Jet.ord, hνL]; rfl
  have hlab {t : List ℤ × Poly} (ht : t ∈ labels) :
      T.Lift (toVec 9 t.1) (fun i => ν i) ∧ 0 < T.s (toVec 9 t.1) d := by
    have h := List.all_eq_true.1 hl t ht
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at h
    refine ⟨⟨fun i => by exact_mod_cast hν i, fun b => (h.1 b).trans (hνL b).ge⟩, ?_⟩
    have h1 : ((∑ b, toVec 9 t.1 b : ℤ) : ℝ) ≤ 8 := by exact_mod_cast h.2
    rw [FacetFamily.Split.Jet.s, hLp]
    push_cast at h1 ⊢
    linarith
  have hsum : ∀ α : Fin (3 + q) → ℝ, (∀ i, 0 < α i) → f α = (labels.map fun t =>
      (∏ i, Complex.Gamma (ν i)) * (Poly.eval (d : ℂ) t.2 * (sg t.1 : ℂ)) *
        T.dens (toVec 9 t.1) (fun i => ν i) d α).sum := fun α h => by
    have h1 : gGauss L e d (mellinZeroExtend T.g α) ≠ 0 := gGauss_ne_zero d
      (by rw [hU]; exact (T.face_mem_dom (mem_orth.2 h)).1)
    have h2 : ∏ i, Complex.Gamma (ν i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
      Complex.Gamma_ne_zero_of_re_pos (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one (hν i))
    have h3 (i : Fin (3 + q)) : (α i : ℂ) ^ ((ν i : ℤ) - 1) = (α i : ℂ) ^ (ν i - 1) := by
      rw [← zpow_natCast, Nat.cast_sub (hν i), Nat.cast_one]
    rw [hf α h, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [FacetFamily.Split.Jet.dens, hord, hG, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, h3, Int.cast_natCast]
    field_simp
    rfl
  obtain ⟨hU', c', hc', hΦ'⟩ := S.fixed_of_fixOk hc hfix
  have h1 := HasVal.list_sum labels fun t ht =>
    (FacetFamily.Split.Jet.hasVal_dens (hlab ht).1 hd h0 (hlab ht).2).const_mul
      ((∏ i, Complex.Gamma (ν i)) * (Poly.eval (d : ℂ) t.2 * (sg t.1 : ℂ)))
  have h2 (M : LinComb) (hM : ∀ t ∈ M, t ∈ labels) {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
      IntegrableOn (fun y : Fin q → ℝ => (M.map fun t => (∏ i, Complex.Gamma (ν i)) *
        (Poly.eval (d : ℂ) t.2 * (sg t.1 : ℂ)) * T.dens (toVec 9 t.1) (fun i => ν i) d
          (Sum.elim a y ∘ finSumFinEquiv.symm)).sum) (orth (Fin q)) := by
    induction M with
    | nil => exact integrableOn_zero
    | cons t M ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((FacetFamily.Split.Jet.integrableOn_fixed_dens finSumFinEquiv.symm
        (hlab (hM t List.mem_cons_self)).1 h0 ha (hU' a ha) ⟨c', hc', hΦ' a ha⟩).const_mul
          _).add (ih fun u hu => hM u (List.mem_cons_of_mem _ hu))
  have h3 := (h1.comp_equiv finSumFinEquiv.symm).proj fun a ha => h2 labels (fun _ h => h) ha
  have happ (a : Fin 3 → ℝ) (y : Fin q → ℝ) :
      Fin.append a y = Sum.elim a y ∘ finSumFinEquiv.symm := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [← List.sum_map_mul_left]
  simp only [← mul_assoc] at h3 ⊢
  refine h3.congr fun a ha => setIntegral_congr_fun measurableSet_orth fun y hy => ?_
  simp only [happ, mul_assoc,
    hsum _ (mem_orth.1 (FacetFamily.Split.elim_mem finSumFinEquiv.symm ha hy))]

end QED.ThreeLoopE
