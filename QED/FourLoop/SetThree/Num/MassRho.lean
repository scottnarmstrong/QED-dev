/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussShift
public import QED.DimReg.GaussCoord
public import QED.ThreeLoopE.SetEBareVal

/-!
# The density of a three-loop family with one massive photon

The nine denominators of a three-loop family are `Dᵢ = ℓᵢ² - 2 eᵢ ℓᵢ·p` at `p² = -1`.

* `lineForm L e`: the quadratic form of these denominators, with the constants `eᵢ²`;
* `massForm L e p T`: the same with the squared mass `T` in the variable `p`;
* `hasVal_massRho`: a density that is the parametric integrand of a list of lifted labels,
  integrated over the electron parameters and multiplied by `exp (-T a_p)` for the photon `p`, has
  as value the combination of the values of labels with this massive photon. The hypotheses are
  those of `hasVal_liftRho` and the existence of the values with the massive photon.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE Matrix

namespace QED.FourLoop.SetThree.Num

/-- The momentum of a denominator: the loop momenta, and the external momentum last. -/
@[expose] def lineVec (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (h : Fin 9) : Fin 4 → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun a => (L h a : ℝ)) (e h)

/-- **The quadratic form of the nine denominators**, for an external momentum with the square
`-1`. -/
@[expose] def lineForm (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) : GaussForm 3 9 where
  B h := vecMulVec (lineVec L e h) (lineVec L e h)
  m h := (e h : ℝ) ^ 2

/-- **The quadratic form with a massive photon**: the squared mass of the variable `p` is `T`. -/
@[expose] def massForm (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (p : Fin 9) (T : ℝ) :
    GaussForm 3 9 where
  B := (lineForm L e).B
  m h := (e h : ℝ) ^ 2 + if h = p then T else 0

theorem heavier_massForm (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (p : Fin 9) (T : ℝ) :
    (lineForm L e).Heavier (massForm L e p T) p T := ⟨fun _ => rfl, fun _ => rfl⟩

variable {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}

theorem loopBlock_lineForm (β : Fin 9 → ℝ) : loopBlock ((lineForm L e).Q β) = gMat L β := by
  ext a b
  simp [loopBlock, GaussForm.Q, lineForm, lineVec, gMat, Matrix.sum_apply, vecMulVec_apply,
    Fin.snoc_castSucc]

theorem schur_lineForm (β : Fin 9 → ℝ) :
    schur ((lineForm L e).Q β) = ∑ h, β h * (e h : ℝ) ^ 2 - gF L e β / gU L β := by
  have h1 : (fun i : Fin 3 => (lineForm L e).Q β i.castSucc (Fin.last 3)) = gVec L e β := by
    funext a
    simp only [GaussForm.Q, lineForm, lineVec, gVec, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (lineForm L e).Q β (Fin.last 3) (Fin.last 3) = ∑ h, β h * (e h : ℝ) ^ 2 := by
    simp only [GaussForm.Q, lineForm, lineVec, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, Fin.snoc_last, smul_eq_mul, pow_two]
  rw [schur, h1, h2, loopBlock_lineForm, Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec,
    dotProduct_smul, gF, gU, smul_eq_mul, div_eq_inv_mul]

/-- The function `gauss` of the denominators is the Gaussian integral of set (e). -/
theorem gauss_lineForm (d : ℝ) {β : Fin 9 → ℝ} (h : 0 < gU L β) :
    ((lineForm L e).gauss d (-1) β : ℂ) = gGauss L e d β := by
  have h1 : (loopBlock ((lineForm L e).Q β)).det = gU L β := by rw [loopBlock_lineForm, gU]
  have h2 : ∑ h, β h * (lineForm L e).m h = ∑ h, β h * (e h : ℝ) ^ 2 := rfl
  rw [GaussForm.gauss, h1, h2, schur_lineForm, gGauss, Complex.ofReal_mul,
    Complex.ofReal_cpow h.le]
  congr 2
  · push_cast; rfl
  · congr 1; ring

/-- **The value of a density of lifted labels with one massive photon**, after the integration over
the electron parameters. The photons are the first three lines, and `p` is the massive one. -/
theorem hasVal_massRho {q : ℕ} {F : FacetFamily (3 + q)} {S : F.Split} (J : S.Jet 9)
    (hU : ∀ β, gU L β = ZPoly.eval J.U β) (hF : ∀ β, gF L e β = ZPoly.eval J.Φ β)
    {c : ℕ} (hc : 0 < c) (hfix : fixOk (3 + q) 3 c S.U S.Φ = true)
    {ν : Fin (3 + q) → ℕ} (hν : ∀ i, 1 ≤ ν i) {νL : List ℤ}
    (hνL : ∀ b : Fin 9, J.pow (fun i => ν i) b = νL.getD b 0)
    {labels : LinComb} (hl : labelsOk labels νL = true) (sg : List ℤ → ℤ)
    {f : (Fin (3 + q) → ℝ) → ℂ} {d : ℝ}
    (hf : ∀ α, (∀ i, 0 < α i) → f α = (∏ i, (α i : ℂ) ^ (ν i - 1)) *
      gGauss L e d (mellinZeroExtend J.g α) * (labels.map fun t => Poly.eval (d : ℂ) t.2 *
        (sg t.1 : ℂ) * (gInsPow (gPow νL t.1) (gGauss L e d) (mellinZeroExtend J.g α) /
          gGauss L e d (mellinZeroExtend J.g α))).sum) (h0 : 0 < d) (p : Fin 3) {T : ℝ}
    (hv : (massForm L e (J.g (Fin.castAdd q p)) T).Valued J.g d (-1)) :
    HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a p)) : ℂ) *
        ∫ y in orth (Fin q), f (Fin.append a y))
      ((∏ i, Complex.Gamma (ν i)) * (labels.map fun t => Poly.eval (d : ℂ) t.2 * (sg t.1 : ℂ) *
        (massForm L e (J.g (Fin.castAdd q p)) T).shiftVal J.g d (-1) T (J.g (Fin.castAdd q p))
          (toVec 9 t.1) (gPow νL t.1)).sum) := by
  set r := J.g (Fin.castAdd q p) with hr
  have hG : J.gauss d = gGauss L e d := funext fun β => by
    rw [FacetFamily.Split.Jet.gauss, gGauss, hU, hF]
  have hord (t : List ℤ) : J.ord (toVec 9 t) (fun i => ν i) = gPow νL t := funext fun b => by
    rw [FacetFamily.Split.Jet.ord, hνL]; rfl
  have hle {t : List ℤ × Poly} (ht : t ∈ labels) (b : Fin 9) : toVec 9 t.1 b ≤ νL.getD b 0 := by
    have h := List.all_eq_true.1 hl t ht
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at h
    exact h.1 b
  have hlab {t : List ℤ × Poly} (ht : t ∈ labels) : J.Lift (toVec 9 t.1) (fun i => ν i) :=
    ⟨fun i => by exact_mod_cast hν i, fun b => (hle ht b).trans (hνL b).ge⟩
  have hk {t : List ℤ × Poly} (ht : t ∈ labels) (b : Fin 9) :
      toVec 9 t.1 b + gPow νL t.1 b = νL.getD b 0 := by
    have := hle ht b
    simp only [gPow, toVec] at this ⊢
    omega
  have hlift {t : List ℤ × Poly} (ht : t ∈ labels) :
      GaussForm.Lift J.g (toVec 9 t.1) (gPow νL t.1) := by
    refine ⟨fun i => ?_, fun b hb => ?_⟩
    · rw [hk ht, ← hνL, J.pow_face]
      exact_mod_cast hν i
    · rw [hk ht, ← hνL, J.pow_off _ hb]
  have hdom {x : Fin (3 + q) → ℝ} (hx : x ∈ orth (Fin (3 + q))) :
      0 < gU L (mellinZeroExtend J.g x) := by rw [hU]; exact (J.face_mem_dom hx).1
  have hdom' {β : Fin 9 → ℝ} : β ∈ (lineForm L e).dom ↔ 0 < gU L β := by
    rw [GaussForm.dom, Set.mem_ofPred_eq, loopBlock_lineForm, gU]
  -- the densities of the labels, in the two descriptions
  have hdens {t : List ℤ × Poly} (ht : t ∈ labels) {x : Fin (3 + q) → ℝ}
      (hx : x ∈ orth (Fin (3 + q))) : J.dens (toVec 9 t.1) (fun i => ν i) d x =
        (lineForm L e).dens J.g d (-1) (toVec 9 t.1) (gPow νL t.1) x := by
    have h1 := GaussForm.insPow_congr (lineForm L e).isOpen_dom (f := gGauss L e d)
      (f' := fun y => ((lineForm L e).gauss d (-1) y : ℂ))
      (fun y hy => (gauss_lineForm d (hdom'.1 hy)).symm) (gPow νL t.1) (hdom'.2 (hdom hx))
    rw [FacetFamily.Split.Jet.dens, GaussForm.dens, hord, hG, h1]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2 : (toVec 9 t.1 (J.g i) : ℤ) + (gPow νL t.1 (J.g i) : ℤ) = ν i := by
      rw [hk ht, ← hνL, J.pow_face]
    have h3 : (toVec 9 t.1 (J.g i) : ℂ) + (gPow νL t.1 (J.g i) : ℂ) = ((ν i : ℤ) : ℂ) := by
      exact_mod_cast congrArg (Int.cast (R := ℂ)) h2
    rw [h2, h3]
  have hsum : ∀ α ∈ orth (Fin (3 + q)), f α = (labels.map fun t =>
      (∏ i, Complex.Gamma (ν i)) * (Poly.eval (d : ℂ) t.2 * (sg t.1 : ℂ)) *
        J.dens (toVec 9 t.1) (fun i => ν i) d α).sum := fun α h => by
    have h1 : gGauss L e d (mellinZeroExtend J.g α) ≠ 0 := gGauss_ne_zero d (hdom h)
    have h2 : ∏ i, Complex.Gamma (ν i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
      Complex.Gamma_ne_zero_of_re_pos (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one (hν i))
    have h3 (i : Fin (3 + q)) : (α i : ℂ) ^ ((ν i : ℤ) - 1) = (α i : ℂ) ^ (ν i - 1) := by
      rw [← zpow_natCast, Nat.cast_sub (hν i), Nat.cast_one]
    rw [hf α (mem_orth.1 h), ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [FacetFamily.Split.Jet.dens, hord, hG, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, h3, Int.cast_natCast]
    field_simp
    rfl
  -- the integral over the electron parameters
  obtain ⟨hU', c', hc', hΦ'⟩ := S.fixed_of_fixOk hc hfix
  have h2 (M : LinComb) (hM : ∀ t ∈ M, t ∈ labels) {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
      IntegrableOn (fun y : Fin q → ℝ => (M.map fun t => (∏ i, Complex.Gamma (ν i)) *
        (Poly.eval (d : ℂ) t.2 * (sg t.1 : ℂ)) * J.dens (toVec 9 t.1) (fun i => ν i) d
          (Sum.elim a y ∘ finSumFinEquiv.symm)).sum) (orth (Fin q)) := by
    induction M with
    | nil => exact integrableOn_zero
    | cons t M ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((FacetFamily.Split.Jet.integrableOn_fixed_dens finSumFinEquiv.symm
        (hlab (hM t List.mem_cons_self)) h0 ha (hU' a ha) ⟨c', hc', hΦ' a ha⟩).const_mul
          _).add (ih fun u hu => hM u (List.mem_cons_of_mem _ hu))
  have h1 := HasVal.list_sum labels fun t ht =>
    (GaussForm.hasVal_shift (heavier_massForm L e r T) hv (hlift ht)
      fun x hx => hdom'.2 (hdom hx)).const_mul
        ((∏ i, Complex.Gamma (ν i)) * (Poly.eval (d : ℂ) t.2 * (sg t.1 : ℂ)))
  have h4 (α : Fin (3 + q) → ℝ) (hα : α ∈ orth (Fin (3 + q))) :
      (labels.map fun t => (∏ i, Complex.Gamma (ν i)) * (Poly.eval (d : ℂ) t.2 * (sg t.1 : ℂ)) *
        (expFac r T (mellinZeroExtend J.g α) *
          (lineForm L e).dens J.g d (-1) (toVec 9 t.1) (gPow νL t.1) α)).sum =
        (Real.exp (-(T * α (Fin.castAdd q p))) : ℂ) * f α := by
    rw [hsum α hα, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [hdens ht hα, expFac, hr, mellinZeroExtend_apply]
    ring
  have happ (a : Fin 3 → ℝ) (y : Fin q → ℝ) :
      Fin.append a y = Sum.elim a y ∘ finSumFinEquiv.symm := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have h5 := (h1.congr h4).comp_equiv finSumFinEquiv.symm
  have h6 (a : Fin 3 → ℝ) (y : Fin q → ℝ) :
      (Sum.elim a y ∘ finSumFinEquiv.symm) (Fin.castAdd q p) = a p := by simp
  have h7 := h5.proj fun a ha => by
    simp only [h6]
    refine Integrable.const_mul ((h2 labels (fun _ h => h) ha).congr_fun (fun y hy => ?_)
      measurableSet_orth) _
    exact (hsum _ (FacetFamily.Split.elim_mem finSumFinEquiv.symm ha hy)).symm
  rw [← List.sum_map_mul_left]
  simp only [h6, integral_const_mul, ← happ] at h7
  simpa only [← mul_assoc] using h7

end QED.FourLoop.SetThree.Num

end
