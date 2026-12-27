/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCoord
public import QED.DimReg.GaussShift
public import QED.ThreeLoopE.SetECtDensVal

/-!
# The density of a factor of the counterterms with one massive photon

`hasVal_padShift`: the density of a list of lifted labels of a one- or two-loop family, as in
`hasVal_padRho`, multiplied by `exp (-T a_r)` for the photon `r` and integrated over the electron
parameters, has as value the combination of the values of labels of the family in which this photon
has the squared mass `T`. For `T = 0` these are the values of the labels themselves
(`shiftVal_zero`).
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE QED.ThreeLoopE.CtVal QED.ThreeLoopE.SetECert QED.ChainProof.SetEThree

namespace QED.DimReg.GaussForm

variable {l K N : ℕ} {E : GaussForm l K} {g : Fin N ↪ Fin K} {d s : ℝ}

/-- Without a change of the mass the value is that of the label. -/
theorem shiftVal_zero (q : Fin K) (n : Fin K → ℤ) (k : Fin K → ℕ) :
    E.shiftVal g d s 0 q n k = E.val g d s n := by
  rw [shiftVal, Finset.sum_eq_single (k q)]
  · have h : shiftLab n k q (k q) = n := by simp [shiftLab]
    simp [h]
  · intro j hj hne
    have h1 := Finset.mem_range.1 hj
    have h2 : k q - j ≠ 0 := by omega
    simp [h2]
  · intro h; simp at h

theorem heavier_zero (E : GaussForm l K) (q : Fin K) : E.Heavier E q 0 :=
  ⟨fun _ => rfl, fun _ => by simp⟩

end QED.DimReg.GaussForm

namespace QED.FourLoop.SetThree.Num

/-- **The value of a density of lifted labels** of a lower family, times `exp (-τ a_r)` for the
photon `r`. -/
theorem hasVal_padShift {p q K l : ℕ} {F : FacetFamily (p + q)} {S : F.Split} (T : S.Jet K)
    {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {j : Fin K → Fin 9} {pad : (Fin K → ℝ) → Fin 9 → ℝ}
    (hp : ∀ β i, pad β (j i) = β i)
    (hu : ∀ β i t, pad (Function.update β i t) = Function.update (pad β) (j i) t)
    (hj : (List.finRange 9).filter (fun b => decide (∃ i, j i = b)) = (List.finRange K).map j)
    (hU : ∀ β, gU L (pad β) = ZPoly.eval T.U β) (hF : ∀ β, gF L e (pad β) = ZPoly.eval T.Φ β)
    {c : ℕ} (hc : 0 < c) (hfix : fixOk (p + q) p c S.U S.Φ = true)
    {ν : Fin (p + q) → ℕ} (hν : ∀ i, 1 ≤ ν i) {νK νL : List ℤ}
    (hνK : ∀ b : Fin K, T.pow (fun i => ν i) b = νK.getD b 0) {pl : List ℤ → List ℤ}
    {labels : LinComb} (hl : padOk j F.Lp νK νL pl labels = true) {d : ℝ}
    {f : (Fin (p + q) → ℝ) → ℂ}
    (hf : ∀ α, (∀ i, 0 < α i) → f α = (∏ i, (α i : ℂ) ^ (ν i - 1)) *
      gGauss L e d (pad (mellinZeroExtend T.g α)) *
        MvPolynomial.aeval (gPt L e d (pad (mellinZeroExtend T.g α)))
          (ctNum L e νL (labels.map fun t => (pl t.1, t.2)))) (h0 : 0 < d)
    {E E' : GaussForm l K} (hdom : ∀ β, β ∈ E.dom ↔ 0 < ZPoly.eval T.U β)
    (hE : ∀ β ∈ E.dom, (E.gauss d (-1) β : ℂ) = T.gauss d β) (r : Fin p) {τ : ℝ}
    (H : E.Heavier E' (T.g (Fin.castAdd q r)) τ) (hv : E'.Valued T.g d (-1)) :
    HasVal (fun a : Fin p → ℝ => (Real.exp (-(τ * a r)) : ℂ) *
        ∫ y in orth (Fin q), f (Fin.append a y))
      ((∏ i, Complex.Gamma (ν i)) * (labels.map fun t => Poly.eval (d : ℂ) t.2 *
        (sgT (pl t.1) : ℂ) * E'.shiftVal T.g d (-1) τ (T.g (Fin.castAdd q r)) (toVec K t.1)
          fun b => (νK.getD b 0 - t.1.getD b 0).toNat).sum) := by
  set r' := T.g (Fin.castAdd q r) with hr
  have hG : T.gauss d = fun β => gGauss L e d (pad β) := funext fun β => by
    rw [FacetFamily.Split.Jet.gauss, gGauss, hU, hF]
  have hord (t : List ℤ) : T.ord (toVec K t) (fun i => ν i) =
      fun b : Fin K => (νK.getD b 0 - t.getD b 0).toNat := funext fun b => by
    rw [FacetFamily.Split.Jet.ord, hνK]; rfl
  have hle {t : List ℤ × Poly} (ht : t ∈ labels) (b : Fin K) : t.1.getD b 0 ≤ νK.getD b 0 :=
    (of_decide_eq_true (List.all_eq_true.1 hl t ht)).1 b
  have hlab {t : List ℤ × Poly} (ht : t ∈ labels) :
      T.Lift (toVec K t.1) (fun i => ν i) ∧ ∀ x,
        insPow (T.ord (toVec K t.1) fun i => ν i) (T.gauss d) x =
          gInsPow (gPow νL (pl t.1)) (gGauss L e d) (pad x) := by
    obtain ⟨h1, -, -, h5, h6⟩ := of_decide_eq_true (List.all_eq_true.1 hl t ht)
    refine ⟨⟨fun i => by exact_mod_cast hν i, fun b => (h1 b).trans (hνK b).ge⟩, fun x => ?_⟩
    rw [hG]
    refine insPow_padK hp hu hj (fun i => ?_) h6 _ x
    rw [h5, FacetFamily.Split.Jet.ord, hνK]
    rfl
  have hk {t : List ℤ × Poly} (ht : t ∈ labels) (b : Fin K) :
      toVec K t.1 b + ((νK.getD b 0 - t.1.getD b 0).toNat : ℤ) = νK.getD b 0 := by
    have := hle ht b
    simp only [toVec]
    omega
  have hlift {t : List ℤ × Poly} (ht : t ∈ labels) : GaussForm.Lift T.g (toVec K t.1)
      fun b => (νK.getD b 0 - t.1.getD b 0).toNat := by
    refine ⟨fun i => ?_, fun b hb => ?_⟩
    · rw [hk ht, ← hνK, T.pow_face]
      exact_mod_cast hν i
    · rw [hk ht, ← hνK, T.pow_off _ hb]
  have hdom' {x : Fin (p + q) → ℝ} (hx : x ∈ orth (Fin (p + q))) :
      mellinZeroExtend T.g x ∈ E.dom := (hdom _).2 (T.face_mem_dom hx).1
  have hdens {t : List ℤ × Poly} (ht : t ∈ labels) {x : Fin (p + q) → ℝ}
      (hx : x ∈ orth (Fin (p + q))) : T.dens (toVec K t.1) (fun i => ν i) d x =
        E.dens T.g d (-1) (toVec K t.1) (fun b => (νK.getD b 0 - t.1.getD b 0).toNat) x := by
    have h1 := GaussForm.insPow_congr E.isOpen_dom (f := T.gauss d)
      (f' := fun y => (E.gauss d (-1) y : ℂ)) (fun y hy => (hE y hy).symm)
      (fun b => (νK.getD b 0 - t.1.getD b 0).toNat) (hdom' hx)
    rw [FacetFamily.Split.Jet.dens, GaussForm.dens, hord, h1]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2 := (hk ht (T.g i)).trans ((hνK _).symm.trans (T.pow_face _ i))
    have h3 := congrArg (Int.cast (R := ℂ)) h2
    push_cast at h3
    rw [h2, h3]
    push_cast
    rfl
  have hsum : ∀ α ∈ orth (Fin (p + q)), f α = (labels.map fun t =>
      (∏ i, Complex.Gamma (ν i)) * (Poly.eval (d : ℂ) t.2 * (sgT (pl t.1) : ℂ)) *
        T.dens (toVec K t.1) (fun i => ν i) d α).sum := fun α h => by
    have h1' : 0 < gU L (pad (mellinZeroExtend T.g α)) := by
      rw [hU]; exact (T.face_mem_dom h).1
    have h1 : gGauss L e d (pad (mellinZeroExtend T.g α)) ≠ 0 := gGauss_ne_zero d h1'
    have h2 : ∏ i, Complex.Gamma (ν i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
      Complex.Gamma_ne_zero_of_re_pos (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one (hν i))
    have h3 (i : Fin (p + q)) : (α i : ℂ) ^ ((ν i : ℤ) - 1) = (α i : ℂ) ^ (ν i - 1) := by
      rw [← zpow_natCast, Nat.cast_sub (hν i), Nat.cast_one]
    rw [hf α (mem_orth.1 h), ctNum, ← gLift_eq _ h1' sgT (gPow νL), List.map_map,
      ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply, FacetFamily.Split.Jet.dens, (hlab ht).2,
      Finset.prod_mul_distrib, Finset.prod_inv_distrib, h3, Int.cast_natCast]
    field_simp
  obtain ⟨hU', c', hc', hΦ'⟩ := S.fixed_of_fixOk hc hfix
  have h2 (M : LinComb) (hM : ∀ t ∈ M, t ∈ labels) {a : Fin p → ℝ} (ha : a ∈ orth (Fin p)) :
      IntegrableOn (fun y : Fin q → ℝ => (M.map fun t => (∏ i, Complex.Gamma (ν i)) *
        (Poly.eval (d : ℂ) t.2 * (sgT (pl t.1) : ℂ)) * T.dens (toVec K t.1) (fun i => ν i) d
          (Sum.elim a y ∘ finSumFinEquiv.symm)).sum) (orth (Fin q)) := by
    induction M with
    | nil => exact integrableOn_zero
    | cons t M ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((FacetFamily.Split.Jet.integrableOn_fixed_dens finSumFinEquiv.symm
        (hlab (hM t List.mem_cons_self)).1 h0 ha (hU' a ha) ⟨c', hc', hΦ' a ha⟩).const_mul
          _).add (ih fun u hu => hM u (List.mem_cons_of_mem _ hu))
  have h1 := HasVal.list_sum labels fun t ht =>
    (GaussForm.hasVal_shift H hv (hlift ht) fun x hx => hdom' hx).const_mul
      ((∏ i, Complex.Gamma (ν i)) * (Poly.eval (d : ℂ) t.2 * (sgT (pl t.1) : ℂ)))
  have h4 (α : Fin (p + q) → ℝ) (hα : α ∈ orth (Fin (p + q))) :
      (labels.map fun t => (∏ i, Complex.Gamma (ν i)) *
        (Poly.eval (d : ℂ) t.2 * (sgT (pl t.1) : ℂ)) *
        (expFac r' τ (mellinZeroExtend T.g α) * E.dens T.g d (-1) (toVec K t.1)
          (fun b => (νK.getD b 0 - t.1.getD b 0).toNat) α)).sum =
        (Real.exp (-(τ * α (Fin.castAdd q r))) : ℂ) * f α := by
    rw [hsum α hα, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [hdens ht hα, expFac, hr, mellinZeroExtend_apply]
    ring
  have happ (a : Fin p → ℝ) (y : Fin q → ℝ) :
      Fin.append a y = Sum.elim a y ∘ finSumFinEquiv.symm := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have h5 := (h1.congr h4).comp_equiv finSumFinEquiv.symm
  have h6 (a : Fin p → ℝ) (y : Fin q → ℝ) :
      (Sum.elim a y ∘ finSumFinEquiv.symm) (Fin.castAdd q r) = a r := by simp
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
