/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomHolo
public import QED.ChainProof.SetDDomLines
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Parametric derivatives of the reduced kernel

`domPhi H d₀ P z` is the value at `z` of the polynomial `P` in the two-loop scalar products and
the coefficients `u, B₅, B₇, B₈, H, d₀`, after integration of the closed loop. The negative
derivative along a line changes `P` by the word of that line, so an ordered product of
derivatives of the kernel is the value of the word applied to `1`.
-/

public section

open Complex MvPolynomial

namespace QED.ChainProof.SetDModel

/-- The exponent of the two-loop kernel. -/
@[expose] noncomputable def domEnergy (q : DomVec) : ℂ :=
  (q 3 ^ 2 * q 1 - q 3 * q 4 * q 2 + q 4 ^ 2 * q 0) / (4 * domDet q)

open Classical in
/-- The two-loop kernel, extended by zero. -/
@[expose] noncomputable def domTwo (H : ℂ) : DomHolo :=
  ⟨fun q => if q ∈ domRegion then domDet q ^ (-H) * exp (-domEnergy q) else 0, by
    change AnalyticOnNhd ℂ _ domRegion ∧ ∀ q ∉ domRegion, _
    refine ⟨fun q hq => ?_, fun q hq => by simp [hq]⟩
    have hp (h : Fin 5) : AnalyticAt ℂ (fun r : DomVec => r h) q :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) h).analyticAt q
    have hd : AnalyticAt ℂ domDet q := ((hp 0).mul (hp 1)).sub
      (((hp 2).pow 2).div analyticAt_const (by norm_num))
    have h0 : domDet q ≠ 0 := slitPlane_ne_zero hq
    have hE : AnalyticAt ℂ domEnergy q :=
      ((((hp 3).pow 2).mul (hp 1)).sub (((hp 3).mul (hp 4)).mul (hp 2))
        |>.add (((hp 4).pow 2).mul (hp 0))).div (analyticAt_const.mul hd)
        (mul_ne_zero (by norm_num) h0)
    have hc : AnalyticAt ℂ (fun r => domDet r ^ (-H) * exp (-domEnergy r)) q :=
      (hd.cpow (g := fun _ => -H) analyticAt_const hq).mul
        (AnalyticAt.cexp (f := fun r => -domEnergy r) hE.neg)
    refine hc.congr ?_
    filter_upwards [isOpen_domRegion.mem_nhds hq] with r hr
    simp [hr]⟩

theorem domTwo_apply (H : ℂ) {q : DomVec} (hq : q ∈ domRegion) :
    (domTwo H).1 q = domDet q ^ (-H) * exp (-domEnergy q) := by simp [domTwo, hq]

/-- The complex point of the quadratic form. -/
@[expose] noncomputable def domPoint (z : Fin 9 → ℝ) : DomVec := fun h => (domQuad z h : ℂ)

/-- The value of a polynomial in the reduced variables. -/
@[expose] noncomputable def domPhi (H d₀ : ℂ) (P : DomRing) (z : Fin 9 → ℝ) : ℂ :=
  (domSigma z : ℂ) ^ (-H) * exp (-(domConst z : ℂ)) *
    (domAct (domCoef (domCoord z) H d₀) P (domTwo H)).1 (domPoint z)

/-- The parameters with positive closed-loop and two-loop determinants. -/
@[expose] def domOpen : Set (Fin 9 → ℝ) :=
  {z | 0 < domSigma z ∧ 0 < domQuad z 0 * domQuad z 1 - domQuad z 2 ^ 2 / 4}

theorem domDet_point (z : Fin 9 → ℝ) :
    domDet (domPoint z) = ((domQuad z 0 * domQuad z 1 - domQuad z 2 ^ 2 / 4 : ℝ) : ℂ) := by
  simp [domDet, domPoint]

theorem domPoint_mem {z : Fin 9 → ℝ} (hz : z ∈ domOpen) : domPoint z ∈ domRegion := by
  change domDet (domPoint z) ∈ slitPlane
  rw [domDet_point]
  exact ofReal_mem_slitPlane.mpr hz.2

theorem isOpen_domOpen : IsOpen domOpen := by
  have hσ : Continuous domSigma := by unfold domSigma; fun_prop
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hd : ContinuousAt (fun z => domQuad z 0 * domQuad z 1 - domQuad z 2 ^ 2 / 4) z := by
    have h0 := hz.1.ne'
    have hs := hσ.continuousAt (x := z)
    simp only [domQuad, Matrix.cons_val]
    fun_prop (disch := assumption)
  filter_upwards [hσ.continuousAt.eventually (lt_mem_nhds hz.1),
    hd.eventually (lt_mem_nhds hz.2)] with w h1 h2
  exact ⟨h1, h2⟩

noncomputable local instance : CommRing DomAlg :=
  { Algebra.semiringToRing ℂ with mul_comm := fun a b => mul_comm' a b }

/-- The partial derivatives in the commutative algebra. -/
private noncomputable def dual (h : Fin 5) : DomAlg :=
  ⟨domPartial h, Algebra.subset_adjoin ⟨h, rfl⟩⟩

private theorem act_eq (c : Fin 6 → ℂ) (P : DomRing) : domAct c P = (domEval dual c P).1 := rfl

/-- The value at a point. -/
private noncomputable def value (f : DomHolo) (q : DomVec) : DomAlg →ₗ[ℂ] ℂ where
  toFun a := (a.1 f).1 q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem value_scalar (f : DomHolo) (q : DomVec) (a : ℂ) (x : DomAlg) :
    value f q (algebraMap ℂ DomAlg a * x) = a * value f q x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem base_deriv {q : ℝ → DomVec} {q' : Fin 5 → ℂ} {t : ℝ}
    (hq : ∀ h, HasDerivAt (fun s => q s h) (q' h) t) (hr : q t ∈ domRegion) (f : DomHolo) :
    HasDerivAt (fun s => value f (q s) 1)
      (-value f (q t) (∑ h, algebraMap ℂ DomAlg (q' h) * dual h)) t := by
  have h1 : HasDerivAt q q' t := hasDerivAt_pi.mpr hq
  have h2 := (domHolo_analytic f _ hr).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have h3 := h2.comp_hasDerivAt t h1
  refine h3.congr_deriv ?_
  rw [map_sum, ← Finset.sum_neg_distrib]
  have h4 : q' = ∑ h, q' h • (Pi.single h 1 : DomVec) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℂ f.1 (q t) q' = _
  conv_lhs => rw [h4]
  rw [map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [value_scalar, map_smul, smul_eq_mul, ← mul_neg]
  congr 1
  change _ = -(domPartial h f).1 (q t)
  rw [domPartial_apply h f hr, neg_neg]

private theorem coef_deriv (z : Fin 9 → ℝ) (hσ : domSigma z ≠ 0) (i : Fin 9) (H d₀ : ℂ)
    (k : Fin 6) :
    HasDerivAt (fun t => domCoef (domCoord (Function.update z i t)) H d₀ k)
      (-domCoef (domCoordSlope i (domCoord z 0) (domCoord z 1) (domCoord z 2) (domCoord z 3))
        0 0 k) (z i) := by
  have h (j : Fin 4) := (domCoord_hasDerivAt z hσ i j).ofReal_comp
  simp only [ofReal_neg] at h
  fin_cases k
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact (hasDerivAt_const (z i) H).congr_deriv neg_zero.symm
  · exact (hasDerivAt_const (z i) d₀).congr_deriv neg_zero.symm

private theorem prefactor_deriv (z : Fin 9 → ℝ) (hσ : 0 < domSigma z) (i : Fin 9) (H : ℂ) :
    HasDerivAt (fun t => (domSigma (Function.update z i t) : ℂ) ^ (-H) *
        exp (-(domConst (Function.update z i t) : ℂ)))
      (-((domSigma z : ℂ) ^ (-H) * exp (-(domConst z : ℂ)) *
        ((domConstSlope i (domCoord z 3) : ℝ) + domSigmaSlope i * (H * domCoord z 0)))) (z i) := by
  have h0 : (domSigma z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ.ne'
  have h1 := (domSigma_hasDerivAt z i).ofReal_comp
  have h2 := (domConst_hasDerivAt z hσ.ne' i).ofReal_comp
  have hs : (domSigma (Function.update z i (z i)) : ℂ) ∈ slitPlane := by
    rw [Function.update_eq_self]; exact ofReal_mem_slitPlane.mpr hσ
  have h3 : HasDerivAt (fun t => (domSigma (Function.update z i t) : ℂ) ^ (-H))
      (-H * (domSigma (Function.update z i (z i)) : ℂ) ^ (-H - 1) * domSigmaSlope i) (z i) :=
    HasDerivAt.comp (h₂ := fun w : ℂ => w ^ (-H)) (z i)
      (hasStrictDerivAt_cpow_const (c := -H) hs).hasDerivAt h1
  refine (h3.mul h2.fun_neg.cexp).congr_deriv ?_
  simp only [Function.update_eq_self]
  rw [cpow_sub _ _ h0, cpow_one, show domCoord z 0 = 1 / domSigma z from rfl]
  push_cast
  field_simp
  ring

/-- The negative derivative of a value along a line is the value of the word of that line. -/
theorem domPhi_hasDerivAt (H d₀ : ℂ) (P : DomRing) {z : Fin 9 → ℝ} (hz : z ∈ domOpen)
    (i : Fin 9) :
    HasDerivAt (fun t => domPhi H d₀ P (Function.update z i t))
      (-domPhi H d₀ (domWord (domLineVar i) P) z) (z i) := by
  have hσ := hz.1.ne'
  have hq (h : Fin 5) := (domQuad_hasDerivAt z hσ i h).ofReal_comp
  have hu : Function.update z i (z i) = z := Function.update_eq_self i z
  have hr : domPoint (Function.update z i (z i)) ∈ domRegion := by rw [hu]; exact domPoint_mem hz
  have h1 := domValue_hasDerivAt dual (val := value) (shift := fun h f => domPartial h f)
    (fun _ _ _ _ => rfl) (q := fun t => domPoint (Function.update z i t))
    (c := fun t => domCoef (domCoord (Function.update z i t)) H d₀)
    (fun f => base_deriv (q := fun t => domPoint (Function.update z i t)) hq hr f)
    (coef_deriv z hσ i H d₀) (domLineDeriv i) (domLineDeriv_castAdd i)
    (fun k => by rw [hu]; exact domEval_lineDeriv dual _ H d₀ i k) P (domTwo H)
  refine ((prefactor_deriv z hz.1 i H).mul h1).congr_deriv ?_
  simp only [hu]
  have h2 := domEval_lineMult dual (domCoord z) H d₀ i
  have h3 : domEval dual (domCoef (domCoord z) H d₀) (domWord (domLineVar i) P) =
      ((∑ h, algebraMap ℂ DomAlg
        (domVelocity i (domCoord z 1) (domCoord z 2) (domCoord z 3) h : ℝ) * dual h) *
          domEval dual (domCoef (domCoord z) H d₀) P +
        domEval dual (domCoef (domCoord z) H d₀) (domLineDeriv i P)) +
      algebraMap ℂ DomAlg ((domConstSlope i (domCoord z 3) : ℝ) +
        domSigmaSlope i * (H * domCoord z 0)) * domEval dual (domCoef (domCoord z) H d₀) P := by
    rw [domWord_line, map_add (domEval dual _), map_mul (domEval dual _), h2, add_mul,
      add_right_comm]
  have h4 : domPhi H d₀ (domWord (domLineVar i) P) z =
      (domSigma z : ℂ) ^ (-H) * exp (-(domConst z : ℂ)) * value (domTwo H) (domPoint z)
        (domEval dual (domCoef (domCoord z) H d₀) (domWord (domLineVar i) P)) := rfl
  rw [h4, h3, map_add (value (domTwo H) (domPoint z)) (_ + _) (_ * _), value_scalar]
  ring

/-- The negative derivative along the coordinate `i`. -/
@[expose] noncomputable def domNeg (i : Fin 9) (f : (Fin 9 → ℝ) → ℂ) (z : Fin 9 → ℝ) : ℂ :=
  -deriv (fun t => f (Function.update z i t)) (z i)

variable {π : Fin 9 → Fin 9} (hπ : ∀ i, π (π i) = i)

include hπ in
private theorem update_comp (z : Fin 9 → ℝ) (i : Fin 9) (t : ℝ) :
    Function.update z i t ∘ π = Function.update (z ∘ π) (π i) t := by
  funext j
  by_cases h : j = π i
  · subst h; simp [hπ]
  · have h' : π j ≠ i := fun e => h (by rw [← e, hπ])
    simp [Function.update_of_ne h, Function.update_of_ne h']

include hπ in
private theorem neg_step (H d₀ : ℂ) (P : DomRing) {f : (Fin 9 → ℝ) → ℂ}
    (hf : ∀ z, z ∘ π ∈ domOpen → f z = domPhi H d₀ P (z ∘ π)) (i : Fin 9) (z : Fin 9 → ℝ)
    (hz : z ∘ π ∈ domOpen) :
    domNeg i f z = domPhi H d₀ (domWord (domLineVar (π i)) P) (z ∘ π) := by
  have h := domPhi_hasDerivAt H d₀ P hz (π i)
  simp only [Function.comp_apply, hπ] at h
  have hc : ContinuousAt (fun t => Function.update (z ∘ π) (π i) t) (z i) := by
    exact (continuous_const.update (π i) continuous_id).continuousAt
  have he : (fun t => f (Function.update z i t)) =ᶠ[nhds (z i)]
      fun t => domPhi H d₀ P (Function.update (z ∘ π) (π i) t) := by
    have h0 : Function.update (z ∘ π) (π i) (z i) ∈ domOpen := by
      rw [← update_comp hπ, Function.update_eq_self]; exact hz
    filter_upwards [hc (isOpen_domOpen.mem_nhds h0)] with t ht
    rw [hf _ (by rw [update_comp hπ]; exact ht), update_comp hπ]
  rw [domNeg, he.deriv_eq, h.deriv, neg_neg]

include hπ in
/-- An ordered product of derivatives of the kernel is the value of the corresponding word. -/
theorem domNeg_foldr (H d₀ : ℂ) {f : (Fin 9 → ℝ) → ℂ}
    (hf : ∀ z, z ∘ π ∈ domOpen → f z = domPhi H d₀ 1 (z ∘ π)) (a : Fin 9 → ℕ)
    (l : List (Fin 9)) (z : Fin 9 → ℝ) (hz : z ∘ π ∈ domOpen) :
    l.foldr (fun i g => (domNeg i)^[a i] g) f z =
      domPhi H d₀ (domWord (l.map fun i => domLineVar (π i) ^ a i).prod 1) (z ∘ π) := by
  induction l generalizing z with
  | nil => simpa using hf z hz
  | cons i l ih =>
    rw [List.foldr_cons, List.map_cons, List.prod_cons, map_mul, map_pow, Module.End.mul_apply]
    set g := l.foldr (fun i g => (domNeg i)^[a i] g) f
    set P := domWord (l.map fun i => domLineVar (π i) ^ a i).prod 1
    generalize a i = n
    induction n generalizing z with
    | zero => simpa using ih z hz
    | succ n ihn =>
      rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_apply]
      exact neg_step hπ H d₀ _ ihn i z hz

end QED.ChainProof.SetDModel
