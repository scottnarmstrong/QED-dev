/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelFamilyClosedTail
public import QED.ChainProof.SetDModelLift
import QED.ChainProof.SetDModelTailWeight

/-!
# Descending from an integrable raised endpoint

The split-coordinate tail estimate proves integrability at the lower
exponent. The adjacent orthant identity then preserves the integral.
-/

public section

open Complex MeasureTheory Set Filter MvPolynomial
open QED.DimReg (posOrthant mem_posOrthant measurableSet_posOrthant
  preimage_piFinSuccAbove_posOrthant)

namespace QED.ChainProof.SetDModel

private noncomputable def otherWeight {n : ℕ} (a : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) (y : Fin n → ℝ) : ℂ :=
  ∏ j : Fin n, (y j : ℂ) ^ (a (i.succAbove j) - 1) / ((a (i.succAbove j) - 1).factorial : ℂ)

private theorem otherWeight_measurable {n : ℕ} (a : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) : Measurable (otherWeight a i) := by
  unfold otherWeight
  exact Finset.measurable_prod _ fun j _ =>
    ((continuous_ofReal.measurable.comp (measurable_pi_apply j)).pow_const _).div_const _

private theorem weight_insertNth {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (t : ℝ) (y : Fin n → ℝ) :
    sdModelWeight a (Fin.insertNth (α := fun _ => ℝ) i t y) =
      (sdModelTailWeight (a i - 1) t : ℂ) * otherWeight a i y := by
  unfold sdModelWeight
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, sdModelTailWeight,
    ofReal_div, ofReal_pow, ofReal_natCast, otherWeight]

private theorem otherWeight_update {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin (n + 1))
    (v : ℕ) (y : Fin n → ℝ) : otherWeight (Function.update a i v) i y = otherWeight a i y := by
  unfold otherWeight
  exact Finset.prod_congr rfl fun j _ => by rw [Function.update_of_ne (Fin.succAbove_ne _ _)]

/-- Absolute integrability at the raised exponent and a tail representation
imply absolute integrability at the lower exponent. -/
theorem sdModel_integrableOn_weight_descend {N : ℕ} (i : Fin N)
    (a : Fin N → ℕ) (ha : 0 < a i) (f g : (Fin N → ℝ) → ℂ)
    (hf : Measurable f) (hg : Measurable g)
    (htail : ∀ x ∈ posOrthant N, IntegrableOn (fun t => g (Function.update x i t)) (Ioi (x i)) ∧
      f x = ∫ t in Ioi (x i), g (Function.update x i t))
    (hI : IntegrableOn (fun x => sdModelWeight (Function.update a i (a i + 1)) x * g x)
      (posOrthant N)) :
    IntegrableOn (fun x => sdModelWeight a x * f x) (posOrthant N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.pos; omega⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have he (q : ℝ × (Fin n → ℝ)) : e.symm q = Fin.insertNth i q.1 q.2 := rfl
  have hpre : e ⁻¹' (Ioi 0 ×ˢ posOrthant n) = posOrthant (n + 1) :=
    preimage_piFinSuccAbove_posOrthant i
  let F (q : ℝ × (Fin n → ℝ)) := otherWeight a i q.2 * f (e.symm q)
  let G (q : ℝ × (Fin n → ℝ)) := otherWeight a i q.2 * g (e.symm q)
  let ν : Measure (Fin n → ℝ) := volume.restrict (posOrthant n)
  let τ : Measure ℝ := volume.restrict (Ioi 0)
  have hcomp (h : (Fin (n + 1) → ℝ) → ℂ) :
      IntegrableOn h (posOrthant (n + 1)) ↔ Integrable (h ∘ e.symm) (τ.prod ν) := by
    have hh := hp.integrableOn_comp_preimage (s := Ioi 0 ×ˢ posOrthant n)
      (f := h ∘ e.symm) e.measurableEmbedding
    have hfun : (h ∘ e.symm) ∘ e = h := by ext x; simp
    rw [hfun, hpre] at hh
    rw [hh]
    unfold IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hi := (hcomp _).mp hI
  have harg : a i - 1 + 1 = a i := by omega
  have heq (q : ℝ × (Fin n → ℝ)) :
      sdModelWeight (Function.update a i (a i + 1)) (e.symm q) * g (e.symm q) =
        (sdModelTailWeight (a i - 1 + 1) q.1 : ℂ) * G q := by
    simp only [he, weight_insertNth, Function.update_self, Nat.add_sub_cancel,
      otherWeight_update, G, harg, mul_assoc]
  have hi' : Integrable (fun q => (sdModelTailWeight (a i - 1 + 1) q.1 : ℂ) * G q)
      (τ.prod ν) := hi.congr (Eventually.of_forall heq)
  have hF : Measurable F :=
    ((otherWeight_measurable a i).comp measurable_snd).mul (hf.comp e.symm.measurable)
  have hG : Measurable G :=
    ((otherWeight_measurable a i).comp measurable_snd).mul (hg.comp e.symm.measurable)
  have ht : ∀ᵐ y ∂ν, ∀ t > 0,
      IntegrableOn (fun s => G (s, y)) (Ioi t) ∧ F (t, y) = ∫ s in Ioi t, G (s, y) := by
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant n)] with y hy
    intro t ht
    let x := e.symm (t, y)
    have hx : x ∈ posOrthant (n + 1) := by
      rw [← hpre, mem_preimage, show e x = (t, y) from e.apply_symm_apply _]
      exact ⟨ht, hy⟩
    have hxi : x i = t := by simp only [x, he, Fin.insertNth_apply_same]
    have hupdate (s : ℝ) : Function.update x i s = e.symm (s, y) := by
      simp only [x, he, Fin.update_insertNth]
    obtain ⟨h, hf₀⟩ := htail x hx
    simp_rw [hxi, hupdate] at h hf₀
    exact ⟨h.const_mul (otherWeight a i y), by
      simp only [F, G, integral_const_mul, ← hf₀, x]⟩
  have h := sdModel_integrable_weight_from_tail (a i - 1) F G hF hG ht hi'
  apply (hcomp _).mpr
  refine h.congr (Eventually.of_forall fun q => ?_)
  change _ = sdModelWeight a (e.symm q) * f (e.symm q)
  simp only [F, he, weight_insertNth, mul_assoc]

/-- At each closed line an integrable raised moment gives an integrable
lower one with the same weighted integral. -/
theorem sdModel_orthant_closed_raise (a : Fin 8 → ℕ) (ha : ∀ j, 0 < a j)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (i : Fin 8)
    (hi : i.castSucc = 5 ∨ i.castSucc = 6 ∨ i.castSucc = 7)
    (hI : IntegrableOn (fun x => sdModelWeight (Function.update a i (a i + 1)) x *
      sdModelFamilyGaussianMoment (P * sdModelFamilyDenPolynomial i.castSucc) (Fin.snoc x 0))
      (posOrthant 8)) :
    IntegrableOn (fun x => sdModelWeight a x * sdModelFamilyGaussianMoment P (Fin.snoc x 0))
        (posOrthant 8) ∧
      (∫ x in posOrthant 8, sdModelWeight a x * sdModelFamilyGaussianMoment P (Fin.snoc x 0)) =
        ∫ x in posOrthant 8, sdModelWeight (Function.update a i (a i + 1)) x *
          sdModelFamilyGaussianMoment (P * sdModelFamilyDenPolynomial i.castSucc)
            (Fin.snoc x 0) := by
  let s (x : Fin 8 → ℝ) : Fin 9 → ℝ := Fin.snoc x 0
  let f (x : Fin 8 → ℝ) := sdModelFamilyGaussianMoment P (s x)
  let g (x : Fin 8 → ℝ) :=
    sdModelFamilyGaussianMoment (P * sdModelFamilyDenPolynomial i.castSucc) (s x)
  have hs : Measurable s := by
    refine Measurable.of_eval fun j => ?_
    induction j using Fin.lastCases with
    | last => simp only [s, Fin.snoc_last, measurable_const]
    | cast j => simp only [s, Fin.snoc_castSucc, measurable_pi_apply]
  have htail (x : Fin 8 → ℝ) (hx : x ∈ posOrthant 8) :
      IntegrableOn (fun t => g (Function.update x i t)) (Ioi (x i)) ∧
      f x = ∫ t in Ioi (x i), g (Function.update x i t) := by
    have hh := sdModel_familyGaussianMoment_eq_Ioi_closed (s x)
      (sdModel_snoc_mem_familyGaussianDomain hx) P i.castSucc hi
    simpa only [s, f, g, Fin.snoc_castSucc, Fin.snoc_update] using hh
  have h := sdModel_integrableOn_weight_descend i a (ha i) f g
    ((sdModel_measurable_familyGaussianMoment P).comp hs)
    ((sdModel_measurable_familyGaussianMoment _).comp hs) htail hI
  refine ⟨h, ?_⟩
  have hd (x : Fin 8 → ℝ) (hx : x ∈ posOrthant 8) :
      HasDerivAt (fun t => f (Function.update x i t)) (-g x) (x i) := by
    obtain ⟨hz, hA⟩ := sdModel_familyGaussianDomain_pos (sdModel_snoc_mem_familyGaussianDomain hx)
    simpa only [f, g, s, Fin.snoc_castSucc, Fin.snoc_update] using
      sdModel_hasDerivAt_familyGaussianMoment (s x) hz.ne' hA P i.castSucc
  have hEq := sdModel_integral_orthant_raise i a ha f (-g) hd h (by simpa only [Pi.neg_apply,
    neg_neg] using hI)
  simpa only [Pi.neg_apply, neg_neg] using hEq

end QED.ChainProof.SetDModel
