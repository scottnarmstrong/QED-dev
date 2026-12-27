/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.PhotonExchange
public import QED.ChainProof.SetECtFacCase
import QED.ChainProof.SetEThreeShift
import QED.ChainProof.SetEThreeFubBound
import QED.FourLoop.SetThree.RotateValue

/-!
# Factors of the counterterm density with one weight for each photon

A one- or two-loop factor is treated with the lines of a three-loop family, as in
`QED.ChainProof.SetEThree.CtCase`: its photons are regulated lines, and the other loops carry the
factor `exp (-k²)`. Here each photon has its own weight in the Schwinger parameter.

* `labelKern`: the integrand of the labels `T` with a function for each photon;
* `caseValue`: on the shifted contour, the integral of `labelKern` with the photon functions
  `photonOf (W i)` is `π⁶` times the integral of the density against the weights. The hypothesis is
  that the integral converges absolutely with a pole of order two for each photon.
-/

@[expose] public section

open Complex MeasureTheory Set
open QED.Algebra.IBPCert QED.ThreeLoopE
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetECtProj QED.ChainProof.SetECrossDom QED.ChainProof.SetEThree
open QED.DimReg.DilVal

namespace QED.FourLoop.SetThree

/-! ### A function for each photon -/

/-- The numerator `P` over the electron denominators, with the function `G i` on the photon line `i`
for the photons of `ph` and a Gaussian for the others. -/
noncomputable def kernFun (f : Fin 10) (ph : Finset (Fin 3)) (ν : Fin 9 → ℕ) (G : Fin 9 → ℂ → ℂ)
    (P : MvPolynomial (Fin 9) ℂ) (D : Fin 9 → ℂ) : ℂ :=
  MvPolynomial.eval D P * exp (-∑ c ∈ phᶜ, D (phLine c)) *
    ((∏ c ∈ ph, G (phLine c) (D (phLine c))) * ∏ i with seTraceMassSq f i = 1, (D i ^ ν i)⁻¹)

/-- The integrand of the labels `T`, in which each photon denominator of `ph` is multiplied by the
function `G i` of the photon line `i`, and with a Gaussian for the other photons. -/
noncomputable def labelKern (ph : Finset (Fin 3)) (π : Equiv.Perm (Fin 9)) (T : LinComb)
    (G : Fin 9 → ℂ → ℂ) (D : Fin 9 → ℂ) : ℂ :=
  LinComb.eval (seTraceEvalKiraLabel fun i => D (π i)) 4 T * exp (-∑ c ∈ phᶜ, D (phLine c)) *
    ∏ c ∈ ph, (D (phLine c) * G (phLine c) (D (phLine c)))

/-- A pole of order two on every photon. -/
noncomputable def doublePole (c : ℝ) (_ : Fin 9) (z : ℂ) : ℂ := ((z + c) ^ 2)⁻¹

section Table

variable {f : Fin 10} {ph : Finset (Fin 3)} {ν : Fin 9 → ℕ} {n : ℕ} {pos : Fin n → Fin 9}

theorem kernFun_eq (T : CtTab f ph ν pos) (G : Fin 9 → ℂ → ℂ) (P : MvPolynomial (Fin 9) ℂ)
    (D : Fin 9 → ℂ) : kernFun f ph ν G P D =
      MvPolynomial.eval D P * exp (-∑ c ∈ phᶜ, D (phLine c)) *
        ((∏ j ∈ Finset.univ.filter fun j => (pos j).val < 3, G (pos j) (D (pos j))) *
          ∏ j ∈ (Finset.univ.filter fun j => (pos j).val < 3)ᶜ, (D (pos j) ^ ν (pos j))⁻¹) := by
  have hp : Function.Injective phLine := Fin.castLE_injective (by decide)
  rw [kernFun, ← Finset.prod_image (g := phLine) (s := ph) (f := fun i => G i (D i)) hp.injOn,
    ← T.image_phot, Finset.prod_image T.inj.injOn, Finset.compl_filter,
    ← Finset.prod_image (g := pos) (f := fun i => (D i ^ ν i)⁻¹) T.inj.injOn, T.image_mass]
  congr 2
  refine (Finset.prod_subset (fun i hi => ?_) fun i hi hi' => ?_).symm
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi).2.1⟩
  · have h : ν i = 0 := by
      by_contra h
      exact hi' (Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi).2, h⟩)
    rw [h, pow_zero, inv_one]

/-- **The exchange of the integrals** for a weight on each photon line. -/
theorem swap_weight (T : CtTab f ph ν pos) {c : ℝ} (hc : 0 < c) {W : Fin 9 → ℝ → ℝ}
    (hW : ∀ i, PhotonWeight c (W i)) {β : Fin 3 → ℝ} (hβ : ShiftThree (Real.sqrt c) β)
    (P : MvPolynomial (Fin 9) ℂ)
    (hint : Integrable fun k => kernFun f ph ν (doublePole c) P (denW f (shiftPt I β k))) :
    IntegrableOn (fun α => (photonRegulator (Finset.univ.filter fun j => (pos j).val < 3)
        (fun j => W (pos j)) α : ℂ) * ((∏ j, (α j : ℂ) ^ (ν (pos j) - 1)) *
          ∫ ℓ, MvPolynomial.eval (wickDen f ℓ) P *
            exp (-∑ i, (extCt ph pos α i : ℂ) * wickDen f ℓ i))) (posT n) ∧
      (∏ j, ((ν (pos j) - 1).factorial : ℂ)) *
          ∫ k, kernFun f ph ν (fun i => photonOf (W i)) P (denW f (shiftPt I β k)) =
        ∫ α in posT n, (photonRegulator (Finset.univ.filter fun j => (pos j).val < 3)
          (fun j => W (pos j)) α : ℂ) * ((∏ j, (α j : ℂ) ^ (ν (pos j) - 1)) *
            ∫ ℓ, MvPolynomial.eval (wickDen f ℓ) P *
              exp (-∑ i, (extCt ph pos α i : ℂ) * wickDen f ℓ i)) := by
  obtain ⟨C, -, hb⟩ := exists_contour_bound f (Real.sqrt_pos.2 hc) (lt_add_one _) hβ
  have hs : ((Real.sqrt c : ℝ) : ℂ) ^ 2 = c := by
    rw [← ofReal_pow, Real.sq_sqrt hc.le]
  have hcD : ∀ i, Continuous fun k => denW f (shiftPt I β k) i := fun i =>
    continuous_iff_continuousAt.2 fun k => (analyticAt_denW f i _).continuousAt.comp
      (continuous_shiftPt I β).continuousAt
  simp only [kernFun_eq T] at hint ⊢
  have hN : Measurable fun k => MvPolynomial.eval (denW f (shiftPt I β k)) P *
      exp (-∑ c ∈ phᶜ, denW f (shiftPt I β k) (phLine c)) :=
    (((MvPolynomial.continuous_eval P).comp (continuous_pi hcD)).mul
      (continuous_exp.comp (continuous_finsetSum _ fun c _ => hcD _).neg)).measurable
  have hD : ∀ k, ∀ j ∉ Finset.univ.filter fun j => (pos j).val < 3,
      0 < (denW f (shiftPt I β k) (pos j)).re ∧
        ‖denW f (shiftPt I β k) (pos j)‖ ≤ C * (denW f (shiftPt I β k) (pos j)).re := by
    intro k j hj
    have h : pos j ∈ (Finset.univ.filter fun j => ¬ (pos j).val < 3).image pos :=
      Finset.mem_image_of_mem _ (by simpa using hj)
    rw [T.image_mass] at h
    exact (hb k).1 _ (Finset.mem_filter.1 h).2.1
  have hDph : ∀ k, ∀ j ∈ Finset.univ.filter fun j => (pos j).val < 3,
      0 < (denW f (shiftPt I β k) (pos j) + c).re ∧
        ‖denW f (shiftPt I β k) (pos j) + c‖ ≤ C * (denW f (shiftPt I β k) (pos j) + c).re :=
    fun k j hj => by
      have h := (hb k).2 ⟨(pos j).val, (Finset.mem_filter.1 hj).2⟩ _ (.inl rfl)
      rw [hs] at h
      exact h
  have e : ∀ α ∈ posT n, ∫ k, MvPolynomial.eval (denW f (shiftPt I β k)) P *
      exp (-∑ c ∈ phᶜ, denW f (shiftPt I β k) (phLine c)) *
        exp (-∑ j, (α j : ℂ) * denW f (shiftPt I β k) (pos j)) =
      ∫ ℓ, MvPolynomial.eval (wickDen f ℓ) P *
        exp (-∑ i, (extCt ph pos α i : ℂ) * wickDen f ℓ i) := fun α hα => by
    rw [← integral_shift_gauss f (T.extCt_mem hα) P β]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [sum_extCt]
    rw [neg_add, exp_add, mul_assoc]
  constructor
  · refine IntegrableOn.congr_fun (integrable_schwinger_right _ (fun j => ν (pos j)) T.one_le
      (fun j hj => T.phot j (Finset.mem_filter.1 hj).2) (fun j _ => hW (pos j)) hN
        (fun j => (hcD _).measurable) hD hDph hint) (fun α hα => ?_) (measurableSet_posT n)
    rw [← e α hα]
  · refine (integral_schwinger_weight _ (fun j => ν (pos j)) T.one_le
      (fun j hj => T.phot j (Finset.mem_filter.1 hj).2) (fun j _ => hW (pos j)) hN
        (fun j => (hcD _).measurable) hD hDph hint).trans ?_
    exact setIntegral_congr_fun (measurableSet_posT n) fun α hα => by rw [← e α hα]

end Table

/-! ### One factor -/

section Case

variable {l q : ℕ} {f : Fin 10} {ph : Finset (Fin 3)} {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}
  {ν : List ℤ} {pos : Fin (l + q) → Fin 9} {π : Equiv.Perm (Fin 9)} {act : Finset (Fin 9)}
  {pad : (Fin l → ℝ) → Fin 3 → ℝ}

theorem photonRegulator_append (H : CtCase f ph L e ν pos π act pad) (W : Fin 9 → ℝ → ℝ)
    (a : Fin l → ℝ) (s : Fin q → ℝ) :
    photonRegulator (Finset.univ.filter fun j => (pos j).val < 3) (fun j => W (pos j))
      (Fin.append a s) =
        photonRegulator Finset.univ (fun j : Fin l => W (pos (Fin.castAdd q j))) a := by
  simp only [photonRegulator, H.reg, Finset.prod_filter, Fin.prod_univ_add]
  simp

theorem labelKern_eq (H : CtCase f ph L e ν pos π act pad) {T : LinComb}
    (hT : T.all (ctOk act ν) = true) (G : Fin 9 → ℂ → ℂ) {D : Fin 9 → ℂ} (hD : ∀ i, D i ≠ 0) :
    labelKern ph π T G D = kernFun f ph (ctNu π ν) G (ctPoly π ν T) D := by
  have hp : Function.Injective phLine := Fin.castLE_injective (by decide)
  have h0 : ∀ c, seTraceMassSq f (phLine c) ≠ 1 := fun c => by
    rw [phLine, (coeffs_photon f c 0).2]; decide
  have h1 : ∏ i, D (π i) ^ (ν.getD i.val 0).toNat = (∏ c ∈ ph, D (phLine c)) *
      ∏ i with seTraceMassSq f i = 1, D i ^ ctNu π ν i := by
    have h2 : ∏ i, D (π i) ^ (ν.getD i.val 0).toNat = ∏ j, D j ^ ctNu π ν j := by
      rw [← Equiv.prod_comp π fun j => D j ^ ctNu π ν j]
      simp [ctNu]
    rw [h2, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j => seTraceMassSq f j = 1), mul_comm]
    congr 1
    rw [← Finset.prod_subset (s₁ := ph.image phLine), Finset.prod_image hp.injOn]
    · exact Finset.prod_congr rfl fun c hc => by rw [H.phot c hc, pow_one]
    · intro j hj
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h0 c⟩
    · intro j hj hj'
      by_cases h : ctNu π ν j = 0
      · rw [h, pow_zero]
      · exact absurd (H.only j (Finset.mem_filter.1 hj).2 h) hj'
  have h3 : ∏ i with seTraceMassSq f i = 1, D i ^ ctNu π ν i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hD i)
  rw [kernFun, ← eval_ctPoly π H.nonneg hT hD, h1, labelKern, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]
  field_simp

/-- **A factor with one weight for each photon.** -/
theorem caseValue (H : CtCase f ph L e ν pos π act pad) {T : LinComb}
    (hT : T.all (ctOk act ν) = true) {c : ℝ} (hc : 0 < c) {W : Fin 9 → ℝ → ℝ}
    (hW : ∀ i, PhotonWeight c (W i)) {β : Fin 3 → ℝ} (hβ : ShiftThree (Real.sqrt c) β)
    (hint : Integrable fun k => labelKern ph π T (doublePole c) (denW f (shiftPt I β k))) :
    IntegrableOn (fun a => (photonRegulator Finset.univ
        (fun j : Fin l => W (pos (Fin.castAdd q j))) a : ℂ) *
        eInt (q := q) (ctInt L e ν T 4) (pad a)) (orth (Fin l)) ∧
      (∏ j, ((ctNu π ν (pos j) - 1).factorial : ℂ)) *
          ∫ k, labelKern ph π T (fun i => photonOf (W i)) (denW f (shiftPt I β k)) =
        (Real.pi : ℂ) ^ 6 * ∫ a in orth (Fin l), (photonRegulator Finset.univ
          (fun j : Fin l => W (pos (Fin.castAdd q j))) a : ℂ) *
            eInt (q := q) (ctInt L e ν T 4) (pad a) := by
  have hae (G : Fin 9 → ℂ → ℂ) : (fun k => labelKern ph π T G (denW f (shiftPt I β k)))
      =ᵐ[volume] fun k => kernFun f ph (ctNu π ν) G (ctPoly π ν T) (denW f (shiftPt I β k)) := by
    filter_upwards [ae_den_ne_zero f (Real.sqrt_pos.2 hc) hβ] with k hk
    exact labelKern_eq H hT G hk
  obtain ⟨h1, h2⟩ := swap_weight H.tab hc hW hβ _ (hint.congr (hae _))
  rw [← integral_congr_ae (hae _)] at h2
  obtain ⟨h3, h4⟩ := integrableOn_append h1
  have hπ : (Real.pi : ℂ) ^ 6 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  have hor : ∀ n, MeasurableSet (orth (Fin n)) := fun n =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have e1 : ∀ a ∈ orth (Fin l), ∫ s in orth (Fin q), (photonRegulator
      (Finset.univ.filter fun j => (pos j).val < 3) (fun j => W (pos j)) (Fin.append a s) : ℂ) *
        ((∏ j, ((Fin.append a s j : ℝ) : ℂ) ^ (ctNu π ν (pos j) - 1)) *
          ∫ ℓ, MvPolynomial.eval (wickDen f ℓ) (ctPoly π ν T) *
            exp (-∑ i, (extCt ph pos (Fin.append a s) i : ℂ) * wickDen f ℓ i)) =
      (Real.pi : ℂ) ^ 6 * ((photonRegulator Finset.univ
        (fun j : Fin l => W (pos (Fin.castAdd q j))) a : ℂ) *
          eInt (q := q) (ctInt L e ν T 4) (pad a)) := fun a ha => by
    rw [eInt, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun (hor q) fun s hs => ?_
    have hp : Fin.append a s ∈ posT (l + q) := by
      have : (a, s) ∈ appendEquiv l q ⁻¹' posT (l + q) := by
        rw [preimage_posT]; exact ⟨ha, hs⟩
      simpa [appendEquiv_apply] using this
    have hg := H.tab.extCt_mem hp
    rw [← H.ctRe_eq] at hg
    rw [photonRegulator_append H, ← H.ctRe_eq, H.lines.integral_ctPoly hT hg, ctInt, H.wt]
    ring
  refine ⟨?_, ?_⟩
  · refine ((h3.congr_fun e1 (hor l)).const_mul ((Real.pi : ℂ) ^ 6)⁻¹).congr
      (.of_forall fun a => ?_)
    exact inv_mul_cancel_left₀ hπ _
  · rw [h2, h4, setIntegral_congr_fun (hor l) e1, integral_const_mul]

end Case

end QED.FourLoop.SetThree

end
