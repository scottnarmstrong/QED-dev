/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.ValueTables
public import QED.FourLoop.SetThree.ValueMirror
public import QED.FourLoop.SetThree.RotateValue
public import QED.FourLoop.SetThree.PhotonDressed
public import QED.FourLoop.SetThree.GroupValue
import QED.ChainProof.SetERegIntBare

/-!
# The values of the ten families with three photon weights

* `doublePole_three`: the integral of a family with a double pole for each photon converges.
* `photonNames f`, `familyValue f`: the value of each of the ten families, where `photonNames f`
  assigns its photons to the parameters of the density `bareRho 4 f`.
* `integral_unitOpen`: the integral of the rotated open line, for photon functions that are
  multiples of `photonOf (w c)`.
* `sum_linkProj_value`: the sum of the Pauli projections of the five graphs of a family, with the
  factors of a three-loop graph. The constant is `e⁶ / (64 π⁶)` times `constantIII`, times the
  factors of the photon functions.
* `sum_linkProj_plain`: with the regulated photon on all three lines, this sum is
  `e⁶ / (64 π⁶)` times the three-loop value `aSetE` of the family, as in `FamilyDiagLink`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open QED.WickModel (Params)
open QED.Algebra.DiracTrace
open QED.ThreeLoopE (ctReg)
open QED.DimReg.DilVal
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.SetEEnum QED.ChainProof.SetEFixed
open QED.ChainProof.SetECtSmooth QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetECtProj QED.ChainProof.SetEThree
open QED.ChainProof.SetECrossDom (bareRho)
open QED.FourLoop.Link QED.ChainPilot QED.ChainPilot.KS QED.OrderNine
open QED.ChainProof.SetECrossDom (hasVal_model bareRegInt)

namespace QED.FourLoop.SetThree

variable {κ : ℝ} {β : Fin 3 → ℝ}

/-- **The convergence with a double pole for each photon.** -/
theorem doublePole_three (f : Fin 10) (hβ : ShiftThree (√κ) β) : DoublePole f κ β := by
  obtain ⟨b, h1, h2⟩ := exists_between (max_lt (hβ.1 0).2 (max_lt (hβ.1 1).2 (hβ.1 2).2))
  have h3 : β 0 < b ∧ β 1 < b ∧ β 2 < b := by simpa using h1
  have hb : 0 < b := (hβ.1 0).1.trans h3.1
  refine integrable_double f hb ((Real.lt_sqrt hb.le).1 h2) ⟨fun s => ⟨(hβ.1 s).1, ?_⟩, hβ.2⟩
  fin_cases s
  exacts [h3.1, h3.2.1, h3.2.2]

/-- The photon of the family `f` that belongs to each parameter of the density `bareRho 4 f`. -/
def photonNames (f : Fin 10) : Equiv.Perm (Fin 3) := if f = 4 ∨ f = 5 then mirrorEF else 1

/-- **The value of each of the ten families.** -/
theorem familyValue (f : Fin 10) : FamilyValue f (photonNames f) := by
  fin_cases f
  exacts [familyValue_f3a, familyValue_f3b, familyValue_f3c, familyValue_f3d,
    familyValue_f3e_of familyValue_f3b, familyValue_f3f_of familyValue_f3d, familyValue_f3g,
    familyValue_f3h, familyValue_f3i, familyValue_f3j]

/-- The square of a photon momentum on the contour. -/
theorem re_photon (hκ : 0 < κ) (hβ : ShiftThree (√κ) β) (ℓ : Fin 3 → Fin 4 → ℝ) (c : Fin 3) :
    -κ < (dotV (shiftPt I β ℓ c) (shiftPt I β ℓ c)).re := by
  obtain ⟨C, h⟩ := exists_famBound 0 hκ hβ
  have h1 := ((h ℓ).2 (c.castLE (by decide)) c.2).1
  rw [denW_photon, add_re, ofReal_re] at h1
  linarith

/-- **The integral of the rotated open line of a family**, when the photon functions are the
multiples `r c * photonOf (w c)` on the half plane that contains the contour. -/
theorem integral_unitOpen (f : Fin 10) {w : Fin 3 → ℝ → ℝ} (hw : ∀ c, PhotonWeight κ (w c))
    (hβ : ShiftThree (√κ) β) {φ : Fin 3 → ℂ → ℂ} {r : Fin 3 → ℂ}
    (hφ : ∀ c z, -κ < z.re → φ c z = r c * photonOf (w c) z) :
    ∫ ℓ, unitOpen f φ (shiftPt I β ℓ) = (∏ c, r c) * ((Real.pi : ℂ) ^ 6 / 48 *
      ∫ a in orth (Fin 3), (photonRegulator Finset.univ (w ∘ photonNames f) a : ℂ) *
        bareRho 4 f a) := by
  have hκ := (hw 0).pos
  rw [← (familyValue f κ w β hw hβ (doublePole_three f hβ)).2.2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ℓ => ?_)
  simp only [unitOpen, famIntegrand, hφ _ _ (re_photon hκ hβ ℓ _), Finset.prod_mul_distrib]
  ring

/-- The factors of a three-loop graph, those of the rotation and of the Pauli projection. -/
theorem openK_arith {Q : Params} (he : Q.e ≠ 0) (x : ℂ) :
    (Q.e : ℂ)⁻¹ * (1 / I * (openK Q * (I ^ 3 * ((Real.pi : ℂ) ^ 6 / 48 * x)))) =
      (Q.e : ℂ) ^ 6 / (64 * (Real.pi : ℂ) ^ 6) * ((constantIII : ℂ) * x) := by
  have he' : (Q.e : ℂ) ≠ 0 := ofReal_ne_zero.2 he
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : (1 / I : ℂ) = -I := by simp
  have h2 : (-I) * ((-I) ^ 9 * I ^ 7 * I ^ 3) = 1 := by
    linear_combination (I ^ 18 - I ^ 16 + I ^ 14 - I ^ 12 + I ^ 10 - I ^ 8 + I ^ 6 - I ^ 4 +
      I ^ 2 - 1) * I_sq
  rw [openK, constantIII, h1]
  push_cast
  rw [show (Q.e : ℂ)⁻¹ * (-I * (((2 * (Real.pi : ℂ)) ^ (4 * 3))⁻¹ * (-I) ^ 9 * (I * Q.e) ^ 7 *
    (I ^ 3 * ((Real.pi : ℂ) ^ 6 / 48 * x)))) = ((-I) * ((-I) ^ 9 * I ^ 7 * I ^ 3)) *
      ((Q.e : ℂ)⁻¹ * ((2 * (Real.pi : ℂ)) ^ (4 * 3))⁻¹ * (Q.e : ℂ) ^ 7 *
        ((Real.pi : ℂ) ^ 6 / 48 * x)) by ring, h2]
  field_simp
  ring

/-- **The five graphs of a family.** With the factors of a three-loop graph, the sum of their Pauli
projections at rest is `e⁶ / (64 π⁶)` times `constantIII` times the integral of the weights against
the density, times the factors `m² r c` of the photon functions. -/
theorem sum_linkProj_value {Q : Params} (he : Q.e ≠ 0) (hm : 0 < Q.m) (f : Fin 10) {G : ℝ}
    (hG : 0 < G) {Φ : Fin 3 → ℝ → ℂ → ℂ} (hΦ : ∀ c, Fast 2 (G ^ 2) (Φ c))
    (hβ : ShiftThree (G / Q.m) β) (hκ : (G / Q.m) ^ 2 ≤ κ) {w : Fin 3 → ℝ → ℝ}
    (hw : ∀ c, PhotonWeight κ (w c)) {r : Fin 3 → ℂ}
    (hφ : ∀ c z, -κ < z.re → Φ c 0 ((Q.m : ℂ) ^ 2 * z) = r c * photonOf (w c) z)
    {V : Fin 5 → VertexFun} (hV : ∀ j, ∀ᶠ x in 𝓝 (restMomentum Q.m, restMomentum Q.m),
      EntryLim (openAmp f j Q.m fun c => .scalar (Φ c)) x.1 x.2 (V j x.1 x.2)) :
    (Q.e : ℂ)⁻¹ * (1 / I * (openK Q * ∑ j, linkProj Q.m (V j))) =
      (Q.e : ℂ) ^ 6 / (64 * (Real.pi : ℂ) ^ 6) * ((constantIII : ℂ) *
        ((∏ c, (Q.m : ℂ) ^ 2 * r c) * ∫ a in orth (Fin 3),
          (photonRegulator Finset.univ (w ∘ photonNames f) a : ℂ) * bareRho 4 f a)) := by
  have hβ' : ShiftThree (√κ) β :=
    ⟨fun s => ⟨(hβ.1 s).1, (hβ.1 s).2.trans_le (Real.le_sqrt_of_sq_le hκ)⟩, hβ.2⟩
  rw [(value_open hm hG hΦ hβ hV).2, integral_unitOpen f hw hβ' hφ, ← openK_arith he]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **The test of the constant**: with the regulated photon on the three lines, the sum is the
value `e⁶ aSetE / (64 π⁶)` of the family in the three-loop vertex. -/
theorem sum_linkProj_plain {X : Params} (h : Physical X) (he : X.e ≠ 0) (f : Fin 10)
    (hβ : ShiftThree (X.mγ / 2 / X.m) β)
    {V : Fin 5 → VertexFun} (hV : ∀ j, ∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m),
      EntryLim (openAmp f j X.m fun _ => .scalar (photC X)) x.1 x.2 (V j x.1 x.2)) :
    (X.e : ℂ)⁻¹ * (1 / I * (openK X * ∑ j, linkProj X.m (V j))) =
      (X.e : ℂ) ^ 6 * (aSetE X f X.mγ X.Λ : ℂ) / (64 * (Real.pi : ℂ) ^ 6) := by
  have hq : 0 < X.mγ / X.m := div_pos h.hγ h.hm
  have hG : 0 < X.mγ / 2 := half_pos h.hγ
  have hκ : 0 < (X.mγ / 2 / X.m) ^ 2 := pow_pos (div_pos hG h.hm) 2
  have hm' : (X.m : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 h.hm.ne')
  have hle : (X.mγ / 2 / X.m) ^ 2 ≤ (X.mγ / X.m) ^ 2 :=
    pow_le_pow_left₀ (div_pos hG h.hm).le
      (div_le_div_of_nonneg_right (half_le_self h.hγ.le) h.hm.le) 2
  have hw (_ : Fin 3) : PhotonWeight ((X.mγ / 2 / X.m) ^ 2)
      (ctReg (X.mγ / X.m) (X.Λ / X.m)) :=
    (photonWeight_pair hq (div_le_div_of_nonneg_right h.hL.le h.hm.le)).mono hκ hle
  have hφ (_ : Fin 3) (z : ℂ) (hz : -(X.mγ / 2 / X.m) ^ 2 < z.re) :
      photC X 0 ((X.m : ℂ) ^ 2 * z) =
        1 / (X.m : ℂ) ^ 2 * photonOf (ctReg (X.mγ / X.m) (X.Λ / X.m)) z := by
    rw [photC_eq_photonOf h, mul_div_cancel_left₀ _ hm']
    rw [← ofReal_pow, re_ofReal_mul]
    have h1 := mul_lt_mul_of_pos_left hz (pow_pos h.hm 2)
    have h2 : X.m ^ 2 * -(X.mγ / 2 / X.m) ^ 2 = -(X.mγ ^ 2 / 4) := by
      have := h.hm.ne'
      field_simp
      norm_num
    nlinarith [pow_pos h.hγ 2]
  have hβ' : ShiftThree √((X.mγ / 2 / X.m) ^ 2) β := by
    rwa [Real.sqrt_sq (div_pos hG h.hm).le]
  have h3 := (familyValue f _ _ β hw hβ' (doublePole_three f hβ')).2.1
  have h4 : ∫ a in orth (Fin 3), (photonRegulator Finset.univ
      ((fun _ => ctReg (X.mγ / X.m) (X.Λ / X.m)) ∘ photonNames f) a : ℂ) * bareRho 4 f a =
        3072 * (aSetE X f X.mγ X.Λ : ℂ) :=
    (HasVal.of_integrableOn h3).unique (hasVal_model (bareRegInt X) h.hγ h.hL h.ht f)
  rw [sum_linkProj_value he h.hm f hG (fun _ => fast_photC h) hβ le_rfl hw hφ hV, h4, constantIII]
  simp only [mul_one_div_cancel hm', Finset.prod_const_one]
  push_cast
  ring

end QED.FourLoop.SetThree

end
