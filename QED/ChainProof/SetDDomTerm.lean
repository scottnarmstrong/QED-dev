/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomGood
public import QED.ChainProof.SetDDomLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for the accepted monomials

On the part of the face with `c ≤ a`, every accepted monomial, weighted by the powers of the
Schwinger parameters and the measure `∏ dxᵢ / xᵢ`, is bounded by `exp (-(1/32) ∑ |log xᵢ|)`,
uniformly for the coefficient dimension near four and the regulator in a bounded set with real
part above `-1/1000`.
-/

public section

open Complex
open MvPolynomial (X)

namespace QED.ChainProof.SetDModel

/-- The sum of the logarithms. -/
@[expose] noncomputable def domLogSum (z : Fin 9 → ℝ) : ℝ :=
  Real.log (z 0) + Real.log (z 1) + Real.log (z 2) + Real.log (z 3) + Real.log (z 4) +
    Real.log (z 5) + Real.log (z 6) + Real.log (z 7)

/-- The logarithm of the weight at the real part `r` of the regulator. -/
@[expose] noncomputable def domDegree (r : ℝ) (z : Fin 9 → ℝ) : ℝ :=
  domLogSum z + Real.log (z 5) + Real.log (z 6) + Real.log (z 7) + 2 * r * domLogSum z

private theorem exists_log_bound {M : ℝ} (hM : 0 ≤ M) :
    ∃ K, ∀ T : ℝ, 0 < T → M * Real.log T ≤ T / 4 + K := by
  refine ⟨M * Real.log (4 * (M + 1)), fun T hT => ?_⟩
  have h1 : 0 < 4 * (M + 1) := by linarith
  have h2 : Real.log T = Real.log (T / (4 * (M + 1))) + Real.log (4 * (M + 1)) := by
    rw [Real.log_div hT.ne' h1.ne']; ring
  have h3 := Real.log_le_sub_one_of_pos (div_pos hT h1)
  have h4 : M * (T / (4 * (M + 1))) ≤ T / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ h1 (by norm_num)]
    nlinarith
  rw [h2, mul_add]
  have := mul_le_mul_of_nonneg_left h3 hM
  linarith

section Exponent

variable {z : Fin 9 → ℝ} (hz : z ∈ domFace) (hc : domC z ≤ domA z) {e : Fin 11 → ℕ}

/-- The logarithm of the bound for a monomial. -/
private noncomputable def bound (z : Fin 9 → ℝ) (e : Fin 11 → ℕ) (h r : ℝ) : ℝ :=
  domDegree r z - (2 + h / 2 + 5 * r) * (Real.log (domSigma z) + Real.log (domA z) +
    Real.log (domB z + domC z)) - e 5 * Real.log (domSigma z) + e 6 * domRatio z 5 +
    e 7 * domRatio z 7 - domFirst e / 2 * Real.log (domA z) -
    domSecond e / 2 * Real.log (domB z + domC z)

include hz hc in
private theorem bound_le (he : DomSafe 0 e) (h8 : e 8 = 0) {h r L : ℝ} (hh : |h| ≤ 1 / 1000)
    (hr : -(1 / 1000) ≤ r) (hrL : r ≤ L) :
    bound z e h r ≤ -(1 / 32) * domSize z + (29 / 2 + 14 * (L + 1)) * Real.log (domT z) + 1 := by
  have ht := domLogT_pos hz
  have hrow := domRows_le hz hc
  have hcase := domRatio_case hz
  obtain ⟨n5, -, n7⟩ := domRatio_nonpos hz
  obtain ⟨g1, g2, g3⟩ := domLog_near hz
  have hs : 2 * e 0 + (e 2 + e 3) + 0 ≤ 2 * e 6 + 7 ∧ 2 * e 1 + (e 2 + e 4) + 0 ≤ 2 * e 7 + 5 ∧
      2 * e 0 + (e 2 + e 3) + (2 * e 1 + (e 2 + e 4)) + 2 * e 5 + 0 ≤ 9 ∧ 2 * e 5 + 0 ≤ 7 ∧
      1 ≤ 2 * e 0 + (e 2 + e 3) + (2 * e 1 + (e 2 + e 4)) := he.resolve_left (by omega)
  have m1 := domGoal_le ht hrow hcase n5 n7 (j := e 5) (a := domFirst e) (b := domSecond e)
    (i := e 6) (k := e 7) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  have m2 := domSlope_le ht hrow hcase
  rw [domLogSize_eq] at m1
  set t := Real.log (domT z)
  set G := Real.log (domSigma z)
  set A := Real.log (domA z)
  set S := Real.log (domB z + domC z)
  have hX : domLogs z 0 + domLogs z 1 + domLogs z 2 + domLogs z 3 + domLogs z 4 + 3 * G +
      domRatio z 5 + domRatio z 6 + domRatio z 7 = domLogSum z := by
    change Real.log (z 0) + Real.log (z 1) + Real.log (z 2) + Real.log (z 3) + Real.log (z 4) +
      3 * G + (Real.log (z 5) - G) + (Real.log (z 6) - G) + (Real.log (z 7) - G) = _
    unfold domLogSum
    ring
  have hr5 : domRatio z 5 = Real.log (z 5) - G := rfl
  have hr6 : domRatio z 6 = Real.log (z 6) - G := rfl
  have hr7 : domRatio z 7 = Real.log (z 7) - G := rfl
  have hQ : 2 * domLogSum z - 5 * (G + A + S) ≤ 14 * t := by linarith
  have hsum : |domLogSum z| ≤ domSize z := by
    unfold domLogSum domSize
    refine (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) le_rfl)
    refine (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) le_rfl)
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      (abs_add_le _ _) le_rfl)) le_rfl)
  have hN : 0 ≤ domSize z := (abs_nonneg _).trans hsum
  have hgas : |G + A + S| ≤ 3 * domSize z + 9 := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  have hQ' : -(17 * domSize z + 45) ≤ 2 * domLogSum z - 5 * (G + A + S) := by
    linarith [(abs_le.mp hsum).1, (abs_le.mp hgas).2]
  have e1 : bound z e h r = domGoal (domLogs z) A S G (domRatio z 5) (domRatio z 6)
      (domRatio z 7) (e 5) (domFirst e) (domSecond e) (e 6) (e 7) +
      r * (2 * domLogSum z - 5 * (G + A + S)) - h / 2 * (G + A + S) := by
    have : domDegree r z = domLogSum z + (domRatio z 5 + domRatio z 6 + domRatio z 7 + 3 * G) +
        2 * r * domLogSum z := by rw [domDegree, hr5, hr6, hr7]; ring
    rw [bound, this, domGoal, ← hX]
    ring
  have e2 : r * (2 * domLogSum z - 5 * (G + A + S)) ≤
      (L + 1) * (14 * t) + 1 / 1000 * (17 * domSize z + 45) := by
    have a1 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ r + 1 / 1000 by linarith)
    have a2 := mul_le_mul_of_nonneg_right (show r + 1 / 1000 ≤ L + 1 by linarith)
      (show 0 ≤ 14 * t by linarith)
    linarith
  have e3 : -(h / 2 * (G + A + S)) ≤ 1 / 2000 * (3 * domSize z + 9) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    refine mul_le_mul ?_ hgas (abs_nonneg _) (by norm_num)
    rw [abs_div, abs_two]
    linarith
  rw [e1]
  linarith

include hz in
private theorem coef_prod {H d₀ : ℂ} {R : ℝ} (hH : ‖H‖ ≤ R) (hd : ‖d₀‖ ≤ R) (h8 : e 8 = 0) :
    ∏ k : Fin 6, ‖domCoef (domCoord z) H d₀ k‖ ^ e (Fin.natAdd 5 k) ≤
      Real.exp (-(e 5 * Real.log (domSigma z)) + e 6 * domRatio z 5 + e 7 * domRatio z 7) *
        (R ^ e 9 * R ^ e 10) := by
  obtain ⟨-, -, -, -, -, h5, h6, h7⟩ := domFace_pos hz
  have hs := domSigma_pos hz
  have hu : ‖domCoef (domCoord z) H d₀ 0‖ = Real.exp (-Real.log (domSigma z)) := by
    change ‖((1 / domSigma z : ℝ) : ℂ)‖ = _
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), Real.exp_neg, Real.exp_log hs,
      one_div]
  have hb {i : Fin 9} (hi : 0 < z i) : ‖((z i / domSigma z : ℝ) : ℂ)‖ =
      Real.exp (domRatio z i) := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), domRatio, Real.exp_sub,
      Real.exp_log hi, Real.exp_log hs]
  have h1 : ‖domCoef (domCoord z) H d₀ 1‖ = Real.exp (domRatio z 5) := hb h5
  have h2 : ‖domCoef (domCoord z) H d₀ 2‖ = Real.exp (domRatio z 7) := hb h7
  have h4 : ‖domCoef (domCoord z) H d₀ 4‖ ^ e 9 ≤ R ^ e 9 :=
    pow_le_pow_left₀ (norm_nonneg _) hH _
  have h5 : ‖domCoef (domCoord z) H d₀ 5‖ ^ e 10 ≤ R ^ e 10 :=
    pow_le_pow_left₀ (norm_nonneg _) hd _
  rw [Fin.prod_univ_six]
  change _ ^ e 5 * _ ^ e 6 * _ ^ e 7 * _ ^ e 8 * _ ^ e 9 * _ ^ e 10 ≤ _
  rw [hu, h1, h2, h8, pow_zero, mul_one, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, mul_assoc, mul_neg]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h4 h5 (by positivity)
    (pow_nonneg ((norm_nonneg _).trans hH) _)) (Real.exp_pos _).le

include hz in
private theorem prefactor (H : ℂ) : ‖(domSigma z : ℂ) ^ (-H) * exp (-(domConst z : ℂ))‖ =
    Real.exp (-H.re * Real.log (domSigma z) - domSigma z) := by
  have hs := domSigma_pos hz
  have hC : domConst z = domSigma z := by rw [domConst, hz.2, domSigma_face hz]; simp
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hs, norm_exp, hC, Real.rpow_def_of_pos hs,
    ← Real.exp_add, ← ofReal_neg, ofReal_re, neg_re]
  congr 1
  ring

include hz hc in
private theorem energy_term : -domSigma z - (domShape hz hc).energy / 2 ≤ 3 / 4 - domT z / 4 := by
  have h := (domShape hz hc).energy_ge
  have hs := domSigma_pos hz
  change (z 3 ^ 2 / domA z + z 4 ^ 2 / (domB z + domC z)) / 2 ≤ _ at h
  unfold domT
  linarith

end Exponent

/-- The uniform bound for an accepted monomial. -/
theorem domTerm_bound {L : ℝ} (hL : 0 ≤ L) {e : Fin 11 → ℕ} (he : DomSafe 0 e) :
    ∃ C, 0 ≤ C ∧ ∀ d₀ lam : ℂ, ‖d₀ - 4‖ ≤ 1 / 1000 → -(1 / 1000) ≤ lam.re → ‖lam‖ ≤ L →
      ∀ z ∈ domFace, domC z ≤ domA z → Real.exp (domDegree lam.re z) *
        ‖domPhi ((d₀ + 10 * lam) / 2) d₀ (domPower e) z‖ ≤
          C * Real.exp (-(1 / 32) * domSize z) := by
  obtain ⟨K, hK⟩ := exists_log_bound (M := 29 / 2 + 14 * (L + 1)) (by positivity)
  set R := 5 + 10 * L with hR
  have hR0 : 0 ≤ R := by positivity
  refine ⟨domTwoConst * (R ^ e 9 * R ^ e 10) * Real.exp (6 * R + K + 2), ?_, ?_⟩
  · unfold domTwoConst; positivity
  intro d₀ lam hd hl hlL z hz hc
  have hd0 : ‖d₀‖ ≤ 5 := by
    have := norm_le_norm_add_norm_sub' d₀ 4
    rw [show ‖(4 : ℂ)‖ = 4 by norm_num] at this
    linarith
  set H := (d₀ + 10 * lam) / 2 with hH
  have hHR : ‖H‖ ≤ R := by
    have h1 : ‖d₀ + 10 * lam‖ ≤ 5 + 10 * L := by
      refine (norm_add_le _ _).trans (add_le_add hd0 ?_)
      rw [norm_mul, show ‖(10 : ℂ)‖ = 10 by norm_num]
      linarith
    rw [hH, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [norm_nonneg (d₀ + 10 * lam)]
  have hHre : H.re = 2 + (d₀.re - 4) / 2 + 5 * lam.re := by
    have h1 : H = ((1 / 2 : ℝ) : ℂ) * d₀ + ((5 : ℝ) : ℂ) * lam := by rw [hH]; push_cast; ring
    rw [h1, add_re, re_ofReal_mul, re_ofReal_mul]
    ring
  rcases Nat.eq_zero_or_pos (e 8) with h8 | h8
  swap
  · have h0 : domPhi H d₀ (domPower e) z = 0 := by
      have h1 : domAct (domCoef (domCoord z) H d₀) (domPower e) = 0 := by
        have h2 : domAct (domCoef (domCoord z) H d₀) (X 8) = domCoef (domCoord z) H d₀ 3 • 1 :=
          domAct_natAdd _ 3
        have h3 : domCoef (domCoord z) H d₀ 3 = 0 := by
          change ((z 8 / domSigma z : ℝ) : ℂ) = 0
          rw [hz.2, zero_div, ofReal_zero]
        rw [domPower_split e 8 h8, domAct_mul, h2, h3, zero_smul, mul_zero]
      rw [domPhi, h1]
      exact mul_zero _
    rw [h0, norm_zero, mul_zero]
    unfold domTwoConst
    positivity
  have hs : 2 * e 0 + (e 2 + e 3) + (2 * e 1 + (e 2 + e 4)) + 2 * e 5 + 0 ≤ 9 :=
    (he.resolve_left (by omega)).2.2.1
  have hact := (domShape hz hc).act_le H (domCoef (domCoord z) H d₀) e (by
    rw [Fin.sum_univ_five]
    change e 0 + e 1 + e 2 + e 3 + e 4 ≤ 9
    omega)
  rw [domShape_point] at hact
  have hcoef := coef_prod (H := H) (d₀ := d₀) hz hHR (hd0.trans (by linarith)) h8
  have hb := bound_le hz hc he h8 (h := d₀.re - 4) (r := lam.re) (L := L)
    ((abs_re_le_norm (d₀ - 4)).trans hd) hl ((re_le_norm lam).trans hlL)
  have hT := hK (domT z) (by linarith [(domT_facts hz).1])
  have hE := energy_term hz hc
  rw [domPhi, norm_mul, prefactor hz]
  set E := (domShape hz hc).energy
  have hA : (domShape hz hc).a = domA z := rfl
  have hS : (domShape hz hc).s = domB z + domC z := rfl
  rw [hA, hS] at hact
  have hT0 : 0 ≤ domTwoConst := by unfold domTwoConst; positivity
  have h1 := hact.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  have e1 (A B C D F P Q : ℝ) : Real.exp A * (Real.exp B * (Real.exp C * P *
      (Q * Real.exp D * Real.exp F))) = Q * P * Real.exp (A + B + C + D + F) := by
    simp only [Real.exp_add]; ring
  rw [e1, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [bound] at hb
  rw [hHre]
  linarith

theorem domPhi_add (H d₀ : ℂ) (P Q : DomRing) (z : Fin 9 → ℝ) :
    domPhi H d₀ (P + Q) z = domPhi H d₀ P z + domPhi H d₀ Q z := by
  rw [domPhi, domAct_add, domPhi, domPhi, ← mul_add]
  rfl

theorem domPhi_zsmul (H d₀ : ℂ) (n : ℤ) (P : DomRing) (z : Fin 9 → ℝ) :
    domPhi H d₀ (n • P) z = n * domPhi H d₀ P z := by
  have h (f : DomHolo) : (domAct (domCoef (domCoord z) H d₀) (n • P) f) =
      (n : ℂ) • domAct (domCoef (domCoord z) H d₀) P f := by
    rw [MvPolynomial.smul_eq_C_mul, domAct_mul, domAct_C, smul_one_mul]
    rfl
  rw [domPhi, h, domPhi, mul_left_comm]
  rfl

/-- The uniform bound on the accepted span. -/
theorem domGood_bound {L : ℝ} (hL : 0 ≤ L) {P : DomRing} (hP : P ∈ domGood 0) :
    ∃ C, 0 ≤ C ∧ ∀ d₀ lam : ℂ, ‖d₀ - 4‖ ≤ 1 / 1000 → -(1 / 1000) ≤ lam.re → ‖lam‖ ≤ L →
      ∀ z ∈ domFace, domC z ≤ domA z → Real.exp (domDegree lam.re z) *
        ‖domPhi ((d₀ + 10 * lam) / 2) d₀ P z‖ ≤ C * Real.exp (-(1 / 32) * domSize z) := by
  induction hP using Submodule.span_induction with
  | mem P h =>
    obtain ⟨e, he, rfl⟩ := h
    exact domTerm_bound hL he
  | zero =>
    refine ⟨0, le_rfl, fun d₀ lam _ _ _ z _ _ => ?_⟩
    have h := domPhi_zsmul ((d₀ + 10 * lam) / 2) d₀ 0 0 z
    rw [zero_smul, Int.cast_zero, zero_mul] at h
    rw [h, norm_zero, mul_zero, zero_mul]
  | add P Q _ _ hP hQ =>
    obtain ⟨C, hC, h1⟩ := hP
    obtain ⟨D, hD, h2⟩ := hQ
    refine ⟨C + D, add_nonneg hC hD, fun d₀ lam hd hl hL z hz hc => ?_⟩
    rw [domPhi_add, add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add (h1 d₀ lam hd hl hL z hz hc) (h2 d₀ lam hd hl hL z hz hc)
  | smul n P _ hP =>
    obtain ⟨C, hC, h1⟩ := hP
    refine ⟨‖(n : ℂ)‖ * C, by positivity, fun d₀ lam hd hl hL z hz hc => ?_⟩
    rw [domPhi_zsmul, norm_mul, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 d₀ lam hd hl hL z hz hc) (norm_nonneg _)

end QED.ChainProof.SetDModel
