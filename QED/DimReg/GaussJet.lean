/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.PolyJetAvg
public import QED.DimReg.JetBound
public import QED.DimReg.GaussSub

/-!
# The value of a label of a Gaussian form as a combination of continued integrals

For a label `n` that is positive on a face `g` and nonpositive off it, the value of the Gaussian
form is the function `jetJ` of the bound for the poles (`GaussForm.val_eq_jetJ`). The hypotheses
are that the polynomial of `jetJ` is `U + Φ` for the Gaussian form, and the signs of `U` and `Φ`
on the face.
-/

@[expose] public section

open MvPolynomial Set QED.DimReg.F3cJet QED.DimReg.DilVal QED.DimReg.Sector
open QED.DimReg.ThreeLoop (mellinZeroExtend mellinZeroExtend_apply mellinZeroExtend_off
  prod_pow_mellinZeroExtend fallC fallC_neg irr_add_two_mul)
open QED.DimReg.TwoLoopSESector (Irr poch inv_Gamma_eq_poch)
open QED.DimReg.LineCont QED.DimReg.LineCont.JetBound

namespace QED.DimReg.PolyJet

variable {N K : ℕ} {X : Type*} {L : Filter X} {F : FacetFamily N} {A : WeightFamily.Params F L}

/-- The value of one monomial of a symbol on the face. -/
theorem hasVal_monomial (x : X) {d : ℝ} (_ : A.y x = d) (hd : Irr d) {g : Fin N ↪ Fin K}
    {P : MvPolynomial (Fin K) ℂ} (hP : ∀ z : Fin N → ℝ,
      eval (fun b => (mellinZeroExtend g z b : ℂ)) P = (((A.fam x).g z : ℝ) : ℂ))
    {m : Fin N → ℤ} (hm : ∀ i, 1 ≤ m i) (α : Option (Fin K) →₀ ℕ) [Decidable
      (∀ b ∉ range g, α (some b) = 0)] :
    HasVal (fun z => pref m z * (fallC (-(d / 2 : ℂ)) (α none) *
        eval (fun b => (mellinZeroExtend g z b : ℂ)) P ^ (-(d / 2 : ℂ) - (α none : ℂ)) *
          ∏ b, (mellinZeroExtend g z b : ℂ) ^ α (some b)))
      (if ∀ b ∉ range g, α (some b) = 0 then (∏ i, (Complex.Gamma (m i))⁻¹) *
        (fallC (-(d / 2 : ℂ)) (α none) *
          (A.fam x).Jline (fun i => m i + (α (some (g i)) : ℤ)) (d + 2 * α none) 0) else 0) := by
  have hp (z : Fin N → ℝ) : ∏ b, (mellinZeroExtend g z b : ℂ) ^ α (some b) =
      if ∀ b ∉ range g, α (some b) = 0 then ∏ i, (z i : ℂ) ^ α (some (g i)) else 0 := by
    have h := congrArg (fun t : ℝ => (t : ℂ))
      (prod_pow_mellinZeroExtend g z fun b => α (some b))
    simp only [Complex.ofReal_prod, Complex.ofReal_pow, apply_ite (fun t : ℝ => (t : ℂ)),
      Complex.ofReal_zero] at h
    rw [h]
  split_ifs with hα
  · have h1 := (A.fam x).hasVal_Jline (n := fun i => m i + (α (some (g i)) : ℤ))
      (d := d + 2 * (α none : ℕ))
      (fun i => (hm i).trans (le_add_of_nonneg_right (Int.natCast_nonneg _)))
      (by simpa using irr_add_two_mul hd (α none))
    rw [show ((d + 2 * (α none : ℕ) : ℝ) : ℂ) = d + 2 * α none by push_cast; rfl] at h1
    refine ((h1.const_mul (fallC (-(d / 2 : ℂ)) (α none))).const_mul
      (∏ i, (Complex.Gamma (m i))⁻¹)).congr fun z hz => ?_
    have h2 (i : Fin N) : (z i : ℂ) ^ (((m i + (α (some (g i)) : ℤ) : ℤ) : ℂ) - 1) =
        (z i : ℂ) ^ (m i - 1) * (z i : ℂ) ^ α (some (g i)) := by
      rw [show ((m i + (α (some (g i)) : ℤ) : ℤ) : ℂ) - 1 =
        ((m i - 1 + (α (some (g i)) : ℤ) : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast,
        zpow_add₀ (Complex.ofReal_ne_zero.2 (mem_orth.1 hz i).ne'), zpow_natCast]
    rw [hp, ite_eq_left hα, hP]
    simp only [lpIntegrand, h2, pref, Finset.prod_mul_distrib]
    rw [show -((d + 2 * (α none : ℂ)) / 2) = -(d / 2 : ℂ) - α none by ring]
    ring
  · refine HasVal.zero.congr fun z _ => ?_
    rw [hp, ite_eq_right hα, mul_zero, mul_zero]

/-- The Gamma factors of a monomial, with `s = Σ k`, `σ = q d/2 - Σ m + s` and `e` the degree of
the monomial. -/
theorem gamma_factors {d : ℝ} (h0 : 0 < d) {q j s e : ℕ} (he : e + s ≤ q * j) {σ : ℝ}
    (hσ : ∀ i : ℕ, σ ≠ -i) {M : ℂ} (hM : (σ : ℂ) = q * d / 2 - M + s) (J : ℂ)
    (hJ : ∀ i : ℕ, (q * ((d + 2 * j) / 2) - (M + e) : ℂ) ≠ -i) :
    Complex.Gamma (d / 2) * (fallC (-(d / 2 : ℂ)) j * J) = Complex.Gamma σ *
      ((-1) ^ j * poch (q * d / 2 - (M - s)) (q * j - (e + s)) *
        (Complex.Gamma ((d + 2 * j) / 2) *
          ((Complex.Gamma (q * ((d + 2 * j) / 2) - (M + e)))⁻¹ * J))) := by
  have h1 := inv_Gamma_eq_poch (d / 2 : ℂ) j
  have h2 := inv_Gamma_eq_poch (σ : ℂ) (q * j - (e + s))
  have e1 : (d / 2 : ℂ) + j = (d + 2 * j) / 2 := by ring
  have e2 : (σ : ℂ) + ((q * j - (e + s) : ℕ) : ℂ) = q * ((d + 2 * j) / 2) - (M + e) := by
    rw [hM, Nat.cast_sub he]; push_cast; ring
  have e3 : (q * d / 2 - (M - s) : ℂ) = σ := by rw [hM]; ring
  have hd2 : (0 : ℝ) < d / 2 := half_pos h0
  have g1 : Complex.Gamma (d / 2 : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hd2)
  have g2 : Complex.Gamma ((d + 2 * j : ℂ) / 2) ≠ 0 := by
    rw [← e1]
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    have : ((d / 2 : ℂ) + j).re = d / 2 + j := by simp
    rw [this]; positivity
  have g3 : Complex.Gamma (σ : ℂ) ≠ 0 := Complex.Gamma_ne_zero fun i h =>
    hσ i (by exact_mod_cast h)
  have g4 := Complex.Gamma_ne_zero hJ
  rw [e1] at h1
  rw [e2] at h2
  rw [fallC_neg, e3]
  have h3 : Complex.Gamma ((d + 2 * j : ℂ) / 2) = poch (d / 2) j * Complex.Gamma (d / 2) := by
    field_simp at h1
    linear_combination h1
  have h4 : (Complex.Gamma (σ : ℂ)) * (poch σ (q * j - (e + s)) *
      (Complex.Gamma (q * ((d + 2 * j) / 2) - (M + e)))⁻¹) = 1 := by
    rw [← h2, mul_inv_cancel₀ g3]
  rw [h3]
  linear_combination -(-1) ^ j * poch (d / 2) j * Complex.Gamma (d / 2) * J * h4

/-- **The value of the density with numerators.** -/
theorem Face.val_eq_jetJ {U Φ : MvPolynomial (Fin K) ℝ} (J : JetParams A K) {l : ℕ}
    (h : Face U Φ l J.g) (hl : F.Lp = l + 1) (hdeg : ∀ β ∈ (total U Φ).support, ∑ b, β b ≤ l + 1)
    {d : ℝ} (h0 : 0 < d) (hd : Irr d) {x : X} (hx : A.y x = d) (hP : J.P x = total U Φ)
    {n : Fin K → ℤ} (hn : ∀ i, 1 ≤ n (J.g i)) (hoff : ∀ b ∉ range J.g, n b ≤ 0) {v : ℂ}
    (hv : HasVal (fun z => pref (fun i => n (J.g i)) z *
      insPow (JetParams.negPart n) (gaussO U Φ d (some 1)) (mellinZeroExtend J.g z)) v) :
    v = J.jetJ n x := by
  classical
  set k := JetParams.negPart n with hk
  set m : Fin N → ℤ := fun i => n (J.g i) with hm
  have h1 := h.hasVal_symbol h0 hd m k hv
  set σ : ℝ := (l + 1) * (d / 2) - ∑ i, (m i : ℝ) + ∑ b, (k b : ℝ) with hσ
  have hface := J.face x
  have h2 : HasVal (fun z => pref m z * (Real.Gamma (d / 2) * ((-1) ^ (∑ b, k b) *
      jetEv (total U Φ) (d / 2) (fun b => (mellinZeroExtend J.g z b : ℂ))
        (jetPow (total U Φ) k 1))))
      (Real.Gamma (d / 2) * ((-1) ^ (∑ b, k b) * ∑ α ∈ (jetPow (total U Φ) k 1).support,
        (jetPow (total U Φ) k 1).coeff α * (if ∀ b ∉ range J.g, α (some b) = 0 then
          (∏ i, (Complex.Gamma (m i))⁻¹) * (fallC (-(d / 2 : ℂ)) (α none) *
            (A.fam x).Jline (fun i => m i + (α (some (J.g i)) : ℤ)) (d + 2 * α none) 0)
              else 0))) := by
    refine (((HasVal.finset_sum _ fun α _ => (hasVal_monomial x hx hd (hP ▸ hface) hn α).const_mul
      ((jetPow (total U Φ) k 1).coeff α)).const_mul ((-1) ^ (∑ b, k b))).const_mul
        (Real.Gamma (d / 2) : ℂ)).congr fun z _ => ?_
    rw [jetEv_apply]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h3 := h1.unique h2
  -- the sum of the powers
  have hsum : (∑ b, (n b : ℂ)) = ∑ i, (m i : ℂ) - ((∑ b, k b : ℕ) : ℂ) := by
    have h4 (b : Fin K) : (n b : ℂ) = (if b ∈ range J.g then (n b : ℂ) else 0) - k b := by
      by_cases hb : b ∈ range J.g
      · obtain ⟨i, rfl⟩ := hb
        have := hn i
        have h5 : k (J.g i) = 0 := by simp only [hk, JetParams.negPart]; omega
        simp [h5]
      · have := hoff b hb
        have h5 : (n b : ℤ) = -(k b : ℤ) := by simp only [hk, JetParams.negPart]; omega
        rw [ite_eq_right hb, zero_sub, h5]
        push_cast
        rfl
    rw [Finset.sum_congr rfl fun b _ => h4 b, Finset.sum_sub_distrib, Nat.cast_sum]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map J.g)) (fun b _ hb => by
      rw [ite_eq_right (by simpa using hb)]), Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => by simp [hm]
  have hirr : ∀ (z : ℤ) (i : ℕ), ((l + 1 : ℂ) * d / 2 + z) ≠ -i := fun z i hz => by
    refine hd (2 * (-i - z) / (l + 1)) ?_
    have : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
    push_cast
    field_simp
    linear_combination 2 * hz
  have hσ' : ∀ i : ℕ, σ ≠ -i := fun i hi => hirr (-∑ i, m i + ∑ b, (k b : ℤ)) i (by
    have h5 : (σ : ℂ) = -i := by rw [hi]; push_cast; rfl
    rw [← h5, hσ]
    push_cast
    ring)
  have hΓ : (Real.Gamma σ : ℂ) ≠ 0 := by
    rw [← Complex.Gamma_ofReal]
    exact Complex.Gamma_ne_zero fun i hi => hσ' i (by exact_mod_cast hi)
  refine mul_left_cancel₀ hΓ (h3.trans ?_)
  rw [JetParams.jetJ, jetLin_apply, hP]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  split_ifs with hαg
  · -- the degree of the monomial
    have hdeg' : ∑ b, α (some b) + ∑ b, k b ≤ (l + 1) * α none := by
      obtain ⟨B, hB, hB1, hB2⟩ := exists_exps _ k α hα
      rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun b _ => hB2 b, ← hB]
      clear hB hB2
      induction B with
      | nil => simp
      | cons β B ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
        have := hdeg β (hB1 β List.mem_cons_self).1
        have := ih fun β' h => hB1 β' (List.mem_cons_of_mem _ h)
        nlinarith
    have hαs : ∑ b, α (some b) = ∑ i, α (some (J.g i)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map J.g)) (fun b _ hb =>
        hαg b (by simpa using hb)), Finset.sum_map]
    have h6 := gamma_factors (d := d) (q := l + 1) (j := α none) (s := ∑ b, k b)
      (e := ∑ b, α (some b)) h0 hdeg' hσ' (M := ∑ i, (m i : ℂ))
      (by rw [hσ]; push_cast; ring)
      ((A.fam x).Jline (fun i => m i + (α (some (J.g i)) : ℤ)) (d + 2 * α none) 0)
      (fun i hi => hirr ((l + 1) * α none - ∑ i, m i - ∑ b, (α (some b) : ℤ)) i (by
        rw [← hi]; push_cast; ring))
    have h7 : (∏ i, (Complex.Gamma (m i))⁻¹) = (∏ i, poch (n (J.g i) : ℂ) (α (some (J.g i)))) *
        ∏ i, (Complex.Gamma ((m i + (α (some (J.g i)) : ℤ) : ℤ) : ℂ))⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [inv_Gamma_eq_poch (m i : ℂ) (α (some (J.g i)))]
      push_cast
      rfl
    have h8 : F.topS (fun i => n (J.g i) + (α (some (J.g i)) : ℤ)) (α none) d =
        (l + 1 : ℕ) * ((d + 2 * (α none : ℂ)) / 2) -
          (∑ i, (m i : ℂ) + (∑ b, α (some b) : ℕ)) := by
      rw [FacetFamily.topS, hl, hαs]
      push_cast
      rw [Finset.sum_add_distrib]
    simp only [JetParams.valJ, WeightFamily.Params.normJ, hx, h8, hl, hsum]
    rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, h7]
    push_cast at h6 ⊢
    linear_combination (-1) ^ (∑ b, k b) * (jetPow (total U Φ) k 1).coeff α *
      ((∏ i, poch (n (J.g i) : ℂ) (α (some (J.g i)))) *
        ∏ i, (Complex.Gamma ((m i + (α (some (J.g i)) : ℂ) : ℂ)))⁻¹) * h6
  · simp

end QED.DimReg.PolyJet
end
