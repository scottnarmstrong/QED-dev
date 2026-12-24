/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussTop
public import QED.ThreeLoopE.SetEOneWard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Letters of a Gaussian numerator with one-loop blocks

Tools for the families whose numerators are polynomials in means and covariances.

* `aeval_compL`: the value of the leading part of a numerator, along a chain of blocks, at a point
  of the contracted graph is that of the list `topP`, which the kernel computes from the leading
  part `q` along one block.
* `gPt_blk`, `gPt_blk'`: means, covariances and exponent if the quadratic form splits.
* `integral_orth_mul`: the integral of a product in separate variables.
* `gPt_diag`: the same if the form is diagonal.
* `letter_three`: letters with one massive line and two ultraviolet vertex blocks.
* `letter_two`: letters with one ultraviolet vertex block and any factor in the other lines.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal

namespace QED.ThreeLoopE.GaussLetter

open MvPolynomial (aeval monomial X C weightedHomogeneousComponent)
open SetEGauss Engine OneBlock QED.ChainProof.SetDModel QED.Algebra.IBPCert

theorem eval_norm' (P : CPoly) (v : ℕ → ℝ) :
    (CPoly.norm P).eval v = P.eval v := by
  rw [CPoly.norm, CPoly.eval_sum, List.map_map]
  induction P with
  | nil => rfl
  | cons t P ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ih, CPoly.eval_cons]
    cases h : intIsZero t.2
    · simp
    · simp [eq_zero_of_intIsZero h]

/-! ### The leading part along a chain of blocks -/

/-- The leading part along a chain of blocks, given by weights and degrees. -/
noncomputable def compL (L : List ((Fin 10 → ℕ) × ℕ)) (P : MvPolynomial (Fin 10) ℤ) :
    MvPolynomial (Fin 10) ℤ :=
  L.foldr (fun p Q => weightedHomogeneousComponent p.1 p.2 Q) P

theorem coeff_compL (P : MvPolynomial (Fin 10) ℤ) (m : Fin 10 →₀ ℕ) :
    ∀ L : List ((Fin 10 → ℕ) × ℕ), (compL L P).coeff m =
      if ∀ p ∈ L, Finsupp.weight p.1 m = p.2 then P.coeff m else 0
  | [] => by simp [compL]
  | p :: L => by
    classical
    have : compL (p :: L) P = weightedHomogeneousComponent p.1 p.2 (compL L P) := rfl
    rw [this, MvPolynomial.coeff_weightedHomogeneousComponent, coeff_compL P m L]
    by_cases h1 : Finsupp.weight p.1 m = p.2 <;>
      by_cases h2 : ∀ p ∈ L, Finsupp.weight p.1 m = p.2 <;>
        simp only [List.forall_mem_cons, h1, h2, and_self, true_and, and_false, false_and,
          ite_true, ite_false]

theorem compL_add (L : List ((Fin 10 → ℕ) × ℕ)) (P Q : MvPolynomial (Fin 10) ℤ) :
    compL L (P + Q) = compL L P + compL L Q := by
  ext m
  have e (A B : MvPolynomial (Fin 10) ℤ) : (A + B).coeff m = A.coeff m + B.coeff m := rfl
  rw [e, coeff_compL, coeff_compL, coeff_compL, e]
  split_ifs <;> simp

/-- The ten exponents of a packed monomial. -/
def dig (m : ℕ) : Mono := [domDigit 0 m, domDigit 1 m, domDigit 2 m, domDigit 3 m, domDigit 4 m,
  domDigit 5 m, domDigit 6 m, domDigit 7 m, domDigit 8 m, domDigit 9 m]

/-- Whether a packed monomial belongs to the leading part. -/
def inTop (L : List ((Fin 10 → ℕ) × ℕ)) (m : ℕ) : Bool :=
  L.all fun p => Nat.beq (domDigit 0 m * p.1 0 + (domDigit 1 m * p.1 1 + (domDigit 2 m * p.1 2 +
    (domDigit 3 m * p.1 3 + (domDigit 4 m * p.1 4 + (domDigit 5 m * p.1 5 + (domDigit 6 m * p.1 6 +
      (domDigit 7 m * p.1 7 + (domDigit 8 m * p.1 8 + domDigit 9 m * p.1 9))))))))) p.2

/-- The leading part of a packed polynomial, with the ten exponents of each monomial. -/
def topP (L : List ((Fin 10 → ℕ) × ℕ)) : DomPoly → CPoly
  | [] => []
  | t :: q => bif inTop L t.1 then (dig t.1, t.2) :: topP L q else topP L q

theorem weight_ten (w : Fin 10 → ℕ) (m : Fin 10 →₀ ℕ) : Finsupp.weight w m =
    m 0 * w 0 + (m 1 * w 1 + (m 2 * w 2 + (m 3 * w 3 + (m 4 * w 4 + (m 5 * w 5 + (m 6 * w 6 +
      (m 7 * w 7 + (m 8 * w 8 + m 9 * w 9)))))))) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fin.sum_univ_succ, smul_eq_mul, Fin.sum_univ_zero, add_zero]
  rfl

theorem inTop_iff (L : List ((Fin 10 → ℕ) × ℕ)) (m : ℕ) :
    inTop L m = true ↔ ∀ p ∈ L, Finsupp.weight p.1 (eExpF m) = p.2 := by
  simp only [inTop, List.all_eq_true]
  refine forall₂_congr fun p _ => ?_
  rw [weight_ten]
  exact ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => Nat.beq_eq.symm ▸ h⟩

theorem eval_dig (m : ℕ) (v : ℕ → ℝ) : (dig m).eval v = ∏ x : Fin 10, v x ^ domDigit x m := by
  simp only [dig, Mono.eval, Fin.prod_univ_succ]
  simp

theorem aeval_compL_eFor (L : List ((Fin 10 → ℕ) × ℕ)) (v : ℕ → ℝ) : ∀ q : DomPoly,
    aeval (fun x : Fin 10 => (v x : ℂ)) (compL L (eFor (eVal q))) = ((topP L q).eval v : ℂ)
  | [] => by
    have : compL L (0 : MvPolynomial (Fin 10) ℤ) = 0 := by ext m; simp [coeff_compL]
    simp [topP, this]
  | t :: q => by
    have h1 : eFor ((t.2 : ERing) * eMono t.1) = monomial (eExpF t.1) t.2 := by
      rw [map_mul, map_intCast, eFor_eMono, ← map_intCast (C : ℤ →+* _),
        MvPolynomial.C_mul_monomial, mul_one, Int.cast_id]
    have h2 : compL L (monomial (eExpF t.1) t.2) =
        bif inTop L t.1 then monomial (eExpF t.1) t.2 else 0 := by
      classical
      ext m
      rw [coeff_compL]
      cases h : inTop L t.1
      · rw [Bool.cond_false]
        split_ifs with h'
        · rw [MvPolynomial.coeff_monomial, ite_eq_right]
          · rfl
          · rintro rfl
            rw [(inTop_iff L t.1).2 h'] at h
            cases h
        · rfl
      · rw [Bool.cond_true]
        split_ifs with h'
        · rfl
        · rw [MvPolynomial.coeff_monomial, ite_eq_right]
          rintro rfl
          exact h' ((inTop_iff L t.1).1 h)
    rw [eVal_cons, map_add, h1, compL_add, map_add, aeval_compL_eFor L v q, h2, topP]
    cases inTop L t.1
    · simp
    · simp only [Bool.cond_true, CPoly.eval_cons, MvPolynomial.aeval_monomial, eval_dig]
      rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]
      push_cast
      simp [eExpF_apply]

/-- **The leading part at a point of the contracted graph.** `q` is the leading part along one
block, up to monomials which contain a variable of `ks` (the statement of `eTop_sound`); the point
`v` vanishes at `ks`. -/
theorem aeval_compL {P : MvPolynomial (Fin 10) ℤ} {q : DomPoly} {ω : Fin 3 → ℕ} {N : ℕ}
    {ks : List ℕ} (h : ∀ m ∈ (P - eFor (eVal q)).support, Finsupp.weight (gWt ω) m < N ∨
      Finsupp.weight (gWt ω) m = N ∧ ∃ x : Fin 10, x.val ∈ ks ∧ m x ≠ 0)
    {L : List ((Fin 10 → ℕ) × ℕ)}
    (hL : ∀ m : Fin 10 →₀ ℕ, (∀ p ∈ L, Finsupp.weight p.1 m = p.2) →
      N ≤ Finsupp.weight (gWt ω) m)
    {v : ℕ → ℝ} (hv : ∀ x ∈ ks, v x = 0) :
    aeval (fun x : Fin 10 => (v x : ℂ)) (compL L P) = ((topP L q).eval v : ℂ) := by
  have e : P = (P - eFor (eVal q)) + eFor (eVal q) := by ring
  rw [e, compL_add, map_add, aeval_compL_eFor, add_eq_right, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq']
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_compL] at hm
  split_ifs at hm with h1
  · obtain h2 | ⟨-, x, hx, hx0⟩ := h m (MvPolynomial.mem_support_iff.2 hm)
    · exact absurd (hL m h1) (not_le.2 h2)
    · rw [Finset.prod_eq_zero (Finset.mem_univ x), mul_zero]
      rw [hv x hx, Complex.ofReal_zero, zero_pow hx0]
  · exact absurd rfl hm

/-! ### Means and covariances of a split quadratic form -/

/-- A point given by a list. -/
def ptl (l : List ℝ) (i : ℕ) : ℝ := l.getD i 0

section Split

variable {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {β : Fin 9 → ℝ} {a b c V p q r : ℝ}

/-- The first two loop momenta split from the third. -/
theorem gPt_blk (hM : gMat L β = !![a, b, 0; b, c, 0; 0, 0, V]) (hv : gVec L e β = ![p, q, r])
    (hU : a * c - b ^ 2 ≠ 0) (hV : V ≠ 0) :
    gU L β = (a * c - b ^ 2) * V ∧
      gF L e β / gU L β = (c * p ^ 2 - 2 * b * p * q + a * q ^ 2) / (a * c - b ^ 2) + r ^ 2 / V ∧
      ∀ d : ℝ, gPt L e d β = fun x : Fin 10 => ((ptl [(c * p - b * q) / (a * c - b ^ 2),
        (a * q - b * p) / (a * c - b ^ 2), r / V, c / (2 * (a * c - b ^ 2)),
        -b / (2 * (a * c - b ^ 2)), 0, a / (2 * (a * c - b ^ 2)), 0, 1 / (2 * V), d] x : ℝ) :
          ℂ) := by
  have h1 : gU L β = (a * c - b ^ 2) * V := by
    rw [gU, hM, Matrix.det_fin_three]; simp; ring
  have h0 : (a * c - b ^ 2) * V ≠ 0 := mul_ne_zero hU hV
  have s0 : gS L e β 0 = (c * p - b * q) / (a * c - b ^ 2) := by
    rw [gS, h1, hM, hv, Matrix.adjugate_fin_three_of, div_eq_div_iff h0 hU]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have s1 : gS L e β 1 = (a * q - b * p) / (a * c - b ^ 2) := by
    rw [gS, h1, hM, hv, Matrix.adjugate_fin_three_of, div_eq_div_iff h0 hU]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have s2 : gS L e β 2 = r / V := by
    rw [gS, h1, hM, hv, Matrix.adjugate_fin_three_of, div_eq_div_iff h0 hV]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have c00 : gC L β 0 0 = c / (2 * (a * c - b ^ 2)) := by
    rw [gC, h1, hM, Matrix.adjugate_fin_three_of,
      div_eq_div_iff (mul_ne_zero two_ne_zero h0) (mul_ne_zero two_ne_zero hU)]
    simp
    ring
  have c01 : gC L β 0 1 = -b / (2 * (a * c - b ^ 2)) := by
    rw [gC, h1, hM, Matrix.adjugate_fin_three_of,
      div_eq_div_iff (mul_ne_zero two_ne_zero h0) (mul_ne_zero two_ne_zero hU)]
    simp
    ring
  have c02 : gC L β 0 2 = 0 := by
    rw [gC, hM, Matrix.adjugate_fin_three_of]
    simp
  have c11 : gC L β 1 1 = a / (2 * (a * c - b ^ 2)) := by
    rw [gC, h1, hM, Matrix.adjugate_fin_three_of,
      div_eq_div_iff (mul_ne_zero two_ne_zero h0) (mul_ne_zero two_ne_zero hU)]
    simp
    ring
  have c12 : gC L β 1 2 = 0 := by
    rw [gC, hM, Matrix.adjugate_fin_three_of]
    simp
  have c22 : gC L β 2 2 = 1 / (2 * V) := by
    rw [gC, h1, hM, Matrix.adjugate_fin_three_of,
      div_eq_div_iff (mul_ne_zero two_ne_zero h0) (mul_ne_zero two_ne_zero hV)]
    simp
    ring
  refine ⟨h1, ?_, fun d => ?_⟩
  · rw [h1, div_add_div _ _ hU hV, gF, hM, hv, Matrix.adjugate_fin_three_of]
    congr 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  · funext x
    rw [gPt, s0, s1, s2, c00, c01, c02, c11, c12, c22]
    fin_cases x <;> rfl

/-- The last two loop momenta split from the first. -/
theorem gPt_blk' (hM : gMat L β = !![V, 0, 0; 0, a, b; 0, b, c]) (hv : gVec L e β = ![r, p, q])
    (hU : a * c - b ^ 2 ≠ 0) (hV : V ≠ 0) :
    gU L β = V * (a * c - b ^ 2) ∧
      gF L e β / gU L β = r ^ 2 / V + (c * p ^ 2 - 2 * b * p * q + a * q ^ 2) / (a * c - b ^ 2) ∧
      ∀ d : ℝ, gPt L e d β = fun x : Fin 10 => ((ptl [r / V, (c * p - b * q) / (a * c - b ^ 2),
        (a * q - b * p) / (a * c - b ^ 2), 1 / (2 * V), 0, 0, c / (2 * (a * c - b ^ 2)),
        -b / (2 * (a * c - b ^ 2)), a / (2 * (a * c - b ^ 2)), d] x : ℝ) : ℂ) := by
  have h1 : gU L β = V * (a * c - b ^ 2) := by
    rw [gU, hM, Matrix.det_fin_three]; simp; ring
  have h0 : V * (a * c - b ^ 2) ≠ 0 := mul_ne_zero hV hU
  have s0 : gS L e β 0 = r / V := by
    rw [gS, h1, hM, hv, Matrix.adjugate_fin_three_of, div_eq_div_iff h0 hV]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have s1 : gS L e β 1 = (c * p - b * q) / (a * c - b ^ 2) := by
    rw [gS, h1, hM, hv, Matrix.adjugate_fin_three_of, div_eq_div_iff h0 hU]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have s2 : gS L e β 2 = (a * q - b * p) / (a * c - b ^ 2) := by
    rw [gS, h1, hM, hv, Matrix.adjugate_fin_three_of, div_eq_div_iff h0 hU]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have c00 : gC L β 0 0 = 1 / (2 * V) := by
    rw [gC, h1, hM, Matrix.adjugate_fin_three_of,
      div_eq_div_iff (mul_ne_zero two_ne_zero h0) (mul_ne_zero two_ne_zero hV)]
    simp
    ring
  have c01 : gC L β 0 1 = 0 := by
    rw [gC, hM, Matrix.adjugate_fin_three_of]
    simp
  have c02 : gC L β 0 2 = 0 := by
    rw [gC, hM, Matrix.adjugate_fin_three_of]
    simp
  have c11 : gC L β 1 1 = c / (2 * (a * c - b ^ 2)) := by
    rw [gC, h1, hM, Matrix.adjugate_fin_three_of,
      div_eq_div_iff (mul_ne_zero two_ne_zero h0) (mul_ne_zero two_ne_zero hU)]
    simp
    ring
  have c12 : gC L β 1 2 = -b / (2 * (a * c - b ^ 2)) := by
    rw [gC, h1, hM, Matrix.adjugate_fin_three_of,
      div_eq_div_iff (mul_ne_zero two_ne_zero h0) (mul_ne_zero two_ne_zero hU)]
    simp
    ring
  have c22 : gC L β 2 2 = a / (2 * (a * c - b ^ 2)) := by
    rw [gC, h1, hM, Matrix.adjugate_fin_three_of,
      div_eq_div_iff (mul_ne_zero two_ne_zero h0) (mul_ne_zero two_ne_zero hU)]
    simp
    ring
  refine ⟨h1, ?_, fun d => ?_⟩
  · rw [h1, div_add_div _ _ hV hU, gF, hM, hv, Matrix.adjugate_fin_three_of]
    congr 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  · funext x
    rw [gPt, s0, s1, s2, c00, c01, c02, c11, c12, c22]
    fin_cases x <;> rfl

/-- All three loop momenta split. -/
theorem gPt_diag (hM : gMat L β = !![a, 0, 0; 0, c, 0; 0, 0, V]) (hv : gVec L e β = ![p, q, r])
    (ha : a ≠ 0) (hc : c ≠ 0) (hV : V ≠ 0) :
    gU L β = a * c * V ∧ gF L e β / gU L β = p ^ 2 / a + q ^ 2 / c + r ^ 2 / V ∧
      ∀ d : ℝ, gPt L e d β = fun x : Fin 10 => ((ptl [p / a, q / c, r / V, 1 / (2 * a), 0, 0,
        1 / (2 * c), 0, 1 / (2 * V), d] x : ℝ) : ℂ) := by
  have hU : a * c - 0 ^ 2 ≠ 0 := by simpa using ⟨ha, hc⟩
  obtain ⟨h1, h2, h3⟩ := gPt_blk hM hv hU hV
  refine ⟨by rw [h1]; ring, ?_, fun d => ?_⟩
  · rw [h2]; field_simp; ring
  · rw [h3 d]
    have e1 : (c * p - 0 * q) / (a * c - 0 ^ 2) = p / a := by field_simp; ring
    have e2 : (a * q - 0 * p) / (a * c - 0 ^ 2) = q / c := by field_simp; ring
    have e3 : c / (2 * (a * c - 0 ^ 2)) = 1 / (2 * a) := by field_simp; ring
    have e4 : a / (2 * (a * c - 0 ^ 2)) = 1 / (2 * c) := by field_simp; ring
    have e5 : -0 / (2 * (a * c - 0 ^ 2)) = 0 := by simp
    rw [e1, e2, e3, e4, e5]

end Split

/-! ### Products in separate variables -/

section Product

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] (σ : ι ⊕ κ ≃ τ)

/-- The two groups of variables. -/
noncomputable def splitE : (τ → ℝ) ≃ᵐ (ι → ℝ) × (κ → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ)

omit [Fintype ι] [Fintype κ] [Fintype τ] in
theorem splitE_apply (y : τ → ℝ) :
    splitE σ y = (fun i => y (σ (.inl i)), fun j => y (σ (.inr j))) := rfl

theorem splitE_preserving : MeasurePreserving (splitE σ) :=
  (volume_measurePreserving_sumPiEquivProdPi fun _ : ι ⊕ κ => ℝ).comp
    (volume_measurePreserving_piCongrLeft (fun _ : τ => ℝ) σ).symm

omit [Fintype ι] [Fintype κ] [Fintype τ] in
theorem splitE_orth : orth τ = splitE σ ⁻¹' (orth ι ×ˢ orth κ) := by
  ext y
  simp only [mem_preimage, mem_prod, mem_orth, splitE_apply]
  exact ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h t => by
    obtain ⟨s | s, rfl⟩ := σ.surjective t
    exacts [h.1 s, h.2 s]⟩

/-- **The integral of a product in separate variables.** No convergence is needed. -/
theorem integral_orth_mul (f : (ι → ℝ) → ℝ) (g : (κ → ℝ) → ℝ) :
    ∫ y in orth τ, f (fun i => y (σ (.inl i))) * g (fun j => y (σ (.inr j))) =
      (∫ x in orth ι, f x) * ∫ x in orth κ, g x := by
  rw [← setIntegral_prod_mul, ← Measure.volume_eq_prod, splitE_orth σ,
    ← (splitE_preserving σ).setIntegral_preimage_emb (splitE σ).measurableEmbedding]
  rfl

theorem integrableOn_orth_mul {f : (ι → ℝ) → ℝ} {g : (κ → ℝ) → ℝ} (hf : IntegrableOn f (orth ι))
    (hg : IntegrableOn g (orth κ)) :
    IntegrableOn (fun y => f (fun i => y (σ (.inl i))) * g (fun j => y (σ (.inr j)))) (orth τ) := by
  have h : IntegrableOn (fun z : (ι → ℝ) × (κ → ℝ) => f z.1 * g z.2) (orth ι ×ˢ orth κ) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hf hg
  rw [splitE_orth σ]
  exact ((splitE_preserving σ).integrableOn_comp_preimage (splitE σ).measurableEmbedding).2 h

end Product

/-! ### The two-loop factor with crossed photons -/

/-- The power of a product of three determinants. -/
theorem cpow_three {a c V : ℝ} (ha : 0 < a) (hc : 0 < c) (hV : 0 < V) (d : ℝ) :
    ((a * c * V : ℝ) : ℂ) ^ (-(d : ℂ) / 2) =
      ((a ^ (-(d / 2)) * c ^ (-(d / 2)) * V ^ (-(d / 2)) : ℝ) : ℂ) := by
  have e : -(d : ℂ) / 2 = ((-(d / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [e, ← Complex.ofReal_cpow (by positivity), Real.mul_rpow (by positivity) hV.le,
    Real.mul_rpow ha.le hc.le]

/-- The power of a product of two determinants. -/
theorem cpow_two {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (d : ℝ) :
    ((a * c : ℝ) : ℂ) ^ (-(d : ℂ) / 2) = ((a ^ (-(d / 2)) * c ^ (-(d / 2)) : ℝ) : ℂ) := by
  have e : -(d : ℂ) / 2 = ((-(d / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [e, ← Complex.ofReal_cpow (by positivity), Real.mul_rpow ha.le hc.le]

/-! ### The ultraviolet vertex block and letters built from it -/

variable {d b b₁ b₂ b₃ K : ℝ}

/-- The integrand of an ultraviolet vertex block with two lines of power two. -/
noncomputable def uvW (d b : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  x 0 * x 1 * (vol b x)⁻¹ ^ 3 * vol b x ^ (-(d / 2))

/-- Its value: `b ^ (1 - d / 2) / ((h - 1) h (h + 1) (h + 2))` with `h = d / 2`. -/
noncomputable def uvFix (d b : ℝ) : ℝ :=
  shFix d b / ((d / 2 - 1) * (d / 2) * (d / 2 + 1) * (d / 2 + 2))

theorem uvFix_eq (d b : ℝ) :
    uvFix d b = 16 / ((d - 2) * d * (d + 2) * (d + 4)) * shFix d b := by
  have e : (d / 2 - 1) * (d / 2) * (d / 2 + 1) * (d / 2 + 2) =
      (d - 2) * d * (d + 2) * (d + 4) / 16 := by ring
  rw [uvFix, e, div_div_eq_mul_div]
  ring

theorem uvCert_check : combOk (sharpTab 2) [shP₂] [[([], 1)]] uvP
    [([1], -2), ([2], -1), ([3], 2), ([4], 1)]
    [(0, [([1, 0, 1, 0, 1], 1), ([3, 0, 1, 0, 1], -1)]), (1, [([1, 0, 1], 1), ([2, 0, 1], -1)])]
    [] = true := by
  decide +kernel

/-- **The ultraviolet vertex block converges for `d > 4`, and its value is `uvFix`.** -/
theorem integral_uvW (h4 : 4 < d) (hb : 0 < b) :
    IntegrableOn (uvW d b) (orth (Fin 2)) ∧ ∫ x in orth (Fin 2), uvW d b x = uvFix d b := by
  have hd : ((2 : ℕ) : ℝ) < d / 2 := by push_cast; linarith
  have e : (fun x : Fin 2 → ℝ => (uvP.eval fun j => sharpAt d b j x) * vol b x ^ (-(d / 2))) =
      uvW d b := by
    funext x
    simp [uvP, Mono.eval, sharpAt, line, uvW, div_eq_mul_inv, -inv_pow]
    left; ring
  have hD : CPoly.eval [([1], -2), ([2], -1), ([3], 2), ([4], 1)] (cst d b) =
      (d / 2 - 1) * (d / 2) * (d / 2 + 1) * (d / 2 + 2) := by
    simp [Mono.eval, cst]; ring
  have h0 : (d / 2 - 1) * (d / 2) * (d / 2 + 1) * (d / 2 + 2) ≠ 0 := by
    have : 0 < d / 2 - 1 := by linarith
    positivity
  obtain ⟨h1, h2⟩ := sharp_reduce₂ hd hb uvCert_check (by rw [hD]; exact h0)
  rw [e] at h1
  refine ⟨h1, ?_⟩
  rw [hD] at h2
  have h3 : ∫ x in orth (Fin 2), uvW d b x = (sharpBlock 2 two_pos hd hb).val uvP :=
    congrArg (fun f => ∫ x in orth (Fin 2), f x) e.symm
  rw [h3, h2, uvFix]
  simp [Mono.eval]

/-- The integrand of the Pauli part of the massive one-loop vertex with one line. -/
noncomputable def pauliW (d b : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  x 0 * (4 * (x 0 * (vol b x)⁻¹) - 2 * (d - 2) * (x 0 * (vol b x)⁻¹) ^ 2) * massW d b x

/-- **The Pauli part of the massive one-loop vertex** converges, and its value is `fFix`. -/
theorem integral_pauliW (hd : 0 ≤ d) (hb : 0 < b) :
    IntegrableOn (pauliW d b) (orth (Fin 1)) ∧ ∫ x in orth (Fin 1), pauliW d b x = fFix d b := by
  have e : (fun x : Fin 1 → ℝ => fP.eval ((massBlock 1 hd hb).pt x) * (massBlock 1 hd hb).w x) =
      pauliW d b := by
    funext x
    change (fP.eval fun j => massAt d b j x) * massW d b x = _
    simp [fP, Mono.eval, massAt, line, pauliW, -inv_pow]
    left; ring
  have h : IntegrableOn (fun x : Fin 1 → ℝ => fP.eval ((massBlock 1 hd hb).pt x) *
      (massBlock 1 hd hb).w x) (orth (Fin 1)) := (massBlock 1 hd hb).integrable fP
  rw [e] at h
  refine ⟨h, ?_⟩
  rw [← e]
  exact val_fP hd hb

/-- **Letters with one massive line and two ultraviolet vertex blocks.** The massive factor is
the Pauli part of the vertex. -/
theorem letter_three (h4 : 4 < d) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (σ : Fin 1 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 5) {G : (Fin 5 → ℝ) → ℂ}
    (hG : ∀ y ∈ orth (Fin 5), G y = ((pauliW d b₁ (fun i => y (σ (.inl i))) *
      (uvW d b₂ (fun i => y (σ (.inr (.inl i)))) *
        (K * uvW d b₃ (fun i => y (σ (.inr (.inr i)))))) : ℝ) : ℂ)) :
    IntegrableOn G (orth (Fin 5)) ∧ ∫ y in orth (Fin 5), G y =
      ((K * fFix d b₁ * uvFix d b₂ * uvFix d b₃ : ℝ) : ℂ) := by
  obtain ⟨i1, e1⟩ := integral_pauliW (by linarith : (0 : ℝ) ≤ d) hb₁
  obtain ⟨i2, e2⟩ := integral_uvW h4 hb₂
  obtain ⟨i3, e3⟩ := integral_uvW h4 hb₃
  set f := fun x : Fin 2 ⊕ Fin 2 → ℝ => uvW d b₂ (fun i => x (.inl i)) *
    (K * uvW d b₃ (fun i => x (.inr i))) with hf
  have i4 : IntegrableOn f (orth (Fin 2 ⊕ Fin 2)) :=
    integrableOn_orth_mul (Equiv.refl _) (g := fun x => K * uvW d b₃ x) i2 (i3.const_mul K)
  have e4 : ∫ x in orth (Fin 2 ⊕ Fin 2), f x = uvFix d b₂ * (K * uvFix d b₃) := by
    refine (integral_orth_mul (Equiv.refl _) (uvW d b₂) fun x => K * uvW d b₃ x).trans ?_
    rw [integral_const_mul, e2, e3]
  have i5 := integrableOn_orth_mul σ (f := pauliW d b₁) (g := f) i1 i4
  have e5 := integral_orth_mul σ (pauliW d b₁) f
  refine ⟨IntegrableOn.congr_fun i5.ofReal (fun y hy => (hG y hy).symm) measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth hG, integral_complex_ofReal]
  refine congrArg _ (e5.trans ?_)
  rw [e4, e1]
  ring

/-- **Letters with one ultraviolet vertex block** and a factor `F` in the other three lines. The
value needs no convergence of `F`. -/
theorem letter_two (h4 : 4 < d) (hb : 0 < b) (σ : Fin 3 ⊕ Fin 2 ≃ Fin 5) (F : (Fin 3 → ℝ) → ℝ)
    {G : (Fin 5 → ℝ) → ℂ}
    (hG : ∀ y ∈ orth (Fin 5), G y =
      ((F (fun i => y (σ (.inl i))) * uvW d b (fun i => y (σ (.inr i))) : ℝ) : ℂ)) :
    (IntegrableOn F (orth (Fin 3)) → IntegrableOn G (orth (Fin 5))) ∧
      ∫ y in orth (Fin 5), G y = (((∫ x in orth (Fin 3), F x) * uvFix d b : ℝ) : ℂ) := by
  obtain ⟨i2, e2⟩ := integral_uvW h4 hb
  refine ⟨fun hF => IntegrableOn.congr_fun (integrableOn_orth_mul σ hF i2).ofReal
    (fun y hy => (hG y hy).symm) measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth hG, integral_complex_ofReal]
  exact congrArg _ ((integral_orth_mul σ F (uvW d b)).trans (by rw [e2]))

end QED.ThreeLoopE.GaussLetter
