/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtDens
import QED.DimReg.OrthantFTC
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Raising the power of one electron line under the electron integral

`gOp_comm`: the insertions of two denominators commute. `gOpPow_succ`: hence an additional power of
one line is one more insertion, applied last; `ctNum_succ` says the same for the numerators of
`SetECtDens`. `eInt_lift`: raising the power of an electron line from `1` to `2` is a total
derivative, so it does not change the integral over the electrons at fixed photon parameters, for
every complex dimension where both integrands are integrable.
-/

public section

open MvPolynomial MeasureTheory QED.DimReg QED.DimReg.DilVal
open QED.ThreeLoopE.SetEGauss QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom

namespace QED.ThreeLoopE.CtLift

variable {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}

/-! ### The insertions commute -/

variable (L e) in
/-- The derivation part of an insertion. -/
noncomputable def der (i : Fin 9) :
    Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ) :=
  ∑ x, gDer L e i x • pderiv x

private theorem coe_sum (D : Fin 10 → Derivation ℤ (MvPolynomial (Fin 10) ℤ)
    (MvPolynomial (Fin 10) ℤ)) (P : MvPolynomial (Fin 10) ℤ) : (∑ x, D x) P = ∑ x, D x P := by
  simp [Fin.sum_univ_succ]

private theorem der_apply (i : Fin 9) (P : MvPolynomial (Fin 10) ℤ) :
    der L e i P = ∑ x, gDer L e i x * pderiv x P := by
  rw [der, coe_sum]; rfl

private theorem gOp_eq (i : Fin 9) (P : MvPolynomial (Fin 10) ℤ) :
    gOp L e i P = gMul L e i * P - der L e i P := by rw [gOp, der_apply]

private theorem der_X (i : Fin 9) (v : Fin 10) : der L e i (X v) = gDer L e i v := by
  rw [der_apply, Finset.sum_eq_single v]
  · simp
  · intro x _ hx; simp [pderiv_X_of_ne hx.symm]
  · simp

private theorem der_C (i : Fin 9) (n : ℤ) : der L e i (C n) = 0 := by simp

private theorem der_S (i : Fin 9) (a : Fin 3) :
    der L e i (gVarS a) = 2 * gLC L i a * (C (e i) - gLS L i) := by
  rw [gVarS, der_X]; fin_cases a <;> rfl

private theorem der_V (i : Fin 9) (a b : Fin 3) :
    der L e i (gVarC a b) = -2 * gLC L i a * gLC L i b := by
  rw [gVarC, der_X]; fin_cases a <;> fin_cases b <;> simp [gDer] <;> ring

/-- The covariance of the momenta of two lines. -/
private noncomputable def cov (L : Fin 9 → Fin 3 → ℤ) (i j : Fin 9) : MvPolynomial (Fin 10) ℤ :=
  ∑ a, C (L j a) * gLC L i a

private theorem cov_comm (i j : Fin 9) : cov L i j = cov L j i := by
  simp only [cov, gLC, gVarC, Fin.sum_univ_three, Matrix.cons_val]; ring

private theorem der_LS (i j : Fin 9) :
    der L e i (gLS L j) = 2 * cov L i j * (C (e i) - gLS L i) := by
  simp only [gLS, cov, Fin.sum_univ_three, map_add, Derivation.leibniz, der_C, der_S, smul_eq_mul]
  ring

private theorem der_LC (i j : Fin 9) (a : Fin 3) :
    der L e i (gLC L j a) = -2 * cov L i j * gLC L i a := by
  simp only [gLC, map_add, Fin.sum_univ_three, Derivation.leibniz, der_C, der_V, smul_eq_mul]
  simp only [cov, gLC, Fin.sum_univ_three]; ring

private theorem der_two (i : Fin 9) (P : MvPolynomial (Fin 10) ℤ) :
    der L e i (2 * P) = 2 * der L e i P := by
  rw [two_mul, map_add, two_mul]

private theorem der_neg_two (i : Fin 9) (P : MvPolynomial (Fin 10) ℤ) :
    der L e i (-2 * P) = -2 * der L e i P := by
  rw [neg_mul, map_neg, der_two, neg_mul]

private theorem der_der (i j : Fin 9) (P : MvPolynomial (Fin 10) ℤ) :
    der L e i (der L e j P) = der L e j (der L e i P) := by
  have hS (i j : Fin 9) (a : Fin 3) : der L e i (der L e j (gVarS a)) =
      -4 * cov L i j * (gLC L i a * (C (e j) - gLS L j) + gLC L j a * (C (e i) - gLS L i)) := by
    rw [der_S, mul_assoc, der_two, Derivation.leibniz, map_sub, der_C, der_LS, der_LC]
    simp only [smul_eq_mul]; ring
  have hV (i j : Fin 9) (a b : Fin 3) : der L e i (der L e j (gVarC a b)) =
      4 * cov L i j * (gLC L i a * gLC L j b + gLC L j a * gLC L i b) := by
    rw [der_V, mul_assoc, der_neg_two, Derivation.leibniz, der_LC, der_LC]
    simp only [smul_eq_mul]; ring
  have hS' (a : Fin 3) : der L e i (der L e j (gVarS a)) = der L e j (der L e i (gVarS a)) := by
    rw [hS, hS, cov_comm]; ring
  have hV' (a b : Fin 3) : der L e i (der L e j (gVarC a b)) =
      der L e j (der L e i (gVarC a b)) := by rw [hV, hV, cov_comm]; ring
  have h : ⁅der L e i, der L e j⁆ = 0 := by
    refine derivation_ext fun v => ?_
    rw [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero]
    fin_cases v
    exacts [hS' 0, hS' 1, hS' 2, hV' 0 0, hV' 0 1, hV' 0 2, hV' 1 1, hV' 1 2, hV' 2 2, by
      change der L e i (der L e j (X 9)) = der L e j (der L e i (X 9))
      rw [der_X, der_X]; simp [gDer]]
  exact sub_eq_zero.1 (by rw [← Derivation.commutator_apply, h, Derivation.zero_apply])

private theorem der_mul' (i j : Fin 9) : der L e i (gMul L e j) = der L e j (gMul L e i) := by
  have h (i j : Fin 9) : der L e i (gMul L e j) = -2 * X 9 * cov L i j ^ 2 +
      4 * cov L i j * (C (e i) - gLS L i) * (C (e j) - gLS L j) := by
    have h9 : der L e i (X 9) = 0 := by rw [der_X]; rfl
    have h1 : der L e i (∑ a, C (L j a) * gLC L j a) = -2 * cov L i j * cov L i j := by
      simp only [Fin.sum_univ_three, map_add, Derivation.leibniz, der_C, der_LC, smul_eq_mul]
      simp only [cov, Fin.sum_univ_three]; ring
    have h2 : der L e i (gLS L j ^ 2) = 2 * gLS L j * der L e i (gLS L j) := by
      rw [pow_two, Derivation.leibniz]; simp only [smul_eq_mul]; ring
    rw [gMul, mul_assoc 2 (C (e j)), map_add, map_sub, Derivation.leibniz, h1, h9, h2, der_two,
      Derivation.leibniz, der_C, der_LS]
    simp only [smul_eq_mul]; ring
  rw [h, h, cov_comm]; ring

/-- **The insertions of two denominators commute.** -/
theorem gOp_comm (i j : Fin 9) (P : MvPolynomial (Fin 10) ℤ) :
    gOp L e i (gOp L e j P) = gOp L e j (gOp L e i P) := by
  simp only [gOp_eq, map_sub, Derivation.leibniz, smul_eq_mul]
  rw [der_der i j, der_mul' i j]; ring

private theorem gOp_foldr (k : Fin 9 → ℕ) (i : Fin 9) (P : MvPolynomial (Fin 10) ℤ) :
    ∀ l : List (Fin 9), l.foldr (fun j g => (gOp L e j)^[k j] g) (gOp L e i P) =
      gOp L e i (l.foldr (fun j g => (gOp L e j)^[k j] g) P)
  | [] => rfl
  | j :: l => by
    rw [List.foldr_cons, List.foldr_cons, gOp_foldr k i P l]
    have h : Function.Commute (gOp L e j) (gOp L e i) := fun Q => gOp_comm j i Q
    exact h.iterate_left (k j) _

/-- **One more power of a line** is one more insertion, applied last. -/
theorem gOpPow_succ (k : Fin 9 → ℕ) (i : Fin 9) :
    gOpPow L e (Function.update k i (k i + 1)) = gOp L e i (gOpPow L e k) := by
  have h (l : List (Fin 9)) (P : MvPolynomial (Fin 10) ℤ) (hl : i ∉ l) :
      l.foldr (fun j g => (gOp L e j)^[Function.update k i (k i + 1) j] g) P =
        l.foldr (fun j g => (gOp L e j)^[k j] g) P := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.mem_cons, not_or] at hl
      rw [List.foldr_cons, List.foldr_cons, ih hl.2, Function.update_of_ne (Ne.symm hl.1)]
  obtain ⟨l, l', hs⟩ := List.append_of_mem (List.mem_finRange i)
  have hn := List.nodup_finRange 9
  rw [hs, List.nodup_append, List.nodup_cons] at hn
  rw [gOpPow, gOpPow, hs, List.foldr_append, List.foldr_append, List.foldr_cons, List.foldr_cons,
    h l' _ hn.2.1.1, h l _ fun hi => hn.2.2 i hi i List.mem_cons_self rfl, Function.update_self,
    Function.iterate_succ_apply', gOp_foldr]

/-- **The numerator of labels with one more power of a line.** -/
theorem ctNum_succ {ν ν' : List ℤ} {T : QED.Algebra.IBPCert.LinComb} (i : Fin 9)
    (h : ∀ t ∈ T, gPow ν' t.1 = Function.update (gPow ν t.1) i (gPow ν t.1 i + 1)) :
    ctNum L e ν' T = gOp L e i (ctNum L e ν T) := by
  have h9 (p : QED.Algebra.IBPCert.Poly) : der L e i (gDim p) = 0 := by
    induction p with
    | nil => simp [gDim]
    | cons a p ih =>
      have h1 : der L e i (X 9) = 0 := by rw [der_X]; rfl
      rw [show gDim (a :: p) = C a + X 9 * gDim p from rfl, map_add, Derivation.leibniz, ih, h1,
        der_C]
      simp
  rw [ctNum, ctNum]
  induction T with
  | nil => simp [gOp_eq]
  | cons t T ih =>
    have h1 := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    have h2 := h t List.mem_cons_self
    rw [List.map_cons, List.sum_cons, h1, h2, gOpPow_succ, List.map_cons, List.sum_cons]
    simp only [gOp_eq, map_add, Derivation.leibniz, h9, der_C, smul_eq_mul]
    ring

/-! ### The total derivative -/

/-- An integrand: a monomial in the parameters, the Gaussian factor and a polynomial. -/
@[expose] noncomputable def term {n : ℕ} (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (k : Fin n → ℕ)
    (P : MvPolynomial (Fin 10) ℤ) (d : ℂ) (α : Fin n → ℝ) : ℂ :=
  (∏ i, (α i : ℂ) ^ k i) * gGauss L e d (extT α) * aeval (gPt L e d (extT α)) P

private theorem append_update {q : ℕ} (a : Fin 3 → ℝ) (y : Fin q → ℝ) (j : Fin q) (t : ℝ) :
    Fin.append a (Function.update y j t) =
      Function.update (Fin.append a y) (Fin.natAdd 3 j) t := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [Fin.append_left, Function.update_of_ne, Fin.append_left]
    exact fun h => by have := congrArg Fin.val h; simp at this; omega
  · rcases eq_or_ne l j with rfl | h
    · simp
    · rw [Fin.append_right, Function.update_of_ne h, Function.update_of_ne, Fin.append_right]
      exact fun h1 => h (Fin.natAdd_injective _ _ h1)

theorem extT_update {q : ℕ} (hq : 3 + q ≤ 9) (a : Fin 3 → ℝ) (y : Fin q → ℝ) (j : Fin q) (t : ℝ) :
    extT (Fin.append a (Function.update y j t)) =
      Function.update (extT (Fin.append a y)) ((Fin.natAdd 3 j).castLE hq) t := by
  rw [append_update]
  funext i
  rcases eq_or_ne i ((Fin.natAdd 3 j).castLE hq) with rfl | hi
  · have h : ((Fin.natAdd 3 j).castLE hq).val < 3 + q := (Fin.natAdd 3 j).2
    rw [Function.update_self, extT, dite_eq_left h]
    exact Function.update_self ..
  · rw [Function.update_of_ne hi, extT, extT]
    split_ifs with h
    · have h2 : (⟨i.val, h⟩ : Fin (3 + q)) ≠ Fin.natAdd 3 j := fun h1 => by
        have h3 := congrArg Fin.val h1
        exact hi (Fin.ext h3)
      rw [Function.update_of_ne h2]
    · rfl

/-- **Raising an electron line from the power `1` to the power `2`** does not change the integral
over the electrons. -/
theorem eInt_lift {q : ℕ} (hq : 3 + q ≤ 9) {k k' : Fin (3 + q) → ℕ} {j : Fin q}
    (hj : k (Fin.natAdd 3 j) = 0) (hk : k' = Function.update k (Fin.natAdd 3 j) 1)
    {P : MvPolynomial (Fin 10) ℤ} {d : ℂ} {a : Fin 3 → ℝ}
    (hU : ∀ y ∈ orth (Fin q), 0 < gU L (extT (Fin.append a y)))
    (h1 : IntegrableOn (fun y => term L e k P d (Fin.append a y)) (orth (Fin q)))
    (h2 : IntegrableOn (fun y => term L e k' (gOp L e ((Fin.natAdd 3 j).castLE hq) P) d
      (Fin.append a y)) (orth (Fin q))) :
    eInt (term L e k' (gOp L e ((Fin.natAdd 3 j).castLE hq) P) d) a =
      eInt (term L e k P d) a := by
  set i := (Fin.natAdd 3 j).castLE hq
  have hm (y : Fin q → ℝ) (t : ℝ) : ∏ l, ((Fin.append a (Function.update y j t) l : ℝ) : ℂ) ^ k l =
      ∏ l, ((Fin.append a y l : ℝ) : ℂ) ^ k l := by
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [append_update]
    rcases eq_or_ne l (Fin.natAdd 3 j) with rfl | hl
    · rw [hj, pow_zero, pow_zero]
    · rw [Function.update_of_ne hl]
  have hm' (y : Fin q → ℝ) : ∏ l, ((Fin.append a y l : ℝ) : ℂ) ^ k' l =
      y j * ∏ l, ((Fin.append a y l : ℝ) : ℂ) ^ k l := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.natAdd 3 j)),
      ← Finset.mul_prod_erase _ (fun l => ((Fin.append a y l : ℝ) : ℂ) ^ k l)
        (Finset.mem_univ (Fin.natAdd 3 j)), hj, hk, Function.update_self, pow_zero, pow_one,
      one_mul, Fin.append_right]
    refine congrArg _ (Finset.prod_congr rfl fun l hl => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have h := integral_posOrthant_eq_zero_of_hasDerivAt j
    (φ := fun y => (y j : ℂ) * term L e k P d (Fin.append a y))
    (φ' := fun y => term L e k P d (Fin.append a y) -
      term L e k' (gOp L e i P) d (Fin.append a y)) (fun y hy => ?_) (h1.sub h2) ?_
  · rw [eInt, eInt]
    exact (sub_eq_zero.1 ((integral_sub h1 h2).symm.trans h)).symm
  · have hβ := hU y hy
    have g := (hasDerivAt_gGauss (e := e) d _ i hβ).fun_mul
      (hasDerivAt_aeval (hasDerivAt_gPt (e := e) d _ i hβ.ne') P)
    have hi : extT (Fin.append a y) i = y j := by
      have h := congrFun (extT_update hq a y j (y j)) i
      rwa [Function.update_eq_self, Function.update_self] at h
    rw [hi] at g
    have g1 := ((hasDerivAt_id' (y j)).ofReal_comp).fun_mul
      (g.const_mul (∏ l, ((Fin.append a y l : ℝ) : ℂ) ^ k l))
    have hu : Function.update (extT (Fin.append a y)) i (y j) = extT (Fin.append a y) := by
      rw [← hi, Function.update_eq_self]
    simp only [term, hm, hm', extT_update hq, Function.update_self]
    simp only [← mul_assoc] at g1 ⊢
    refine g1.congr_deriv ?_
    rw [hu]
    simp only [gOp, map_sub, map_mul, map_sum, aeval_gMul]
    push_cast
    ring
  · refine h1.congr_fun (fun y hy => ?_) measurableSet_orth
    have h0 : (y j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mem_orth.1 hy j).ne'
    simp only [Complex.real_smul, Complex.ofReal_inv]
    rw [inv_mul_cancel_left₀ h0]

end QED.ThreeLoopE.CtLift
