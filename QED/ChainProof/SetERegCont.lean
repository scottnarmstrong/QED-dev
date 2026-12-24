/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases

/-!
# Continuity in the dimension of a density integrated over the electron parameters

`tendsto_eInt`: let a density be a monomial times the Gaussian integral `gGauss L e d` times a
polynomial in the means, the covariances and the dimension, for lines `L` with three photon lines
`k₁, k₂, k₃` and electron lines `p + Σ_A k`, `A` nonempty (`RcLines`). Then at fixed positive photon
parameters `a` its integral over the electron parameters `y` is continuous at `d = 4`.

The majorant is uniform for `‖d - 4‖ ≤ 1`. It comes from two estimates.

* `rc_gU_ge`: `a₁ a₂ a₃ ≤ U`, since the electron lines add a positive semidefinite matrix.
* `rc_exponent`: `F / U ≥ 5/9 Σ y - 1/9 Σ a`, from `F / U = max_x (2 v · x - x · M x)` at the point
  `x = (1/3, 1/3, 1/3)`.
-/

public section

open Complex MeasureTheory Filter Topology Matrix
open QED.DimReg.DilVal QED.ThreeLoopE.SetEGauss QED.ChainProof.SetEThree

namespace QED.ChainProof.SetECrossDom

/-- The lines of a family with `n` parameters: photons `kᵢ`, electrons `p + Σ_A k`. -/
@[expose] def RcLines (n : ℕ) (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) : Prop :=
  (∀ i : Fin 9, i.val < 3 → e i = 0 ∧ ∀ a, L i a = if a.val = i.val then 1 else 0) ∧
    ∀ i : Fin 9, 3 ≤ i.val → i.val < n → e i = 1 ∧ 1 ≤ ∑ a, L i a ∧ ∑ a, L i a ≤ 3

instance (n : ℕ) (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) : Decidable (RcLines n L e) := by
  unfold RcLines; infer_instance

/-! ### The two Symanzik polynomials -/

section Symanzik

variable {n : ℕ} {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {β : Fin 9 → ℝ}

private theorem rc_bilin (β : Fin 9 → ℝ) (x z : Fin 3 → ℝ) : x ⬝ᵥ (gMat L β).mulVec z =
    ∑ i, β i * ((∑ a, (L i a : ℝ) * x a) * ∑ a, (L i a : ℝ) * z a) := by
  simp only [dotProduct, mulVec, gMat, of_apply, Fin.sum_univ_three, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem rc_vec (β : Fin 9 → ℝ) (x : Fin 3 → ℝ) : x ⬝ᵥ gVec L e β =
    ∑ i, β i * (e i * ∑ a, (L i a : ℝ) * x a) := by
  simp only [dotProduct, gVec, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem rc_posSemidef (hβ : ∀ i, 0 ≤ β i) : (gMat L β).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    simp only [conjTranspose_apply, star_trivial, gMat, of_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [star_trivial, rc_bilin]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hβ i) (mul_self_nonneg _)

/-- **Lower bound of the first Symanzik polynomial** by the product of the photon parameters. -/
theorem rc_gU_ge (h : RcLines n L e) (hβ : ∀ i, 0 ≤ β i) : β 0 * β 1 * β 2 ≤ gU L β := by
  let G := gMat L fun i => if i.val < 3 then 0 else β i
  have hG : G.PosSemidef := rc_posSemidef fun i => by split_ifs; exacts [le_rfl, hβ i]
  have hs : ∀ a b, G a b = G b a := fun a b => by
    simp only [G, gMat, of_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 := (h.1 0 (by decide)).2
  have h1 := (h.1 1 (by decide)).2
  have h2 := (h.1 2 (by decide)).2
  have hM : ∀ a b, gMat L β a b = G a b + if a = b then ![β 0, β 1, β 2] a else 0 := fun a b => by
    simp only [G, gMat, of_apply]
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_succ, h0, h1, h2] <;> ring
  have hd : ∀ a, 0 ≤ G a a := fun a => hG.diag_nonneg
  have hm : ∀ a b, 0 ≤ G a a * G b b - G a b * G a b := fun a b => by
    have := (hG.submatrix ![a, b]).det_nonneg
    rw [det_fin_two] at this
    simp only [submatrix_apply, cons_val_zero, cons_val_one] at this
    rwa [hs b a] at this
  have hD := hG.det_nonneg
  rw [det_fin_three] at hD
  rw [gU, det_fin_three]
  simp only [hM]
  simp only [Fin.isValue, ite_true, cons_val_zero, cons_val_one, cons_val,
    show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide,
    show ((1 : Fin 3) = 0) = False by decide, show ((1 : Fin 3) = 2) = False by decide,
    show ((2 : Fin 3) = 0) = False by decide, show ((2 : Fin 3) = 1) = False by decide,
    ite_false, add_zero]
  rw [hs 1 0, hs 2 0, hs 2 1] at hD ⊢
  have t0 := mul_nonneg (hβ 0) (hm 1 2)
  have t1 := mul_nonneg (hβ 1) (hm 0 2)
  have t2 := mul_nonneg (hβ 2) (hm 0 1)
  have t3 := mul_nonneg (mul_nonneg (hβ 0) (hβ 1)) (hd 2)
  have t4 := mul_nonneg (mul_nonneg (hβ 0) (hβ 2)) (hd 1)
  have t5 := mul_nonneg (mul_nonneg (hβ 1) (hβ 2)) (hd 0)
  linarith

/-- **Lower bound of the exponent**, linear in the parameters. -/
theorem rc_exponent (h : RcLines n L e) (hβ : ∀ i, 0 ≤ β i) (h0 : ∀ i : Fin 9, n ≤ i.val → β i = 0)
    (hU : 0 < gU L β) :
    ∑ i, β i * (if i.val < 3 then -1 / 9 else 5 / 9) ≤ gF L e β / gU L β := by
  set M := gMat L β with hM
  set v := gVec L e β with hv
  let w : Fin 3 → ℝ := (gU L β)⁻¹ • M.adjugate.mulVec v
  let x : Fin 3 → ℝ := fun _ => 1 / 3
  have hw : M.mulVec w = v := by
    rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul,
      show M.det = gU L β from rfl, inv_mul_cancel₀ hU.ne', one_smul]
  have hF : gF L e β / gU L β = v ⬝ᵥ w := by
    rw [dotProduct_smul, smul_eq_mul, div_eq_inv_mul]; rfl
  have hsym : w ⬝ᵥ M.mulVec x = x ⬝ᵥ v := by
    rw [← hw, hM, rc_bilin, rc_bilin]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpos : 0 ≤ (w - x) ⬝ᵥ M.mulVec (w - x) := by
    rw [hM, rc_bilin]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hβ i) (mul_self_nonneg _)
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hw, hsym, dotProduct_comm w v]
    at hpos
  have h1 : ∑ i, β i * (if i.val < 3 then -1 / 9 else 5 / 9) ≤ 2 * (x ⬝ᵥ v) - x ⬝ᵥ M.mulVec x := by
    rw [hM, hv, rc_bilin, rc_vec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hs : ∑ a, (L i a : ℝ) * x a = ((∑ a, L i a : ℤ) : ℝ) / 3 := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by simp only [x]; ring
    rw [hs]
    rcases lt_or_ge i.val 3 with hi | hi
    · obtain ⟨he, hl⟩ := h.1 i hi
      have hs1 : ∑ a, L i a = 1 := by
        simp only [hl]
        rw [Finset.sum_eq_single ⟨i.val, hi⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext h))
          (by simp)]
        simp
      rw [hs1, he, ite_eq_left hi]
      push_cast
      linarith
    · rw [ite_eq_right (not_lt.2 hi)]
      rcases lt_or_ge i.val n with hn | hn
      · obtain ⟨he, h1, h3⟩ := h.2 i hi hn
        have h1' : (1 : ℝ) ≤ (∑ a, L i a : ℤ) := by exact_mod_cast h1
        have h3' : ((∑ a, L i a : ℤ) : ℝ) ≤ 3 := by exact_mod_cast h3
        rw [he]
        generalize ((∑ a, L i a : ℤ) : ℝ) = s at h1' h3'
        have : 0 ≤ β i * ((s - 1) * (5 - s)) :=
          mul_nonneg (hβ i) (mul_nonneg (by linarith) (by linarith))
        push_cast
        linarith
      · rw [h0 i hn]; simp
  rw [hF]
  linarith

end Symanzik

/-! ### Functions bounded by a power -/

section Bdd

variable {ι : Type*} {w : ι → ℝ}

/-- `g` is bounded by a constant times a power of `w`. -/
private def RcBdd (w : ι → ℝ) (g : ι → ℂ) : Prop :=
  ∃ K : ℝ, ∃ N : ℕ, 0 ≤ K ∧ ∀ x, ‖g x‖ ≤ K * w x ^ N

private theorem RcBdd.const (c : ℂ) : RcBdd w fun _ => c := ⟨‖c‖, 0, norm_nonneg _, by simp⟩

private theorem RcBdd.mul (hw : ∀ x, 1 ≤ w x) {f g : ι → ℂ} (hf : RcBdd w f) (hg : RcBdd w g) :
    RcBdd w fun x => f x * g x := by
  obtain ⟨K, N, hK, h⟩ := hf
  obtain ⟨K', N', hK', h'⟩ := hg
  refine ⟨K * K', N + N', mul_nonneg hK hK', fun x => ?_⟩
  have := one_pos.trans_le (hw x)
  calc _ ≤ (K * w x ^ N) * (K' * w x ^ N') := by
        rw [norm_mul]; exact mul_le_mul (h x) (h' x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem RcBdd.add (hw : ∀ x, 1 ≤ w x) {f g : ι → ℂ} (hf : RcBdd w f) (hg : RcBdd w g) :
    RcBdd w fun x => f x + g x := by
  obtain ⟨K, N, hK, h⟩ := hf
  obtain ⟨K', N', hK', h'⟩ := hg
  refine ⟨K + K', N + N', add_nonneg hK hK', fun x => ?_⟩
  refine (norm_add_le _ _).trans ((add_le_add (h x) (h' x)).trans ?_)
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hw x) (Nat.le_add_right _ _)) hK)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hw x) (Nat.le_add_left _ _)) hK')

private theorem RcBdd.neg {f : ι → ℂ} (hf : RcBdd w f) : RcBdd w fun x => -f x := by
  simpa only [RcBdd, norm_neg] using hf

private theorem RcBdd.sub (hw : ∀ x, 1 ≤ w x) {f g : ι → ℂ} (hf : RcBdd w f) (hg : RcBdd w g) :
    RcBdd w fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hw hg.neg

private theorem RcBdd.sum (hw : ∀ x, 1 ≤ w x) {κ : Type*} (s : Finset κ) {f : κ → ι → ℂ}
    (hf : ∀ k, RcBdd w (f k)) : RcBdd w fun x => ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RcBdd.const (w := w) 0
  | insert k s hk ih => simpa only [Finset.sum_insert hk] using (hf k).add hw ih

private theorem RcBdd.prod (hw : ∀ x, 1 ≤ w x) {κ : Type*} (s : Finset κ) {f : κ → ι → ℂ}
    (hf : ∀ k, RcBdd w (f k)) : RcBdd w fun x => ∏ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RcBdd.const (w := w) 1
  | insert k s hk ih => simpa only [Finset.prod_insert hk] using (hf k).mul hw ih

private theorem RcBdd.pow (hw : ∀ x, 1 ≤ w x) {f : ι → ℂ} (hf : RcBdd w f) (k : ℕ) :
    RcBdd w fun x => f x ^ k := by
  simpa using RcBdd.prod hw (Finset.range k) fun _ => hf

private theorem RcBdd.adjugate (hw : ∀ x, 1 ≤ w x) {M : ι → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ a b, RcBdd w fun x => (M x a b : ℂ)) (a b : Fin 3) :
    RcBdd w fun x => ((M x).adjugate a b : ℂ) := by
  simp only [adjugate_fin_three]
  fin_cases a <;> fin_cases b <;> simp <;>
    repeat first
      | exact h _ _
      | apply RcBdd.add hw
      | apply RcBdd.sub hw
      | apply RcBdd.mul hw
      | apply RcBdd.neg

/-- A property of functions that is stable under sums and products passes to polynomials. -/
private theorem rc_aeval {X : Type*} {p : (X → ℂ) → Prop} (hc : ∀ c : ℂ, p fun _ => c)
    (ha : ∀ f g, p f → p g → p fun x => f x + g x) (hm : ∀ f g, p f → p g → p fun x => f x * g x)
    {κ : Type*} {v : X → κ → ℂ} (hv : ∀ k, p fun x => v x k) (P : MvPolynomial κ ℤ) :
    p fun x => MvPolynomial.aeval (v x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hc c
  | add P Q hP hQ => simpa only [map_add] using ha _ _ hP hQ
  | mul_X P k hP => simpa only [map_mul, MvPolynomial.aeval_X] using hm _ _ hP (hv k)

end Bdd

/-! ### The variables of the numerators -/

section Points

variable (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ)

private theorem rc_continuous_gMat : Continuous fun β : Fin 9 → ℝ => gMat L β :=
  continuous_matrix fun a b => by simp only [gMat, of_apply]; fun_prop

private theorem rc_continuous_gVec : Continuous fun β : Fin 9 → ℝ => gVec L e β := by
  unfold gVec; fun_prop

private theorem rc_continuous_gU : Continuous fun β : Fin 9 → ℝ => gU L β :=
  (rc_continuous_gMat L).matrix_det

private theorem rc_continuous_adj : Continuous fun β : Fin 9 → ℝ => (gMat L β).adjugate :=
  (rc_continuous_gMat L).matrix_adjugate

private theorem rc_measurable_gPt (d : ℂ) (k : Fin 10) :
    Measurable fun β : Fin 9 → ℝ => gPt L e d β k := by
  have hU := (rc_continuous_gU L).measurable
  have hS : ∀ j, Measurable fun β : Fin 9 → ℝ => (gS L e β j : ℂ) := fun j =>
    measurable_ofReal.comp ((((continuous_apply j).comp ((rc_continuous_adj L).matrix_mulVec
      (rc_continuous_gVec L e))).measurable).div hU)
  have hC : ∀ i j, Measurable fun β : Fin 9 → ℝ => (gC L β i j : ℂ) := fun i j =>
    measurable_ofReal.comp ((((rc_continuous_adj L).matrix_elem i j).measurable).div
      (hU.const_mul 2))
  fin_cases k
  exacts [hS 0, hS 1, hS 2, hC 0 0, hC 0 1, hC 0 2, hC 1 1, hC 1 2, hC 2 2, measurable_const]

private theorem rc_measurable_gF : Measurable fun β : Fin 9 → ℝ => gF L e β :=
  ((rc_continuous_gVec L e).dotProduct ((rc_continuous_adj L).matrix_mulVec
    (rc_continuous_gVec L e))).measurable

private theorem rc_bdd_gPt {ι : Type*} {w : ι → ℝ} (hw : ∀ x, 1 ≤ w x) {β : ι → Fin 9 → ℝ}
    (hβ : ∀ i, RcBdd w fun x => (β x i : ℂ)) {d : ι → ℂ} (hd : RcBdd w d) {m : ℝ} (hm : 0 < m)
    (hU : ∀ x, m ≤ gU L (β x)) (k : Fin 10) : RcBdd w fun x => gPt L e (d x) (β x) k := by
  have hM : ∀ a b, RcBdd w fun x => (gMat L (β x) a b : ℂ) := fun a b => by
    simp only [gMat, of_apply, ofReal_sum, ofReal_mul]
    exact .sum hw _ fun i => (hβ i).mul hw (.const _)
  have hV : ∀ a, RcBdd w fun x => (gVec L e (β x) a : ℂ) := fun a => by
    simp only [gVec, ofReal_sum, ofReal_mul]
    exact .sum hw _ fun i => (hβ i).mul hw (.const _)
  have hI : RcBdd w fun x => ((gU L (β x) : ℂ))⁻¹ := ⟨m⁻¹, 0, inv_nonneg.2 hm.le, fun x => by
    rw [norm_inv, norm_real, Real.norm_of_nonneg (hm.le.trans (hU x)), pow_zero, mul_one]
    exact inv_anti₀ hm (hU x)⟩
  have hA := RcBdd.adjugate hw hM
  have hS : ∀ j, RcBdd w fun x => (gS L e (β x) j : ℂ) := fun j => by
    simp only [gS, mulVec, dotProduct, div_eq_mul_inv, ofReal_mul, ofReal_sum, ofReal_inv]
    exact (RcBdd.sum hw _ fun i => (hA j i).mul hw (hV i)).mul hw hI
  have hC : ∀ i j, RcBdd w fun x => (gC L (β x) i j : ℂ) := fun i j => by
    simp only [gC, div_eq_mul_inv, ofReal_mul, ofReal_inv, mul_inv]
    exact (hA i j).mul hw ((RcBdd.const _).mul hw hI)
  fin_cases k
  exacts [hS 0, hS 1, hS 2, hC 0 0, hC 0 1, hC 0 2, hC 1 1, hC 1 2, hC 2 2, hd]

end Points

/-! ### The extension by zero -/

private theorem rc_extT_sum {n : ℕ} (hn : n ≤ 9) (α : Fin n → ℝ) (c : Fin 9 → ℝ) :
    ∑ i, extT α i * c i = ∑ i : Fin n, α i * c (i.castLE hn) :=
  (Fintype.sum_of_injective _ (Fin.castLE_injective hn) _ _ (fun i hi => by
    rw [extT, dite_eq_right fun h => hi ⟨⟨i.val, h⟩, rfl⟩, zero_mul]) fun i => by
      simp [extT]).symm

private theorem rc_measurable_extT {q : ℕ} (a : Fin 3 → ℝ) :
    Measurable fun y : Fin q → ℝ => extT (Fin.append a y) := by
  refine Measurable.of_eval fun i => ?_
  unfold extT
  split_ifs with h
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) (⟨i.val, h⟩ : Fin (3 + q))
    · simp only [Fin.append_left]; exact measurable_const
    · simp only [Fin.append_right]; exact measurable_pi_apply j
  · exact measurable_const

/-! ### Continuity -/

/-- **The integral over the electron parameters is continuous at `d = 4`**, at fixed positive photon
parameters. -/
theorem tendsto_eInt {q : ℕ} (hq : 3 + q ≤ 9) {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ}
    (h : RcLines (3 + q) L e) (k : Fin (3 + q) → ℕ) (P : MvPolynomial (Fin 10) ℤ)
    {f : ℂ → (Fin (3 + q) → ℝ) → ℂ} (hf : ∀ d α, (∀ i, 0 < α i) → f d α =
      (∏ i, (α i : ℂ) ^ k i) * gGauss L e d (extT α) * MvPolynomial.aeval (gPt L e d (extT α)) P)
    {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
    Tendsto (fun d => eInt (f d) a) (𝓝 4) (𝓝 (eInt (f 4) a)) := by
  have ha' := mem_orth.1 ha
  let β : (Fin q → ℝ) → Fin 9 → ℝ := fun y => extT (Fin.append a y)
  have hpos : ∀ y ∈ orth (Fin q), ∀ i, 0 < Fin.append a y i := fun y hy i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact ha' j
    · rw [Fin.append_right]; exact mem_orth.1 hy j
  have hβ0 : ∀ y ∈ orth (Fin q), ∀ i, 0 ≤ β y i := fun y hy i => by
    simp only [β, extT]; split_ifs; exacts [(hpos y hy _).le, le_rfl]
  let m : ℝ := min (a 0 * a 1 * a 2) 1
  have hm : 0 < m := lt_min (mul_pos (mul_pos (ha' 0) (ha' 1)) (ha' 2)) one_pos
  have hU : ∀ y ∈ orth (Fin q), m ≤ gU L (β y) := fun y hy => by
    refine (min_le_left _ _).trans (le_of_eq_of_le ?_ (rc_gU_ge h (hβ0 y hy)))
    have hv : ∀ i : Fin 3, β y (i.castLE (by decide)) = a i := fun i => by
      have hi : i.val < 3 + q := by omega
      simp only [β, extT, Fin.val_castLE, hi, dite_true]
      exact Fin.append_left a y i
    rw [← hv 0, ← hv 1, ← hv 2]
    rfl
  have hF : ∀ y ∈ orth (Fin q), 5 / 9 * ∑ j, y j - 1 / 9 * ∑ i, a i ≤
      gF L e (β y) / gU L (β y) := fun y hy => by
    refine le_of_eq_of_le ?_ (rc_exponent h (hβ0 y hy) (fun i hi => by
      simp only [β, extT, not_lt.2 hi, dite_false]) (hm.trans_le (hU y hy)))
    rw [rc_extT_sum hq, Fin.sum_univ_add]
    have e1 : ∀ i : Fin 3, ((Fin.castAdd q i).castLE hq).val < 3 := fun i => i.2
    have e2 : ∀ j : Fin q, ¬ ((Fin.natAdd 3 j).castLE hq).val < 3 := fun j => by simp
    simp only [Fin.append_left, Fin.append_right, e1, e2, ite_true, ite_false, ← Finset.sum_mul]
    ring
  -- the polynomial part
  let ι := {p : ℂ × (Fin q → ℝ) // ‖p.1 - 4‖ ≤ 1 ∧ p.2 ∈ orth (Fin q)}
  let w : ι → ℝ := fun p => 1 + ∑ j, p.1.2 j
  have hs : ∀ y ∈ orth (Fin q), ∀ j, 0 ≤ y j := fun y hy j => (mem_orth.1 hy j).le
  have hw : ∀ p, 1 ≤ w p := fun p =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hs _ p.2.2 j)
  have hbα : ∀ i, RcBdd w fun p : ι => ((Fin.append a p.1.2 i : ℝ) : ℂ) := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; exact .const _
    · simp only [Fin.append_right]
      refine ⟨1, 1, zero_le_one, fun p => ?_⟩
      rw [norm_real, Real.norm_of_nonneg (hs _ p.2.2 j), one_mul, pow_one]
      exact (Finset.single_le_sum (fun i _ => hs _ p.2.2 i) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hbβ : ∀ i, RcBdd w fun p : ι => (β p.1.2 i : ℂ) := fun i => by
    simp only [β, extT]
    split_ifs
    · exact hbα _
    · exact .const _
  have hbd : RcBdd w fun p : ι => p.1.1 := ⟨5, 0, by norm_num, fun p => by
    have := norm_add_le (p.1.1 - 4) 4
    rw [sub_add_cancel] at this
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [pow_zero]
    linarith [p.2.1]⟩
  obtain ⟨K, N, hK, hB⟩ := (RcBdd.prod hw Finset.univ fun i => (hbα i).pow hw (k i)).mul hw
    (rc_aeval (p := RcBdd w) RcBdd.const (fun _ _ h1 h2 => h1.add hw h2)
      (fun _ _ h1 h2 => h1.mul hw h2) (rc_bdd_gPt L e hw hbβ hbd hm fun p => hU _ p.2.2) P)
  -- the majorant
  let K' : ℝ := K * ((18 / 5) ^ N * N.factorial) * m ^ (-5 / 2 : ℝ) *
    Real.exp (5 / 18 + 1 / 9 * ∑ i, a i)
  have hint : IntegrableOn (fun y : Fin q → ℝ => K' * ∏ j, Real.exp (-(5 / 18) * y j))
      (orth (Fin q)) := by
    refine Integrable.const_mul ?_ _
    rw [orth, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun _ => exp_neg_integrableOn_Ioi 0 (by norm_num)
  have hdom : ∀ d : ℂ, ‖d - 4‖ ≤ 1 → ∀ y ∈ orth (Fin q), ‖f d (Fin.append a y)‖ ≤
      K' * ∏ j, Real.exp (-(5 / 18) * y j) := fun d hd y hy => by
    have hB' := hB ⟨(d, y), hd, hy⟩
    have hUp := hm.trans_le (hU y hy)
    have hre : 3 ≤ d.re ∧ d.re ≤ 5 := by
      have := abs_le.1 ((abs_re_le_norm (d - 4)).trans hd)
      simp only [sub_re, re_ofNat] at this
      constructor <;> linarith [this.1, this.2]
    have hc : ‖(gU L (β y) : ℂ) ^ (-d / 2)‖ ≤ m ^ (-5 / 2 : ℝ) := by
      rw [norm_cpow_eq_rpow_re_of_pos hUp]
      have he : (-d / 2).re = -d.re / 2 := by simp
      rw [he]
      exact (Real.rpow_le_rpow_of_nonpos hm (hU y hy) (by linarith [hre.1])).trans
        (Real.rpow_le_rpow_of_exponent_ge hm (min_le_right _ _) (by linarith [hre.2]))
    set S := ∑ j, y j with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hs y hy j
    have hp : (1 + S) ^ N ≤ (18 / 5) ^ N * N.factorial * Real.exp (5 / 18 * (1 + S)) := by
      have h1 := Real.pow_div_factorial_le_exp (5 / 18 * (1 + S)) (by positivity) N
      rw [div_le_iff₀ (by positivity), mul_pow] at h1
      calc (1 + S) ^ N = (18 / 5) ^ N * ((5 / 18) ^ N * (1 + S) ^ N) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (18 / 5) ^ N * (Real.exp (5 / 18 * (1 + S)) * N.factorial) := by gcongr
        _ = _ := by ring
    have hE : Real.exp (-(gF L e (β y) / gU L (β y))) ≤
        Real.exp (1 / 9 * ∑ i, a i - 5 / 9 * S) := Real.exp_le_exp.2 (by linarith [hF y hy])
    have hprod : ∏ j, Real.exp (-(5 / 18) * y j) = Real.exp (-(5 / 18) * S) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
    rw [hf d _ (hpos y hy), hprod, mul_right_comm, norm_mul, gGauss,
      norm_mul ((gU L (extT (Fin.append a y)) : ℂ) ^ (-d / 2)), norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ (K * (1 + S) ^ N) * (m ^ (-5 / 2 : ℝ) *
          Real.exp (1 / 9 * ∑ i, a i - 5 / 9 * S)) := by
          refine mul_le_mul hB' (mul_le_mul hc hE (Real.exp_pos _).le (by positivity))
            (by positivity) (by positivity)
      _ ≤ (K * ((18 / 5) ^ N * N.factorial * Real.exp (5 / 18 * (1 + S)))) *
          (m ^ (-5 / 2 : ℝ) * Real.exp (1 / 9 * ∑ i, a i - 5 / 9 * S)) := by gcongr
      _ = K * ((18 / 5) ^ N * N.factorial) * m ^ (-5 / 2 : ℝ) *
          (Real.exp (5 / 18 * (1 + S)) * Real.exp (1 / 9 * ∑ i, a i - 5 / 9 * S)) := by ring
      _ = K' * Real.exp (-(5 / 18) * S) := by
          rw [← Real.exp_add]
          simp only [K']
          rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
          congr 2
          ring
  have hball : ∀ᶠ d : ℂ in 𝓝 4, ‖d - 4‖ ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (4 : ℂ) one_pos] with d hd
    rwa [Metric.mem_closedBall, dist_eq_norm] at hd
  have hβm : Measurable β := rc_measurable_extT a
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun d => ?_)
    (hball.mono fun d hd => (ae_restrict_mem measurableSet_orth).mono fun y hy => hdom d hd y hy)
    hint ((ae_restrict_mem measurableSet_orth).mono fun y hy => ?_)
  · have hg : Measurable fun y : Fin q → ℝ => (∏ i, ((Fin.append a y i : ℝ) : ℂ) ^ k i) *
        gGauss L e d (β y) * MvPolynomial.aeval (gPt L e d (β y)) P := by
      refine .mul (.mul (Finset.measurable_fun_prod _ fun i _ => .pow_const ?_ _) ?_) ?_
      · refine measurable_ofReal.comp ?_
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp only [Fin.append_left]; exact measurable_const
        · simp only [Fin.append_right]; exact measurable_pi_apply j
      · have h1 := (rc_continuous_gU L).measurable.comp hβm
        have h2 := (rc_measurable_gF L e).comp hβm
        exact ((measurable_ofReal.comp h1).pow_const _).mul
          (measurable_ofReal.comp (Real.measurable_exp.comp (h2.div h1).neg))
      · exact rc_aeval (p := Measurable) (fun _ => measurable_const) (fun _ _ => .add)
          (fun _ _ => .mul) (fun j => (rc_measurable_gPt L e d j).comp hβm) P
    exact hg.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_orth).mono fun y hy =>
      (hf d _ (hpos y hy)).symm)
  · simp only [hf _ _ (hpos y hy)]
    have hUp : (gU L (β y) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hm.trans_le (hU y hy)).ne'
    have hg : Continuous fun d : ℂ => (∏ i, ((Fin.append a y i : ℝ) : ℂ) ^ k i) *
        gGauss L e d (β y) * MvPolynomial.aeval (gPt L e d (β y)) P := by
      refine .mul (.mul continuous_const (.mul ?_ continuous_const)) ?_
      · exact (continuous_id.neg.div_const 2).const_cpow (.inl hUp)
      · refine rc_aeval (p := Continuous) (fun _ => continuous_const) (fun _ _ => .add)
          (fun _ _ => .mul) (fun j => ?_) P
        fin_cases j
        exacts [continuous_const, continuous_const, continuous_const, continuous_const,
          continuous_const, continuous_const, continuous_const, continuous_const,
          continuous_const, continuous_id]
    exact hg.tendsto 4

end QED.ChainProof.SetECrossDom

end
