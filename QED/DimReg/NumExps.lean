/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussFace
public import QED.DimReg.PolyJet
public import Mathlib.Algebra.MvPolynomial.Funext
import QED.ChainProof.SetDWardParamGram
import Mathlib.Tactic.LinearCombination

/-!
# The exponents of the two polynomials for forms that are products

The quadratic form of a numerator is a product `u v` of two linear forms, and the form of a line is
a square. By the formula of Cauchy and Binet the two polynomials of such forms are sums over tuples
of variables, where each variable comes with the choice which of its two forms belongs to the rows:

* `two A B q`: the product of the two determinants of a tuple;
* `coeffT A B m q`: the coefficient of a tuple in the second polynomial;
* `mem_support_total`: **each exponent of the sum of the two polynomials is that of a tuple** for
  which `two` or `coeffT` is not `0`;
* `two_perm`, `coeffT_perm`, `two_swap`, `coeffT_swap`: a permutation of the tuple and the exchange
  of the two forms change nothing.
-/

@[expose] public section

open Matrix Finset MvPolynomial QED.DimReg.GaussForm QED.DimReg.PolyJet

namespace QED.DimReg.NumExps

variable {ι : Type*} {M L K : ℕ}

/-- The product of the two determinants of a tuple. -/
noncomputable def two (A B : ι → Fin M → ℝ) (q : Fin M → ι) : ℝ :=
  (of fun k => A (q k)).det * (of fun k => B (q k)).det

/-- The loop parts of vectors. -/
def cut (A : ι → Fin (L + 1) → ℝ) (i : ι) (j : Fin L) : ℝ := A i j.castSucc

/-- The coefficient of a tuple in the second polynomial, up to a factorial. -/
noncomputable def coeffT (A B : ι → Fin (L + 1) → ℝ) (m : ι → ℝ) (q : Fin (L + 1) → ι) : ℝ :=
  ∑ j, m (q j) * two (cut A) (cut B) (q ∘ j.succAbove) - two A B q

theorem two_swap (A B : ι → Fin M → ℝ) (q : Fin M → ι) : two B A q = two A B q := mul_comm _ _

theorem coeffT_swap (A B : ι → Fin (L + 1) → ℝ) (m : ι → ℝ) (q : Fin (L + 1) → ι) :
    coeffT B A m q = coeffT A B m q := by
  simp only [coeffT, two_swap A B, two_swap (cut A) (cut B)]

theorem two_congr {κ : Type*} {A B : ι → Fin M → ℝ} {A' B' : κ → Fin M → ℝ} {q : Fin M → ι}
    {q' : Fin M → κ} (hA : ∀ k, A (q k) = A' (q' k)) (hB : ∀ k, B (q k) = B' (q' k)) :
    two A B q = two A' B' q' := by
  simp only [two, hA, hB]

theorem coeffT_congr {κ : Type*} {A B : ι → Fin (L + 1) → ℝ} {A' B' : κ → Fin (L + 1) → ℝ}
    {m : ι → ℝ} {m' : κ → ℝ} {q : Fin (L + 1) → ι} {q' : Fin (L + 1) → κ}
    (hA : ∀ k, A (q k) = A' (q' k)) (hB : ∀ k, B (q k) = B' (q' k))
    (hm : ∀ k, m (q k) = m' (q' k)) : coeffT A B m q = coeffT A' B' m' q' := by
  rw [coeffT, coeffT, two_congr hA hB]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [hm, two_congr (A' := cut A') (B' := cut B') (q' := q' ∘ j.succAbove)
    (fun k => funext fun c => congrFun (hA _) _) fun k => funext fun c => congrFun (hB _) _]

/-- The coefficient is affine in the constants. -/
theorem coeffT_affine (A B : ι → Fin (L + 1) → ℝ) (a b : ι → ℝ) (t : ℝ) (q : Fin (L + 1) → ι) :
    coeffT A B (fun i => a i + b i * t) q =
      coeffT A B a q + t * (coeffT A B b q + two A B q) := by
  simp only [coeffT, sub_add_cancel, add_mul, sum_add_distrib, mul_sum]
  rw [add_sub_right_comm]
  exact congrArg _ (sum_congr rfl fun j _ => by ring)

theorem two_perm (A B : ι → Fin M → ℝ) (q : Fin M → ι) (σ : Equiv.Perm (Fin M)) :
    two A B (q ∘ σ) = two A B q := by
  have h1 (A : ι → Fin M → ℝ) : (of fun k => A ((q ∘ σ) k)).det =
      (Equiv.Perm.sign σ : ℤ) * (of fun k => A (q k)).det := by
    rw [← det_permute]
    rfl
  have h2 : ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [two, h1, h1, two]
  linear_combination (of fun k => A (q k)).det * (of fun k => B (q k)).det * h2

/-- A permutation of a tuple permutes the subtuples without one element. -/
theorem exists_succAbove_perm (σ : Equiv.Perm (Fin (L + 1))) (j : Fin (L + 1)) :
    ∃ e : Equiv.Perm (Fin L), ∀ k, σ (j.succAbove k) = (σ j).succAbove (e k) := by
  have h1 (k : Fin L) : ∃ l, (σ j).succAbove l = σ (j.succAbove k) :=
    Fin.exists_succAbove_eq fun h => Fin.succAbove_ne j k (σ.injective h)
  choose τ hτ using h1
  have hinj : Function.Injective τ := fun a b h => by
    have h2 := hτ a
    rw [h, hτ b] at h2
    exact (Fin.succAbove_right_injective (σ.injective h2)).symm
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj), fun k => (hτ k).symm⟩

theorem coeffT_perm (A B : ι → Fin (L + 1) → ℝ) (m : ι → ℝ) (q : Fin (L + 1) → ι)
    (σ : Equiv.Perm (Fin (L + 1))) : coeffT A B m (q ∘ σ) = coeffT A B m q := by
  rw [coeffT, coeffT, two_perm]
  congr 1
  refine Eq.trans (sum_congr rfl fun j _ => ?_)
    (Equiv.sum_comp σ fun j => m (q j) * two (cut A) (cut B) (q ∘ j.succAbove))
  obtain ⟨e, he⟩ := exists_succAbove_perm σ j
  have h1 : (q ∘ σ) ∘ j.succAbove = (q ∘ (σ j).succAbove) ∘ e := funext fun k => by simp [he]
  rw [h1, two_perm]
  rfl

/-! ### The two polynomials as sums over tuples -/

variable [Fintype ι]

theorem factorial_mul_det (A B : ι → Fin M → ℝ) (x : ι → ℝ) :
    (M.factorial : ℝ) * (∑ i, x i • vecMulVec (A i) (B i)).det =
      ∑ q : Fin M → ι, (∏ k, x (q k)) * two A B q := by
  have h := QED.ChainProof.SetDWard.sd_factorial_det_weightedGram x (of A) (of B)
  rw [Fintype.card_fin] at h
  have h1 : QED.ChainProof.SetDWard.sdWeightedGram x (of A) (of B) =
      ∑ i, x i • vecMulVec (A i) (B i) := by
    ext a c
    simp only [QED.ChainProof.SetDWard.sdWeightedGram, of_apply, Matrix.sum_apply,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [← h1, h]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_assoc]
  rfl

/-- The second polynomial as a sum over tuples. -/
theorem factorial_mul_phi (A B : ι → Fin (L + 1) → ℝ) (m x : ι → ℝ) :
    ((L + 1).factorial : ℝ) * ((∑ i, x i • vecMulVec (cut A i) (cut B i)).det *
      ∑ i, x i * m i - (∑ i, x i • vecMulVec (A i) (B i)).det) =
        ∑ q : Fin (L + 1) → ι, (∏ k, x (q k)) * coeffT A B m q := by
  have h1 (j : Fin (L + 1)) :
      (L.factorial : ℝ) * ((∑ i, x i • vecMulVec (cut A i) (cut B i)).det *
        ∑ i, x i * m i) = ∑ q : Fin (L + 1) → ι,
          (∏ k, x (q k)) * (m (q j) * two (cut A) (cut B) (q ∘ j.succAbove)) := by
    rw [← mul_assoc, factorial_mul_det, mul_comm, sum_mul_sum, ← Fintype.sum_prod_type',
      ← (Fin.insertNthEquiv (fun _ => ι) j).sum_comp]
    refine sum_congr rfl fun p _ => ?_
    have h2 : (Fin.insertNthEquiv (fun _ => ι) j p : Fin (L + 1) → ι) ∘ j.succAbove =
        p.2 := by
      funext k
      simp [Fin.insertNthEquiv]
    have h3 : (Fin.insertNthEquiv (fun _ => ι) j p : Fin (L + 1) → ι) j = p.1 := by
      simp [Fin.insertNthEquiv]
    rw [h2, h3, Fin.prod_univ_succAbove _ j, h3]
    have h4 (k : Fin L) : (Fin.insertNthEquiv (fun _ => ι) j p : Fin (L + 1) → ι)
        (j.succAbove k) = p.2 k := congrFun h2 k
    simp only [h4]
    ring
  rw [mul_sub, factorial_mul_det, Nat.factorial_succ]
  push_cast
  have h2 : ((L : ℝ) + 1) * (L.factorial * ((∑ i, x i • vecMulVec (cut A i) (cut B i)).det *
      ∑ i, x i * m i)) = ∑ q : Fin (L + 1) → ι, ∑ j,
        (∏ k, x (q k)) * (m (q j) * two (cut A) (cut B) (q ∘ j.succAbove)) := by
    rw [sum_comm, ← sum_congr rfl fun j _ => h1 j, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [mul_assoc, h2, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [coeffT, mul_sub, mul_sum]

/-! ### Exponents -/

/-- The exponent of a tuple. -/
noncomputable def expT (π : ι → Fin K) (q : Fin M → ι) : Fin K →₀ ℕ :=
  ∑ k, Finsupp.single (π (q k)) 1

/-- A polynomial that is a sum over tuples has only the exponents of the tuples whose coefficient is
not `0`. -/
theorem exists_of_mem_support {P : MvPolynomial (Fin K) ℝ} {π : ι → Fin K}
    {c : ℝ} (hc : c ≠ 0) {w : (Fin M → ι) → ℝ}
    (h : ∀ y : Fin K → ℝ, c * eval y P = ∑ q : Fin M → ι, (∏ k, y (π (q k))) * w q)
    {β : Fin K →₀ ℕ} (hβ : β ∈ P.support) : ∃ q, w q ≠ 0 ∧ β = expT π q := by
  classical
  have h1 : C c * P = ∑ q : Fin M → ι, monomial (expT π q) (w q) := by
    refine MvPolynomial.funext fun y => ?_
    rw [map_mul, eval_C, h, map_sum]
    refine sum_congr rfl fun q _ => ?_
    have h2 : monomial (expT π q) (w q) = C (w q) * ∏ k, X (π (q k)) := by
      rw [← mul_one (w q), ← C_mul_monomial, expT, monomial_sum_one, mul_one]
      rfl
    rw [h2, map_mul, eval_C, map_prod, mul_comm]
    simp only [eval_X]
  have h2 : (C c * P).coeff β ≠ 0 := by
    rw [coeff_C_mul]
    exact mul_ne_zero hc (mem_support_iff.1 hβ)
  rw [h1, coeff_sum] at h2
  obtain ⟨q, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  rw [coeff_monomial] at h3
  split_ifs at h3 with h4
  · exact ⟨q, h3, h4.symm⟩
  · exact absurd rfl h3

/-- The first or the second form of a variable. -/
def side (o : Bool) (u v : Fin K → Fin (L + 1) → ℝ) (i : Fin K × Bool) : Fin (L + 1) → ℝ :=
  bif i.2 == o then u i.1 else v i.1

/-- **The exponents of the sum of the two polynomials.** The form of each variable is a product of
two linear forms. -/
theorem mem_support_total {E : GaussForm L K} {u v : Fin K → Fin (L + 1) → ℝ}
    (hB : ∀ h i j, E.B h i j = (u h i * v h j + v h i * u h j) / 2) {β : Fin K →₀ ℕ}
    (hβ : β ∈ (total E.polyU (E.phi (-1))).support) :
    (∃ q : Fin L → Fin K × Bool, two (cut (side true u v)) (cut (side false u v)) q ≠ 0 ∧
        β = expT Prod.fst q) ∨
      ∃ q : Fin (L + 1) → Fin K × Bool,
        coeffT (side true u v) (side false u v) (fun i => E.m i.1) q ≠ 0 ∧
          β = expT Prod.fst q := by
  let A := side true u v
  let B := side false u v
  have hQ (y : Fin K → ℝ) : E.Q y = ∑ i : Fin K × Bool, (y i.1 / 2) • vecMulVec (A i) (B i) := by
    ext a c
    rw [Fintype.sum_prod_type]
    simp only [GaussForm.Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool,
      Matrix.add_apply, vecMulVec_apply, hB, A, B, side]
    refine sum_congr rfl fun h _ => ?_
    simp only [beq_self_eq_true, Bool.cond_true, show (true == false) = false from rfl,
      show (false == true) = false from rfl, Bool.cond_false]
    ring
  have hU (y : Fin K → ℝ) : loopBlock (E.Q y) =
      ∑ i : Fin K × Bool, (y i.1 / 2) • vecMulVec (cut A i) (cut B i) := by
    rw [hQ]
    ext a c
    simp only [loopBlock, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      cut]
  have hm (y : Fin K → ℝ) : ∑ h, E.m h * y h = ∑ i : Fin K × Bool, y i.1 / 2 * E.m i.1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    exact sum_congr rfl fun h _ => by ring
  have hp {M : ℕ} (y : Fin K → ℝ) (q : Fin M → Fin K × Bool) :
      ∏ k, y (q k).1 / 2 = (∏ k, y (q k).1) * (1 / 2) ^ M := by
    simp only [div_eq_mul_inv, one_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have h2 (M : ℕ) : ((1 : ℝ) / 2) ^ M ≠ 0 := by positivity
  rw [total, mem_support_iff, coeff_map, AddMonoidAlgebra.coeff_add] at hβ
  have h3 : E.polyU.coeff β + (E.phi (-1)).coeff β ≠ 0 := fun h =>
    hβ ((congrArg Complex.ofRealHom h).trans (map_zero _))
  by_cases h4 : E.polyU.coeff β = 0
  · rw [h4, zero_add] at h3
    obtain ⟨q, h5, h6⟩ := exists_of_mem_support (π := Prod.fst) (M := L + 1)
      (c := ((L + 1).factorial : ℝ)) (by positivity)
      (w := fun q => (1 / 2) ^ (L + 1) * coeffT A B (fun i => E.m i.1) q) (fun y => by
        rw [eval_phi, eval_polyU, eval_polyV, hU, hm, hQ, neg_one_mul, ← sub_eq_add_neg,
          factorial_mul_phi]
        exact sum_congr rfl fun q _ => by rw [hp]; ring) (mem_support_iff.2 h3)
    exact .inr ⟨q, right_ne_zero_of_mul h5, h6⟩
  · obtain ⟨q, h5, h6⟩ := exists_of_mem_support (π := Prod.fst) (M := L)
      (c := (L.factorial : ℝ)) (by positivity)
      (w := fun q => (1 / 2) ^ L * two (cut A) (cut B) q) (fun y => by
        rw [eval_polyU, hU, factorial_mul_det]
        exact sum_congr rfl fun q _ => by rw [hp]; ring) (mem_support_iff.2 h4)
    exact .inl ⟨q, right_ne_zero_of_mul h5, h6⟩

end QED.DimReg.NumExps

end
