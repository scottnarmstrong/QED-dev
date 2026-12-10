/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleAlphabet
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Rational coefficients on a pole-free scale interval

The coefficients of the photon endpoint are made of polynomial factors
and their reciprocals. Keep denominators as finite products of monic
affine factors so the same alphabet can be used by the radial recurrence.
-/

public section

open Set Polynomial
open scoped BigOperators

namespace QED.ThreeLoopE

/-- A function is rational on the given domain with poles drawn from the finite set. -/
@[expose] def i1RadialRationalOn (S : Finset ℝ) (D : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ P : ℝ[X], ∃ n : ℝ → ℕ, D.EqOn f (fun x => P.eval x / ∏ r ∈ S, (x-r)^n r)

private noncomputable def i1RadialDenPoly (S : Finset ℝ) (n : ℝ → ℕ) : ℝ[X] :=
  ∏ r ∈ S, (X-C r)^n r

private theorem i1RadialDenPoly_eval (S : Finset ℝ) (n : ℝ → ℕ) (x : ℝ) :
    (i1RadialDenPoly S n).eval x = ∏ r ∈ S, (x-r)^n r := by
  simp only [i1RadialDenPoly, eval_prod, eval_pow, eval_sub, eval_X, eval_C]

namespace i1RadialRationalOn

variable {S : Finset ℝ} {D : Set ℝ} {f g : ℝ → ℝ}

/-- Interpret a polynomial as a rational function with denominator one. -/
theorem polynomial (P : ℝ[X]) : i1RadialRationalOn S D (fun x => P.eval x) :=
  ⟨P, fun _ => 0, fun x _ => by simp⟩

/-- A constant is a rational coefficient. -/
theorem constant (c : ℝ) : i1RadialRationalOn S D (fun _ => c) :=
  ⟨C c, fun _ => 0, fun x _ => by simp⟩

/-- The scale coordinate is a rational coefficient. -/
theorem scale : i1RadialRationalOn S D (fun x => x) := by
  simpa only [eval_X] using polynomial (S := S) (D := D) (X : ℝ[X])

/-- Replace a rational coefficient by an equal function on the domain. -/
theorem congr (hf : i1RadialRationalOn S D f) (h : D.EqOn f g) : i1RadialRationalOn S D g := by
  obtain ⟨P,n,e⟩ := hf
  exact ⟨P,n,h.symm.trans e⟩

/-- Negate a rational coefficient by negating its numerator. -/
theorem neg (hf : i1RadialRationalOn S D f) :
    i1RadialRationalOn S D (fun x => -f x) := by
  obtain ⟨P,n,h⟩ := hf
  exact ⟨-P,n,fun x hx => by dsimp only; rw [h hx, eval_neg, neg_div]⟩

/-- Multiplication adds the multiplicities of each pole. -/
theorem mul (hf : i1RadialRationalOn S D f) (hg : i1RadialRationalOn S D g) :
    i1RadialRationalOn S D (fun x => f x * g x) := by
  obtain ⟨P,n,hP⟩ := hf
  obtain ⟨Q,m,hQ⟩ := hg
  refine ⟨P*Q, fun r => n r + m r, fun x hx => ?_⟩
  dsimp only
  rw [hP hx, hQ hx]
  simp only [eval_mul, pow_add, Finset.prod_mul_distrib]
  exact div_mul_div_comm _ _ _ _

/-- Add rational coefficients using their product as a common denominator. -/
theorem add (hD : ∀ x ∈ D, x ∉ S) (hf : i1RadialRationalOn S D f)
    (hg : i1RadialRationalOn S D g) : i1RadialRationalOn S D (fun x => f x + g x) := by
  obtain ⟨P,n,hP⟩ := hf
  obtain ⟨Q,m,hQ⟩ := hg
  refine ⟨P*i1RadialDenPoly S m+Q*i1RadialDenPoly S n, fun r => n r+m r, fun x hx => ?_⟩
  dsimp only
  rw [hP hx, hQ hx]
  simp only [eval_add, eval_mul, i1RadialDenPoly_eval, pow_add, Finset.prod_mul_distrib]
  have hn (k : ℝ → ℕ) : (∏ r ∈ S, (x-r)^k r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero _
      (sub_ne_zero.mpr fun h => hD x hx (h.symm ▸ hr))
  rw [div_add_div _ _ (hn n) (hn m)]
  ring

/-- The reciprocal of an affine root kernel is supported at that root. -/
theorem pole {r : ℝ} (hr : r ∈ S) :
    i1RadialRationalOn S D (fun x => (x-r)⁻¹) := by
  classical
  refine ⟨1, fun q => if q = r then 1 else 0, fun x _ => ?_⟩
  dsimp only
  rw [eval_one, one_div, Finset.prod_eq_single_of_mem r hr]
  · simp
  · intro j _ hj
    simp [hj]

/-- A finite product of rational coefficients stays within the same root set. -/
theorem product {ι : Type*} (T : Finset ι) (G : ι → ℝ → ℝ)
    (h : ∀ i ∈ T, i1RadialRationalOn S D (G i)) :
    i1RadialRationalOn S D (fun x => ∏ i ∈ T, G i x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using constant (S := S) (D := D) 1
  | insert j T hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end i1RadialRationalOn

/-- A factored source polynomial and its reciprocal are rational on a pole-free scale domain. -/
theorem i1ScaleSourceRow_rationalOn (w u v : ℝ) (p : ℝ × List (Fin 30)) (D : Set ℝ) :
    let S := i1ScaleRootSet w u v
    let A := i1ScaleSourceRow w u v p
    i1RadialRationalOn S D (fun x => i1ScaleAffineProduct A x) ∧
      i1RadialRationalOn S D (fun x => (i1ScaleAffineProduct A x)⁻¹) := by
  classical
  let S := i1ScaleRootSet w u v
  let A := i1ScaleSourceRow w u v p
  let R := i1ScaleMonicRow A
  let J : Fin R.2.length → ℝ := fun i => R.2[i.1]
  have hj (i : Fin R.2.length) : J i ∈ S :=
    i1ScaleSourceRow_roots w u v p _ (List.getElem_mem _)
  have he (x : ℝ) : i1ScaleAffineProduct A x = R.1 * ∏ i, (x-J i) :=
    i1ScaleMonicRow_eval A x
  have hP : i1RadialRationalOn S D (fun x => ∏ i, (x-J i)) := by
    refine i1RadialRationalOn.product Finset.univ _ fun i _ => ?_
    exact (i1RadialRationalOn.polynomial (S := S) (D := D) (X - C (J i))).congr
      (fun x _ => by simp)
  have hR : i1RadialRationalOn S D (fun x => ∏ i, (x-J i)⁻¹) :=
    i1RadialRationalOn.product Finset.univ _ fun i _ => i1RadialRationalOn.pole (hj i)
  refine ⟨(i1RadialRationalOn.constant R.1 |>.mul hP).congr (fun x _ => (he x).symm), ?_⟩
  refine (i1RadialRationalOn.constant R.1⁻¹ |>.mul hR).congr ?_
  intro x _
  change R.1⁻¹ * (∏ i, (x-J i)⁻¹) = (i1ScaleAffineProduct A x)⁻¹
  rw [he x, mul_inv, Finset.prod_inv_distrib]


/-- Rational coefficients with given allowed poles form a subring of functions. -/
@[expose] def i1RadialRationalRing (S : Finset ℝ) (D : Set ℝ)
    (hD : ∀ x ∈ D, x ∉ S) : Subring (ℝ → ℝ) where
  carrier := {f | i1RadialRationalOn S D f}
  mul_mem' := fun hf hg => i1RadialRationalOn.mul hf hg
  one_mem' := i1RadialRationalOn.constant 1
  add_mem' := fun hf hg => i1RadialRationalOn.add hD hf hg
  zero_mem' := i1RadialRationalOn.constant 0
  neg_mem' := fun hf => i1RadialRationalOn.neg hf

/-- The source atom product and its reciprocal are rational on a supported scale interval. -/
theorem i1ScaleAtomProduct_rationalOn {u v : ℝ} (hd : u^2-v^2 ≠ 0) (w : ℝ)
    (p : ℝ × List (Fin 30)) (D : Set ℝ) :
    let S := i1ScaleRootSet w u v
    let f (s : ℝ) := i1ScaleAtomProduct (i1ScaleUnitPoint s w u v) p
    i1RadialRationalOn S D f ∧ i1RadialRationalOn S D (fun s => (f s)⁻¹) := by
  obtain ⟨h,hh⟩ := i1ScaleSourceRow_rationalOn w u v p D
  refine ⟨h.congr (fun s _ => i1ScaleSourceRow_eval hd s w p), hh.congr ?_⟩
  intro s _
  exact congrArg Inv.inv (i1ScaleSourceRow_eval hd s w p)

end QED.ThreeLoopE
