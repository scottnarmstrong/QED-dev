/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.Words
public import QED.FourLoop.LoopC.LineIdentity
public import QED.FourLoop.LoopC.Means
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(c): products as rational functions of the scalar products

* `map_numer`: the numerator after a map of rings;
* `gramU_values`: the scalar products are recovered from the fifteen variables of the union;
* `rowU`, `massU`, `shell_union`: the thirteen lines, with the conditions for values;
* `valueU_eq`: the value of a product is the value of its rational function;
* `isLines`: the lines as functions of the momenta of the words.
-/

@[expose] public section

open Matrix Set MvPolynomial QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.Frac
open QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.FormalTrace

variable {V R S : Type*} [CommRing R] [CommRing S]

theorem map_twoTrace (f : R →+* S) (d : R) (B : V → V → R) (l w : List (Letter V)) :
    f (twoTrace d B l w) = twoTrace (f d) (fun v w => f (B v w)) l w := by
  induction hn : l.length using Nat.strong_induction_on generalizing l w with
  | _ n ih =>
    rcases l with _ | ⟨a, l⟩
    · rw [twoTrace_nil, twoTrace_nil, map_mul, map_ofNat, map_letterTrace]
    · rw [twoTrace_cons, twoTrace_cons, map_neg, map_con]
      refine congrArg _ (con_congr fun z m hm => ?_)
      have hl := length_lt_of_perm hm
      have h (w) := ih m.length (by rw [← hn, List.length_cons]; omega) m w rfl
      rcases a with v | q
      · rcases z with v' | r
        · simp only [pairTwo, map_mul, h]
        · simp only [pairTwo, h]
      · simp only [pairTwo, h]

theorem map_twoWord (f : R →+* S) (d M m : R) (B : V → V → R) (l w : List (Factor V)) :
    f (twoWord d B M m l w) = twoWord (f d) (fun v w => f (B v w)) (f M) (f m) l w := by
  simp only [twoWord, map_ev, map_twoTrace]

end QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC
open QED.FourLoop.LoopB

/-- **The numerator after a map of rings.** -/
theorem map_numer {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d M : R)
    (G : Fin 5 → Fin 5 → R) (τ : List (Factor Mom) × Term) :
    f (numer d M G τ) = numer (f d) (f M) (fun a b => f (G a b)) τ := by
  simp only [numer, map_mul, map_intCast, map_twoWord, map_one, dotOf, map_sum]
  rfl

section Gram

variable {R : Type*} [Field R] [CharZero R] [Algebra ℝ R]

/-- The values of the variables of the union at the scalar products `G`. -/
def valuesU (M : ℝ) (G : Fin 5 → Fin 5 → R) : Fin 15 → R :=
  ![G 0 0, G 0 0 - 2 * G 0 1 + G 1 1, G 1 1, G 3 3, G 0 0 + 2 * G 0 4 + G 4 4 + 1,
    G 1 1 + 2 * G 1 4 + G 4 4 + 1, G 3 3 + 2 * G 3 4 + G 4 4 + 1,
    G 0 0 + 2 * G 0 3 + 2 * G 0 4 + G 3 3 + 2 * G 3 4 + G 4 4 + 1,
    G 1 1 + 2 * G 1 3 + 2 * G 1 4 + G 3 3 + 2 * G 3 4 + G 4 4 + 1,
    G 2 2 + algebraMap ℝ R M ^ 2, G 0 0 + 2 * G 0 2 + G 2 2 + algebraMap ℝ R M ^ 2,
    G 1 1 + 2 * G 1 2 + G 2 2 + algebraMap ℝ R M ^ 2, G 3 3 + 1, G 2 3, G 2 4]

/-- The variables of the union at the scalar products `G`. -/
theorem sum_values (M : ℝ) {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a) (h : Fin 15) :
    ∑ a : Fin 5, ∑ b : Fin 5, algebraMap ℝ R ((formU M).B h a b) * G a b +
      algebraMap ℝ R ((formU M).m h) = valuesU M G h := by
  have s0 := hG 1 0
  have s1 := hG 2 0
  have s2 := hG 3 0
  have s3 := hG 4 0
  have s4 := hG 2 1
  have s5 := hG 3 1
  have s6 := hG 4 1
  have s7 := hG 3 2
  have s8 := hG 4 2
  have s9 := hG 4 3
  have h2 : algebraMap ℝ R 2 = 2 := map_ofNat _ 2
  change ∑ a : Fin 5, ∑ b : Fin 5, algebraMap ℝ R (((Unions.secC.var h).mat a b : ℝ) / 2) * G a b +
    algebraMap ℝ R ((Unions.secC.var h).a + (Unions.secC.var h).b * M ^ 2) = _
  fin_cases h <;>
    simp [valuesU, Unions.secC, Sec.var, Var.mat, Fin.sum_univ_five, s0, s1, s2, s3, s4, s5, s6,
      s7, s8, s9, h2] <;> ring

/-- **The scalar products are recovered** from the variables of the union. -/
theorem gramU_values (M : ℝ) {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a)
    (h4 : G 4 4 = -1) : gramU M (valuesU M G) = G := by
  have s0 := hG 1 0
  have s1 := hG 2 0
  have s2 := hG 3 0
  have s3 := hG 4 0
  have s4 := hG 2 1
  have s5 := hG 3 1
  have s6 := hG 4 1
  have s7 := hG 3 2
  have s8 := hG 4 2
  have s9 := hG 4 3
  have h2 : algebraMap ℝ R 2 = 2 := map_ofNat _ 2
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [gramU, valuesU, h4, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, h2] <;> ring

end Gram

/-! ### The lines -/

/-- The momenta of the lines of the union. -/
def rowU (i : Fin 13) : Mom :=
  ![k₁, k₃ - k₁, k₃, rU, ext + k₁, ext + k₃, ext + rU, ext + (k₁ + rU), ext + (k₃ + rU), lU,
    lU + k₁, lU + k₃, rU] i

/-- The coefficients of the lines. -/
def lineU (i : Fin 13) (a : Fin 5) : ℝ := rowU i a

/-- The constants of the lines. -/
noncomputable def massU (M : ℝ) (i : Fin 13) : ℝ :=
  (Unions.secC.var i).a + (Unions.secC.var i).b * M ^ 2

theorem vec_eq (i : Fin 13) : ((Unions.prob.sec 1).var i).vec 4 = lineU i := by
  funext a
  change ((((Unions.secC.var i).u.getD a 0 : ℤ)) : ℝ) = _
  rw [lineU]
  congr 1
  revert i a
  decide

theorem mass_eq (M : ℝ) (i : Fin 13) : (formU M).m (linesU i) = massU M i := rfl

/-- The constant of a photon line is zero. -/
theorem massU_photon (M : ℝ) {i : Fin 13} (h : i < 4) : massU M i = 0 := by
  have h1 : (Unions.secC.var i).a = 0 ∧ (Unions.secC.var i).b = 0 := by
    revert i; decide
  rw [massU, h1.1, h1.2]; simp

/-- The constant of a line of the electron. -/
theorem massU_electron (M : ℝ) {i : Fin 13} (h : (4 ≤ i ∧ i < 9) ∨ i = 12) : massU M i = 1 := by
  have h1 : (Unions.secC.var i).a = 1 ∧ (Unions.secC.var i).b = 0 := by
    revert i; decide
  rw [massU, h1.1, h1.2]; simp

theorem shell_union {M : ℝ} (hM : 0 < M) : Frac.Shell lineU (massU M) := by
  have h0 : lineU = fun i : Fin 13 => ((Unions.prob.sec 1).var i).vec 4 :=
    funext fun i => (vec_eq i).symm
  have h1 : massU M = fun i => (formU M).m (linesU i) := funext fun i => (mass_eq M i).symm
  rw [h0, h1]
  exact ⟨Unions.shell1.shell.onShell (sq_nonneg M),
    Unions.shell1.signs_of (by simpa using sq_pos_of_pos hM), Unions.shell1.base⟩

/-- The lines of the union in the field, by their numbers. -/
noncomputable def ell (M : ℝ) (i : ℕ) : Fld 4 :=
  if h : i < 13 then line lineU (massU M) ⟨i, h⟩ else 1

theorem ell_eq (M : ℝ) (i : Fin 13) : ell M i = line lineU (massU M) i := by
  rw [ell, dite_eq_left i.2]

/-- The product over the lines of a term. -/
theorem prod_powers {M : ℝ} (hM : 0 < M) : ∀ l : List ℕ, (∀ a ∈ l, a < 13) →
    ∏ i : Fin 13, line lineU (massU M) i ^ (-(l.count i.val : ℤ)) =
      (l.map fun i => (ell M i)⁻¹).prod
  | [], _ => by simp
  | a :: l, h => by
    have ha : a < 13 := h a (by simp)
    have h0 (i : Fin 13) := line_ne_zero (shell_union hM).on i
    have e (i : Fin 13) : line lineU (massU M) i ^ (-((a :: l).count i.val : ℤ)) =
        (if i = ⟨a, ha⟩ then (ell M a)⁻¹ else 1) *
          line lineU (massU M) i ^ (-(l.count i.val : ℤ)) := by
      by_cases hi : i = ⟨a, ha⟩
      · subst hi
        rw [ite_eq_left rfl, List.count_cons_self, Nat.cast_add, Nat.cast_one, neg_add_rev,
          zpow_add₀ (h0 _), _root_.zpow_neg_one, show ell M a = _ from ell_eq M ⟨a, ha⟩]
      · rw [ite_eq_right hi, one_mul, List.count_cons_of_ne fun e => hi (Fin.ext e.symm)]
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      ite_eq_left (Finset.mem_univ _), prod_powers hM l fun b hb => h b (by simp [hb]),
      List.map_cons, List.prod_cons]

theorem map_gramU {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (f : R →ₐ[ℝ] S) (M : ℝ) (x : Fin 15 → R) (a b : Fin 5) :
    f (gramU M x a b) = gramU M (fun i => f (x i)) a b := by
  fin_cases a <;> fin_cases b <;> simp [gramU]

instance : CharZero (Fld 4) := charZero_of_injective_ringHom (algebraMap ℝ (Fld 4)).injective

/-- The variables of the union in the field. -/
theorem variable_eq (M : ℝ) (h : Fin 15) :
    toFld 4 (quadP ((formU M).B h) + C ((formU M).m h)) = valuesU M Frac.dot h := by
  have hC (r : ℝ) : toFld 4 (C r) = algebraMap ℝ (Fld 4) r := (toFld 4).commutes r
  rw [← sum_values M dot_comm h]
  simp only [quadP, map_add, map_sum, map_mul, hC, Frac.dot]

/-- **The value of a product** is the value of its rational function. -/
theorem valueU_eq {d M : ℝ} (hM : 0 < M) (hd : Irr d) (hd0 : 0 < d)
    {τ : List (Factor Mom) × Term} (hτ : ∀ a ∈ τ.2.den, a < 13) : valueU d M τ =
      value lineU (massU M) d (numer (algebraMap ℝ _ d) (algebraMap ℝ _ M) Frac.dot τ *
        (τ.2.den.map fun i => (ell M i)⁻¹).prod) := by
  have h1 := polyVal_eq_value (E := formU M) (g := linesU) (f := Function.Embedding.refl _)
    (A := 1) (Q := (formU M).B) (shell_union hM) hd hd0
    ⟨fun j => one_apply_ne (Fin.castSucc_lt_last j).ne', by rw [one_apply_eq, one_pow]⟩
    (by rw [loopBlock, submatrix_one _ (Fin.castSucc_injective 4), det_one, abs_one])
    ((Unions.prob.sec 1).form_symm 4 (M ^ 2)) (fun h => by simp)
    (fun i => by
      rw [Function.Embedding.refl_apply, ← vec_eq]
      exact Unions.shell1.shell.form_eq i) (mass_eq M) (shell_union hM).base
    (n := fun h => (powers τ h : ℤ)) (fun b hb => by
      rw [powers, Nat.cast_eq_zero, List.count_eq_zero]
      exact fun h => hb ⟨⟨b, hτ _ h⟩, rfl⟩) (numer (.C d) (.C M) (gramU M X) τ)
  rw [valueU, h1]
  congr 1
  · congr 1
    · have h2 := map_numer (aeval fun h => toFld 4 (quadP ((formU M).B h) + C ((formU M).m h)) :
        MvPolynomial (Fin 15) ℝ →ₐ[ℝ] Fld 4).toRingHom (C d) (C M) (gramU M X) τ
      refine h2.trans ?_
      have h3 (r : ℝ) : (aeval fun h => toFld 4 (quadP ((formU M).B h) + C ((formU M).m h)) :
          MvPolynomial (Fin 15) ℝ →ₐ[ℝ] Fld 4) (C r) = algebraMap ℝ (Fld 4) r := by simp
      have h4 : (fun a b => (aeval fun h => toFld 4 (quadP ((formU M).B h) + C ((formU M).m h)) :
          MvPolynomial (Fin 15) ℝ →ₐ[ℝ] Fld 4) (gramU M X a b)) = Frac.dot := by
        funext a b
        rw [map_gramU]
        simp only [aeval_X, variable_eq]
        exact congrFun (congrFun (gramU_values M dot_comm dot_last) a) b
      change numer ((aeval _ : MvPolynomial (Fin 15) ℝ →ₐ[ℝ] Fld 4) (C d))
        ((aeval _ : MvPolynomial (Fin 15) ℝ →ₐ[ℝ] Fld 4) (C M)) (fun a b => (aeval _ :
          MvPolynomial (Fin 15) ℝ →ₐ[ℝ] Fld 4) (gramU M X a b)) τ = _
      rw [h3, h3, h4]
    · exact prod_powers hM _ hτ

/-- The scalar products of the momenta of a line. -/
theorem line_eq_dotV (M : ℝ) (i : Fin 13) : line lineU (massU M) i =
    dotV (rowU i) (rowU i) + algebraMap ℝ (Fld 4) (massU M i) := by
  rw [line_eq, dotV]
  simp only [lineU, map_mul, map_intCast]

end QED.FourLoop.LoopC

end
