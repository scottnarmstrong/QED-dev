/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.Products
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Group IV(d): products as rational functions of the scalar products

* `lineU`, `massU`, `shell_union`: the fourteen lines of a union, that is the eleven lines of the
  diagrams for one order of the photons and the three lines `k_j ^ 2 + 1`, with the conditions for
  values;
* `gramU_values`, `gramF_values`: the scalar products are recovered from the variables;
* `val`, `ell`: values of rational functions of the scalar products, and the lines;
* `valueU_eq`, `valueF_eq`: the value of a product on the union or in the family is the value of
  its rational function;
* `bareU_eq_bareAt`: **the eighteen diagrams on the unions and in the families** agree.
-/

@[expose] public section

open Matrix Set MvPolynomial QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.Frac
open QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopB
open QED.FourLoop.LoopC (Mom Term numer map_numer)

namespace QED.FourLoop.LoopD

section Gram

variable {R : Type*} [Field R] [CharZero R] [Algebra ℝ R]

/-- The values of the variables of the family `F` at the scalar products `G`. -/
def valuesF (F : Fin 3) (G : Fin 5 → Fin 5 → R) : Fin 14 → R :=
  ![G 0 0, G 0 0 - 2 * G 0 1 + G 1 1, G 1 1 - 2 * G 1 2 + G 2 2, G 2 2,
    G 0 0 + 2 * G 0 4 + G 4 4 + 1, G 1 1 + 2 * G 1 4 + G 4 4 + 1, G 2 2 + 2 * G 2 4 + G 4 4 + 1,
    G 3 3 + 1, G 0 0 - 2 * G 0 3 + G 3 3 + 1,
    if F = 2 then G 0 0 + G 1 1 + G 2 2 + G 3 3 - 2 * G 0 1 + 2 * G 0 2 - 2 * G 0 3 - 2 * G 1 2 +
      2 * G 1 3 - 2 * G 2 3 + 1 else G 1 1 - 2 * G 1 3 + G 3 3 + 1,
    if F = 1 then G 1 1 + G 2 2 + G 3 3 - 2 * G 1 2 - 2 * G 1 3 + 2 * G 2 3 + 1 else
      G 2 2 - 2 * G 2 3 + G 3 3 + 1, G 1 4, G 3 4, G 0 2]

/-- **The scalar products are recovered** from the variables of the family. -/
theorem gramF_values (F : Fin 3) {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a)
    (h4 : G 4 4 = -1) : gramF F (valuesF F G) = G := by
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
  fin_cases F <;> fin_cases a <;> fin_cases b <;>
    simp [gramF, valuesF, h4, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, h2] <;> ring

/-- The variables of the union at the scalar products `G`. -/
theorem sum_values (F : Fin 3) {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a) (h : Fin 14) :
    ∑ a : Fin 5, ∑ b : Fin 5, algebraMap ℝ R ((formU F).B (toUnion h) a b) * G a b +
      algebraMap ℝ R ((formU F).m (toUnion h)) = valuesF F G h := by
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
  change ∑ a : Fin 5, ∑ b : Fin 5,
    algebraMap ℝ R ((((secU F).var (toUnion h)).mat a b : ℝ) / 2) * G a b +
    algebraMap ℝ R (((secU F).var (toUnion h)).a + ((secU F).var (toUnion h)).b * 1) = _
  fin_cases F <;> fin_cases h <;>
    simp [valuesF, secU, ringRows, toUnion, Sec.var, Var.mat, Fin.sum_univ_five, s0, s1, s2, s3,
      s4, s5, s6, s7, s8, s9, h2] <;> ring

end Gram

/-! ### The lines -/

/-- The coefficients of the lines. -/
def lineU (F : Fin 3) (i : Fin 14) (a : Fin 5) : ℝ := rowU F i a

/-- The constants of the lines. -/
noncomputable def massU (i : Fin 14) : ℝ := if i < 4 then 0 else 1

theorem rowU_eq : ∀ (F : Fin 3) (i : Fin 14) (a : Fin 5),
    ((secU F).var i).u.getD a 0 = rowU F i a ∧ ((secU F).var i).v.getD a 0 = rowU F i a := by
  decide

theorem vec_eq (F : Fin 3) (i : Fin 14) : ((secU F).var i).vec 4 = lineU F i := by
  funext a
  change ((((secU F).var i).u.getD a 0 : ℤ) : ℝ) = _
  rw [(rowU_eq F i a).1, lineU]

theorem mass_eq (F : Fin 3) (i : Fin 14) : (formU F).m (linesU i) = massU i := by
  have h : ∀ (F : Fin 3) (i : Fin 14), ((secU F).var i).a = (if i < 4 then 0 else 1) ∧
      ((secU F).var i).b = 0 := by decide
  change (((secU F).var i).a : ℝ) + ((secU F).var i).b * 1 = _
  rw [(h F i).1, (h F i).2, massU]
  split_ifs <;> simp

theorem shell_union (F : Fin 3) : Frac.Shell (lineU F) massU := by
  have h1 : massU = fun i => (formU F).m (linesU i) := funext fun i => (mass_eq F i).symm
  have h0 : lineU F = fun i : Fin 14 => ((secU F).var i).vec 4 :=
    funext fun i => (vec_eq F i).symm
  rw [h0, h1]
  fin_cases F
  · exact ⟨shellU_zero.shell.onShell zero_le_one,
      shellU_zero.signs_of (by simp), shellU_zero.base⟩
  · exact ⟨shellU_one.shell.onShell zero_le_one,
      shellU_one.signs_of (by simp), shellU_one.base⟩
  · exact ⟨shellU_two.shell.onShell zero_le_one,
      shellU_two.signs_of (by simp), shellU_two.base⟩

/-- The value of a rational function of the scalar products, for one order. -/
noncomputable def val (F : Fin 3) (d : ℝ) : Fld 4 →ₗ[ℝ] ℂ := value (lineU F) massU d

/-- The lines of the union in the field, by their numbers. -/
noncomputable def ell (F : Fin 3) (i : ℕ) : Fld 4 :=
  if h : i < 14 then Frac.line (lineU F) massU ⟨i, h⟩ else 1

theorem ell_eq (F : Fin 3) (i : Fin 14) : ell F i = Frac.line (lineU F) massU i := by
  rw [ell, dite_eq_left i.2]

theorem ell_ne (F : Fin 3) (i : ℕ) : ell F i ≠ 0 := by
  unfold ell
  split_ifs
  · exact line_ne_zero (shell_union F).on _
  · exact one_ne_zero

/-- The product over the lines of a list. -/
theorem prod_powers (F : Fin 3) : ∀ l : List ℕ, (∀ a ∈ l, a < 14) →
    ∏ i : Fin 14, Frac.line (lineU F) massU i ^ (-(l.count i.val : ℤ)) =
      (l.map fun i => (ell F i)⁻¹).prod
  | [], _ => by simp
  | a :: l, h => by
    have ha : a < 14 := h a (by simp)
    have h0 (i : Fin 14) := line_ne_zero (shell_union F).on i
    have e (i : Fin 14) : Frac.line (lineU F) massU i ^ (-((a :: l).count i.val : ℤ)) =
        (if i = ⟨a, ha⟩ then (ell F a)⁻¹ else 1) *
          Frac.line (lineU F) massU i ^ (-(l.count i.val : ℤ)) := by
      by_cases hi : i = ⟨a, ha⟩
      · subst hi
        rw [ite_eq_left rfl, List.count_cons_self, Nat.cast_add, Nat.cast_one, neg_add_rev,
          zpow_add₀ (h0 _), _root_.zpow_neg_one, show ell F a = _ from ell_eq F ⟨a, ha⟩]
      · rw [ite_eq_right hi, one_mul, List.count_cons_of_ne fun e => hi (Fin.ext e.symm)]
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      ite_eq_left (Finset.mem_univ _), prod_powers F l fun b hb => h b (by simp [hb]),
      List.map_cons, List.prod_cons]

theorem map_gramF {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (f : R →ₐ[ℝ] S) (F : Fin 3) (x : Fin 14 → R) (a b : Fin 5) :
    f (gramF F x a b) = gramF F (fun i => f (x i)) a b := by
  have h2 : f 2 = 2 := map_ofNat f 2
  fin_cases F <;> fin_cases a <;> fin_cases b <;> simp [gramF, h2]

instance : CharZero (Fld 4) := charZero_of_injective_ringHom (algebraMap ℝ (Fld 4)).injective

/-- **The rational function of a product**: the numerator and the lines. -/
noncomputable def ratio (F : Fin 3) (d : ℝ) (τ : List (Factor Mom) × Term) : Fld 4 :=
  numer (algebraMap ℝ _ d) 1 Frac.dot τ * (τ.2.den.map fun i => (ell F i)⁻¹).prod

/-- The numerator in the variables of a form becomes the numerator in the field. -/
theorem aeval_numer {K : ℕ} (d : ℝ) (P : Fin 5 → Fin 5 → MvPolynomial (Fin K) ℝ)
    (φ : Fin K → Fld 4) (hP : ∀ a b, aeval φ (P a b) = Frac.dot a b)
    (τ : List (Factor Mom) × Term) :
    aeval φ (numer (C d) 1 P τ) = numer (algebraMap ℝ _ d) 1 Frac.dot τ := by
  refine (map_numer (aeval φ : MvPolynomial (Fin K) ℝ →ₐ[ℝ] Fld 4).toRingHom (C d) 1 P τ).trans ?_
  change numer ((aeval φ : MvPolynomial (Fin K) ℝ →ₐ[ℝ] Fld 4) (C d))
    ((aeval φ : MvPolynomial (Fin K) ℝ →ₐ[ℝ] Fld 4) 1) (fun a b =>
      (aeval φ : MvPolynomial (Fin K) ℝ →ₐ[ℝ] Fld 4) (P a b)) τ = _
  simp only [hP, map_one, algHom_C]

/-- The variables of the union in the field. -/
theorem variable_eq (F : Fin 3) (h : Fin 14) :
    toFld 4 (quadP ((formU F).B (toUnion h)) + C ((formU F).m (toUnion h))) =
      valuesF F Frac.dot h := by
  have hC (r : ℝ) : toFld 4 (C r) = algebraMap ℝ (Fld 4) r := (toFld 4).commutes r
  rw [← sum_values F dot_comm h]
  simp only [quadP, map_add, map_sum, map_mul, hC, Frac.dot]

theorem one_block : |(loopBlock (L := 4) (1 : Matrix (Fin 5) (Fin 5) ℝ)).det| = 1 := by
  rw [loopBlock, submatrix_one _ (Fin.castSucc_injective 4), det_one, abs_one]

theorem fix_one : FixExt (L := 4) (1 : Matrix (Fin 5) (Fin 5) ℝ) :=
  ⟨fun j => one_apply_ne (Fin.castSucc_lt_last j).ne', by rw [one_apply_eq, one_pow]⟩

/-- The matrix of a line. -/
theorem form_line (F : Fin 3) (i : Fin 14) :
    (formU F).B (linesU i) = vecMulVec (lineU F i) (lineU F i) := by
  ext a b
  change (((((secU F).var i).u.getD a 0 * ((secU F).var i).v.getD b 0 +
    ((secU F).var i).v.getD a 0 * ((secU F).var i).u.getD b 0 : ℤ)) : ℝ) / 2 = _
  rw [(rowU_eq F i a).1, (rowU_eq F i a).2, (rowU_eq F i b).1, (rowU_eq F i b).2, vecMulVec_apply,
    lineU, lineU]
  push_cast
  ring

/-- **The value of a product** is the value of its rational function. -/
theorem valueU_eq (F : Fin 3) {d : ℝ} (hd : Irr d) (hd0 : 0 < d)
    {τ : List (Factor Mom) × Term} (hτ : ∀ a ∈ τ.2.den, a < 14) :
    valueU F d τ = val F d (ratio F d τ) := by
  have h1 := polyVal_eq_value (E := formU F) (g := linesU) (f := Function.Embedding.refl _)
    (A := 1) (Q := (formU F).B) (shell_union F) hd hd0 fix_one one_block
    ((secU F).form_symm 4 1) (fun h => by simp) (fun i => form_line F i) (mass_eq F)
    (shell_union F).base (n := fun h => (powersU τ h : ℤ)) (fun b hb => by
      rw [powersU, Nat.cast_eq_zero, List.count_eq_zero]
      exact fun h => hb ⟨⟨b, hτ _ h⟩, rfl⟩) (numer (.C d) 1 (gramU F X) τ)
  have h2 := aeval_numer d (gramU F X)
    (fun h => toFld 4 (quadP ((formU F).B h) + C ((formU F).m h))) (fun a b => by
      rw [gramU, map_gramF]
      simp only [aeval_X, variable_eq]
      exact congrFun (congrFun (gramF_values F dot_comm dot_last) a) b) τ
  rw [valueU, h1, h2, val, ratio]
  exact congrArg (fun x => value (lineU F) massU d (numer _ 1 Frac.dot τ * x))
    (prod_powers F _ hτ)

/-! ### The families -/

/-- The lines of the family in the union. -/
def linesF : Fin 11 ↪ Fin 14 := Fin.castLEEmb (by omega)

/-- The forms of the family are those of the union. -/
theorem family_form : ∀ (F : Fin 3) (h : Fin 14) (a b : Fin 5),
    ((Families.prob.sec F).var h).mat a b = ((secU F).var (toUnion h)).mat a b := by
  decide +kernel

theorem family_mass : ∀ (F : Fin 3) (h : Fin 14), ((Families.prob.sec F).var h).a +
    ((Families.prob.sec F).var h).b = ((secU F).var (toUnion h)).a := by
  decide +kernel

theorem unit_mass : ∀ (F : Fin 3) (h : Fin 17), ((secU F).var h).b = 0 := by decide +kernel

/-- The lines `k₀, k₁ - k₀, k₂, l` span the loop momenta. -/
theorem base_family (F : Fin 3) : ∃ b, IsBase (loopPart (L := 4) (lineU F ∘ linesF)) b := by
  refine ⟨![0, 1, 3, 7], ?_⟩
  have h : ∀ (F : Fin 3) (a b : Fin 4), rowU F (linesF (![0, 1, 3, 7] a)) b.castSucc =
      (![![1, 0, 0, 0], ![-1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] : Fin 4 → Fin 4 → ℤ)
        a b := by decide
  have h2 : (of fun k => loopPart (L := 4) (lineU F ∘ linesF) (![0, 1, 3, 7] k)) =
      !![1, 0, 0, 0; -1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    ext a b
    change ((rowU F (linesF (![0, 1, 3, 7] a)) b.castSucc : ℤ) : ℝ) = _
    rw [h]
    fin_cases a <;> fin_cases b <;> simp
  rw [IsBase, h2]
  simp [det_succ_row_zero, Fin.sum_univ_succ]

theorem powers_high (w : List (Factor Mom)) {h : ℕ} (hh : 10 < h) : powers w h = 0 := by
  have h3 : ¬ (4 ≤ h ∧ h ≤ 6) := by omega
  have h4 : ¬ h ≤ 10 := by omega
  simp only [powers, h3, h4, ite_false]

/-- The powers of a product of the plain diagrams. -/
theorem count_plain (F : Fin 3) (w : List (Factor Mom)) {h : ℕ} (hh : h < 14) :
    (plainTerm F w).2.den.count h = powers w h := by
  interval_cases h <;> simp [plainTerm, powers, List.count_replicate]

theorem den_plain (F : Fin 3) (w : List (Factor Mom)) : ∀ a ∈ (plainTerm F w).2.den, a < 14 := by
  intro a ha
  simp only [plainTerm, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  omega

/-- The lines of the family with the powers of a word. -/
theorem prod_family (F : Fin 3) (w : List (Factor Mom)) :
    ∏ i : Fin 11, Frac.line (lineU F) massU (linesF i) ^ (-(powers w i.val : ℤ)) =
      ((plainTerm F w).2.den.map fun i => (ell F i)⁻¹).prod := by
  rw [← prod_powers F _ (den_plain F w)]
  refine Eq.symm ((Fin.prod_univ_add (a := 11) (b := 3) _).trans ?_)
  have h (i : Fin 3) : Frac.line (lineU F) massU (Fin.natAdd 11 i) ^
      (-((plainTerm F w).2.den.count (Fin.natAdd 11 i).val : ℤ)) = 1 := by
    rw [count_plain F w (Fin.isLt _), powers_high w (by simp only [Fin.val_natAdd]; omega),
      Nat.cast_zero, neg_zero, zpow_zero]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_const_one, mul_one]
  exact Finset.prod_congr rfl fun i _ => by rw [count_plain F w (Fin.isLt _)]; rfl

/-- **The value of a plain diagram in the family** is the value of its rational function. -/
theorem valueF_eq (F : Fin 3) {d : ℝ} (hd : Irr d) (hd0 : 0 < d) (w : List (Factor Mom)) :
    valueF F d w = val F d (ratio F d (plainTerm F w)) := by
  have key (E : GaussForm 4 14) (hB : ∀ h, E.B h = (formU F).B (toUnion h))
      (hm : ∀ h, E.m h = (formU F).m (toUnion h)) :
      E.polyVal (Fin.castAddEmb 3 : Fin 11 ↪ Fin 14) d (-1) (fun h => (powers w h.val : ℤ))
        (numer (C d) 1 (gramF F X) (loopWord F, ⟨1, w, []⟩)) =
          val F d (ratio F d (plainTerm F w)) := by
    have hl (i : Fin 11) : toUnion (Fin.castAddEmb 3 i) = linesU (linesF i) := by
      revert i; decide
    have h1 := polyVal_eq_value (E := E) (g := Fin.castAddEmb 3) (f := linesF)
      (A := 1) (Q := E.B) (shell_union F) hd hd0 fix_one one_block
      (fun h => by rw [hB]; exact (secU F).form_symm 4 1 _) (fun h => by simp)
      (fun i => by rw [hB, hl]; exact form_line F _)
      (fun i => by rw [hm, hl]; exact mass_eq F _)
      (base_family F) (n := fun h => (powers w h.val : ℤ)) (fun b hb => by
        have h : 11 ≤ b.val := by
          by_contra h
          exact hb ⟨⟨b.val, by omega⟩, rfl⟩
        rw [powers_high w (by omega), Nat.cast_zero])
      (numer (C d) 1 (gramF F X) (loopWord F, ⟨1, w, []⟩))
    have h2 := aeval_numer d (gramF F X) (fun h => toFld 4 (quadP (E.B h) + C (E.m h)))
      (fun a b => by
        rw [map_gramF]
        simp only [aeval_X, hB, hm, variable_eq]
        exact congrFun (congrFun (gramF_values F dot_comm dot_last) a) b)
      (loopWord F, ⟨1, w, []⟩)
    rw [h1, h2, val, ratio]
    exact congrArg (fun x => value (lineU F) massU d (numer _ 1 Frac.dot _ * x)) (prod_family F w)
  have hB (h : Fin 14) : (of fun i j : Fin 5 => (((Families.prob.sec F).var h).mat i j : ℝ) / 2) =
      (formU F).B (toUnion h) := by
    ext a b
    exact congrArg (fun z : ℤ => (z : ℝ) / 2) (family_form F h a b)
  have hm (h : Fin 14) : (((Families.prob.sec F).var h).a : ℝ) +
      ((Families.prob.sec F).var h).b * 1 = (formU F).m (toUnion h) := by
    change _ = (((secU F).var (toUnion h)).a : ℝ) + ((secU F).var (toUnion h)).b * 1
    rw [← family_mass, unit_mass]
    push_cast
    ring
  fin_cases F
  · exact key ((Families.prob.sec 0).form 4 1) hB hm
  · exact key ((Families.prob.sec 1).form 4 1) hB hm
  · exact key ((Families.prob.sec 2).form 4 1) hB hm

/-- **The eighteen diagrams** on the unions and in the families have the same value. -/
theorem bareU_eq_bareAt {d : ℝ} (hd : Irr d) (hd0 : 0 < d) : bareU d = bareAt d := by
  have h (F : Fin 3) (w : List (Factor Mom)) : valueU F d (plainTerm F w) = valueF F d w := by
    rw [valueU_eq F hd hd0 (den_plain F w), valueF_eq F hd hd0]
  simp only [bareU, bareAt, h, Finset.mul_sum]

end QED.FourLoop.LoopD

end
