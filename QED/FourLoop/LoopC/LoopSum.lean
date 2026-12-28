/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LoopStart
public import QED.FourLoop.SetFour.TraceForms
public import QED.FourLoop.SetFour.TraceRead

/-!
# Group IV(c): the eight traces as polynomials with integer coefficients

* `gramI`, `dotI`: the scalar products as linear forms with integer coefficients in the halves of
  the lines and the three numerators;
* `placeSum`: **the sum of the traces over the words** for each of the eight traces, a polynomial
  in the dimension and the fourteen variables;
* `realHom_placeSum`: at a real dimension it is the sum in `isPlace_iff`, divided by `16`;
* `isPlace_of_eq`: **`IsPlace` for every real dimension from one equality of polynomials with
  integer coefficients**, in the form that the computation gives.
-/

@[expose] public section

open Finset MvPolynomial
open QED.DimReg QED.DimReg.FormalTrace
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Table QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopC

/-! ### Scalar products -/

/-- The coefficients of a sum of monomials with at most one variable; `14` is the constant. -/
def linC (A : Mon) (i : Fin 15) : ℤ := (A.map fun a => if a.2.headD 14 = i.val then a.1 else 0).sum

/-- The coefficients of the scalar products of the five momenta. -/
def gramI (F : Fin 3) (a b : Fin 5) : Fin 15 → ℤ := linC (gramZ F a b)

/-- The scalar products of the five momenta. -/
noncomputable def gramP (F : Fin 3) (a b : Fin 5) : PolyZ := form15 (gramI F a b)

/-- The coefficients of the scalar product of two combinations of the momenta. -/
def dotI (F : Fin 3) (v w : Mom) : Fin 15 → ℤ := ∑ a, ∑ b, (v a * w b) • gramI F a b

theorem dotOf_gramP (F : Fin 3) (v w : Mom) : dotOf (gramP F) v w = form15 (dotI F v w) := by
  simp only [dotI, map_sum, map_smul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [zsmul_eq_mul, Int.cast_mul, gramP]

/-- The variables of the computation. -/
noncomputable def xz (i : ℕ) : PolyZ := if h : i < 14 then X (some ⟨i, h⟩) else 1

theorem realHom_xz (d : ℝ) (i : ℕ) : realHom d (xz i) = xv i := by
  rw [xz, xv]
  split_ifs with h h1
  · exact (eval₂Hom_X' _ _ _).trans (ite_eq_left h1)
  · exact (eval₂Hom_X' _ _ _).trans (ite_eq_right h1)
  · exact map_one _

/-- A sum of monomials with at most one variable is a linear form. -/
theorem form15_linC {A : Mon} (hA : ∀ a ∈ A, a.2 = [] ∨ ∃ i < 14, a.2 = [i]) :
    form15 (linC A) = A.val xz := by
  induction A with
  | nil =>
    have h : linC [] = 0 := rfl
    rw [h, map_zero]; rfl
  | cons a A ih =>
    obtain ⟨i, hi, h2⟩ : ∃ i : Fin 15, a.2.headD 14 = i.val ∧ (a.2.map xz).prod = xz i := by
      rcases hA a (by simp) with h | ⟨i, hi, h⟩
      · exact ⟨14, by rw [h]; rfl, by rw [h]; simp [xz]⟩
      · exact ⟨⟨i, by omega⟩, by rw [h]; rfl, by rw [h]; simp⟩
    have h : linC (a :: A) = a.1 • unitC i + linC A := by
      funext j
      simp only [linC, List.map_cons, List.sum_cons, hi, Pi.add_apply, Pi.smul_apply, unitC,
        Fin.val_inj, eq_comm (a := i), smul_eq_mul, mul_ite, mul_one, mul_zero]
    have h3 : mono15 i = xz i := rfl
    rw [h, map_add, map_smul, form15_unit, h3, ih fun a ha => hA a (by simp [ha]), Mon.val,
      Mon.val, List.map_cons, List.sum_cons, h2, zsmul_eq_mul]

theorem realHom_gramP (d : ℝ) (F : Fin 3) (a b : Fin 5) :
    realHom d (gramP F a b) = gramF F 1 X a b := by
  have h : ∀ F a b, ∀ t ∈ gramZ F a b, t.2 = [] ∨ ∃ i < 14, t.2 = [i] := by decide +kernel
  rw [gramP, gramI, form15_linC (h F a b), gramZ_val, Mon.map_val xz _ (realHom_xz d)]

theorem realHom_dotOf (d : ℝ) (F : Fin 3) (v w : Mom) :
    realHom d (dotOf (gramP F) v w) = dotOf (gramF F 1 X) v w := by
  simp only [dotOf, map_sum, map_mul, map_intCast, realHom_gramP]

/-! ### The sum over the words -/

/-- The coefficient of a word times the lines that are missing. -/
noncomputable def coefP (F : Fin 3) (s : List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) : PolyZ :=
  (s.map fun t => ((missingZ t.1).map xz).prod *
    (t.2.1 * dotsVal (dotOf (gramP F)) (loopVec lF) t.2.2.2)).sum

/-- **The sum of the trace `k` over the words of the closed loop.** -/
noncomputable def placeSum (k : Fin 8) : PolyZ :=
  (loopWords.map fun w => coefP (placeFam k) w.2 *
    wordTrace (X none) (dotOf (gramP (placeFam k))) 1
      ((placeWord k).map (Factor.sub (siteLetter (loopVec lF) w.1)))).sum

theorem realHom_coefP (d : ℝ) (k : Fin 8) {w : List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))}
    (hw : w ∈ loopWords) : 16 * realHom d (coefP (placeFam k) w.2) = loopCoef k w.2 := by
  have h4 : ∀ w ∈ loopWords, ∀ t ∈ w.2, t.1 < 4 := by decide +kernel
  rw [loopCoef, coefP, map_list_sum, List.map_map, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun t ht => ?_)
  have h1 : realHom d ((missingZ t.1).map xz).prod = ((missingZ t.1).map xv).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun i _ => realHom_xz d i)
  have h2 : realHom d (dotsVal (dotOf (gramP (placeFam k))) (loopVec lF) t.2.2.2) =
      dotsVal (placeDot k) (loopVec lF) t.2.2.2 := by
    rw [dotsVal, map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun p _ => realHom_dotOf d _ _ _)
  rw [missing_loop k (h4 w hw t ht), Function.comp_apply, map_mul, map_mul, map_intCast, h1, h2]
  ring

/-- **At a real dimension** the sum over the words is that of `isPlace_iff`. -/
theorem realHom_placeSum (d : ℝ) (k : Fin 8) : 16 * realHom d (placeSum k) =
    (loopWords.map fun w => loopCoef k w.2 * lineTrace k d w.1).sum := by
  rw [placeSum, map_list_sum, List.map_map, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun w hw => ?_)
  have h : realHom d (X none) = C d := eval₂Hom_X' _ _ _
  rw [Function.comp_apply, map_mul, map_wordTrace, map_one, h, ← realHom_coefP d k hw, lineTrace,
    ← mul_assoc]
  congr 2
  funext v w
  exact realHom_dotOf d _ v w

/-! ### The hypothesis for each trace -/

/-- The largest powers of the lines after one factor for each of the lines `8, 9, 10` is left
out. -/
def placeLow (k : Fin 8) (h : Fin 14) : ℕ :=
  placeTop k h - if h = 8 ∨ h = 9 ∨ h = 10 then 1 else 0

/-- The power of two in the reading of a label. -/
def placeA (k : Fin 8) : ℕ := ∑ h : Fin 14, if h.val < 11 then placeLow k h + 6 else 0

theorem listPoly_top (k : Fin 8) (d : ℝ) {L : ℕ →₀ Polynomial ℤ}
    (hL : ∀ κ ∈ L.support, ∀ h : Fin 14, dgt κ h ≤ placeLow k h + 6) :
    listPoly d (placeTop k) L = X 8 * X 9 * X 10 * listPoly d (placeLow k) L := by
  rw [listPoly, listPoly, Finsupp.sum, Finsupp.sum, mul_sum]
  refine sum_congr rfl fun κ hκ => ?_
  have h1 : ∀ k h, placeTop k h = placeLow k h + if h = 8 ∨ h = 9 ∨ h = 10 then 1 else 0 := by
    decide +kernel
  have h2 : mono (placeTop k) κ = (∏ h : Fin 14, X h ^ (if h = 8 ∨ h = 9 ∨ h = 10 then 1 else 0)) *
      mono (placeLow k) κ := by
    rw [mono, mono, ← prod_mul_distrib]
    refine prod_congr rfl fun h _ => ?_
    rw [← pow_add, h1 k h]
    congr 1
    have := hL κ hκ h
    omega
  have h3 : (∏ h : Fin 14, X h ^ (if h = 8 ∨ h = 9 ∨ h = 10 then 1 else 0) :
      MvPolynomial (Fin 14) ℝ) = X 8 * X 9 * X 10 := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
    simp [Fin.ext_iff, mul_assoc]
  rw [h2, h3]
  ring

/-- **The hypothesis for the trace `k` in every dimension**, from an equality of polynomials with
integer coefficients: `T` is the polynomial that the program computes. -/
theorem isPlace_of_eq {k : Fin 8} {T : PolyZ} {L : ℕ →₀ Polynomial ℤ}
    (hT : T * (xz 8 * xz 9 * xz 10) = 2 * placeSum k)
    (h : T = readPoly (fun h : Fin 14 => h.val) (placeA k) (fun h => placeLow k h + 6) L)
    (hL : ∀ κ ∈ L.support, (∀ h : Fin 14, dgt κ h ≤ placeLow k h + 6) ∧
      TraceModel.lineSum κ ≤ placeA k)
    (d : ℝ) : IsPlace k d L := by
  have h2 : (C (1 / 2) * 2 : MvPolynomial (Fin 14) ℝ) = 1 := by
    rw [← map_ofNat (C : ℝ →+* MvPolynomial (Fin 14) ℝ) 2, ← map_mul]; norm_num
  have h3 := realHom_readPoly d (placeA k) (placeLow k) hL
  rw [← h, placeA] at h3
  have h4 : realHom d T = listPoly d (placeLow k) L :=
    mul_left_cancel₀ (by rw [Ne, C_eq_zero]; positivity) h3
  have h5 := congrArg (realHom d) hT
  have e8 : xv 8 = C (1 / 2) * X 8 := rfl
  have e9 : xv 9 = C (1 / 2) * X 9 := rfl
  have e10 : xv 10 = C (1 / 2) * X 10 := rfl
  rw [map_mul, map_mul, map_mul, map_mul, map_ofNat, realHom_xz, realHom_xz, realHom_xz, h4, e8, e9,
    e10] at h5
  rw [isPlace_iff, ← realHom_placeSum, listPoly_top k d fun κ hκ => (hL κ hκ).1]
  linear_combination -8 * h5 + X 8 * X 9 * X 10 * listPoly d (placeLow k) L *
    ((C (1 / 2) * 2) ^ 2 + C (1 / 2) * 2 + 1) * h2

end QED.FourLoop.LoopC

end
