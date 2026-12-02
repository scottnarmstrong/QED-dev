/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLRegular
public import QED.Polylog.LiN
import QED.Polylog.HPLShuffle
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Rational polynomial calculation with HPLs for the fourth-order I15 slice

A term stores a rational coefficient, constant factors, a natural power of the
parameter and an HPL word. Multiplication shuffles the words. Combining equal
products preserves their real evaluation on the open parameter interval.
-/

public section

open Real Set QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- The constants occurring in the endpoint calculation. -/
inductive I15Hx4Constant
  | piSq | logTwo | zetaThree | liFourHalf | regular (w : List Letter)
  deriving DecidableEq

/-- Real evaluation of an endpoint constant. -/
@[expose] noncomputable def I15Hx4Constant.value : I15Hx4Constant → ℝ
  | .piSq => π ^ 2
  | .logTwo => log 2
  | .zetaThree => zeta3
  | .liFourHalf => Li 4 (1 / 2)
  | .regular w => hplReg w

private def i15Hx4WordOrder : List Letter → ℕ
  | [] => 0
  | a :: w => 4 * i15Hx4WordOrder w + match a with
    | .zero => 1
    | .one => 2
    | .negOne => 3

private def i15Hx4ConstantOrder : I15Hx4Constant → ℕ
  | .piSq => 0
  | .logTwo => 1
  | .zetaThree => 2
  | .liFourHalf => 3
  | .regular w => 4 + i15Hx4WordOrder w

/-- The monomial of a rational coefficient in the signed-slice calculation. -/
structure I15Hx4Monomial where
  constants : List I15Hx4Constant
  degree : ℕ
  word : List Letter
  deriving DecidableEq

/-- A rational linear combination of monomials. -/
abbrev I15Hx4Polynomial := List (ℚ × I15Hx4Monomial)

/-- Evaluation of a monomial at the parameter. -/
@[expose] noncomputable def I15Hx4Monomial.value (u : ℝ) (m : I15Hx4Monomial) : ℝ :=
  (m.constants.map I15Hx4Constant.value).prod * u ^ m.degree * hpl m.word u

/-- Real evaluation of a rational polynomial in the endpoint constants and HPLs. -/
@[expose] noncomputable def i15Hx4PolyValue (u : ℝ) (p : I15Hx4Polynomial) : ℝ :=
  (p.map fun t => (t.1 : ℝ) * t.2.value u).sum

/-- A rational scalar as a polynomial. -/
@[expose] def i15Hx4PolyRat (r : ℚ) : I15Hx4Polynomial := [(r, ⟨[], 0, []⟩)]

/-- One parameter monomial. -/
def i15Hx4PolyU : I15Hx4Polynomial := [(1, ⟨[], 1, []⟩)]

/-- One HPL word as a polynomial. -/
@[expose] def i15Hx4PolyHpl (w : List Letter) : I15Hx4Polynomial := [(1, ⟨[], 0, w⟩)]

/-- One endpoint constant as a polynomial. -/
def i15Hx4PolyConst (c : I15Hx4Constant) : I15Hx4Polynomial := [(1, ⟨[c], 0, []⟩)]

@[simp] theorem i15Hx4PolyValue_rat (u : ℝ) (r : ℚ) :
    i15Hx4PolyValue u (i15Hx4PolyRat r) = r := by
  simp [i15Hx4PolyValue, i15Hx4PolyRat, I15Hx4Monomial.value]

@[simp] theorem i15Hx4PolyValue_u (u : ℝ) : i15Hx4PolyValue u i15Hx4PolyU = u := by
  simp [i15Hx4PolyValue, i15Hx4PolyU, I15Hx4Monomial.value]

@[simp] theorem i15Hx4PolyValue_hpl (u : ℝ) (w : List Letter) :
    i15Hx4PolyValue u (i15Hx4PolyHpl w) = hpl w u := by
  simp [i15Hx4PolyValue, i15Hx4PolyHpl, I15Hx4Monomial.value]

@[simp] theorem i15Hx4PolyValue_const (u : ℝ) (c : I15Hx4Constant) :
    i15Hx4PolyValue u (i15Hx4PolyConst c) = c.value := by
  simp [i15Hx4PolyValue, i15Hx4PolyConst, I15Hx4Monomial.value]

private def i15Hx4PolyInsert (t : ℚ × I15Hx4Monomial) :
    I15Hx4Polynomial → I15Hx4Polynomial
  | [] => if t.1 = 0 then [] else [t]
  | s :: L =>
    if s.2 = t.2 then
      if t.1 + s.1 = 0 then L else (t.1 + s.1, t.2) :: L
    else s :: i15Hx4PolyInsert t L

/-- Combine a list of products by their monomials. -/
def i15Hx4PolyNormalize (P : I15Hx4Polynomial) : I15Hx4Polynomial :=
  P.foldr i15Hx4PolyInsert []

/-- Evaluation with an arbitrary weight on each monomial. -/
@[expose] noncomputable def i15Hx4PolyLinearValue
    (F : I15Hx4Monomial → ℝ) (P : I15Hx4Polynomial) : ℝ :=
  (P.map fun t => (t.1 : ℝ) * F t.2).sum

private theorem i15Hx4PolyLinearValue_insert (F : I15Hx4Monomial → ℝ) (t : ℚ × I15Hx4Monomial)
    (L : I15Hx4Polynomial) :
    i15Hx4PolyLinearValue F (i15Hx4PolyInsert t L) =
      (t.1 : ℝ) * F t.2 + i15Hx4PolyLinearValue F L := by
  induction L with
  | nil =>
    by_cases hz : t.1 = 0 <;> simp [i15Hx4PolyInsert, i15Hx4PolyLinearValue, hz]
  | cons s L ih =>
    by_cases he : s.2 = t.2
    · by_cases hz : t.1 + s.1 = 0
      · have hz' : (t.1 : ℝ) + (s.1 : ℝ) = 0 := by exact_mod_cast hz
        simp only [i15Hx4PolyInsert, he, ↓reduceIte, hz, i15Hx4PolyLinearValue,
          List.map_cons, List.sum_cons]
        rw [← add_assoc, ← add_mul, hz', zero_mul, zero_add]
      · simp only [i15Hx4PolyInsert, he, ↓reduceIte, ite_eq_right hz, i15Hx4PolyLinearValue,
          List.map_cons, List.sum_cons, Rat.cast_add]
        ring
    · simp only [i15Hx4PolyInsert, ite_eq_right he]
      change (s.1 : ℝ) * F s.2 + i15Hx4PolyLinearValue F (i15Hx4PolyInsert t L) =
        (t.1 : ℝ) * F t.2 + ((s.1 : ℝ) * F s.2 + i15Hx4PolyLinearValue F L)
      rw [ih]
      ring

@[simp] theorem i15Hx4PolyLinearValue_normalize (F : I15Hx4Monomial → ℝ) (P : I15Hx4Polynomial) :
    i15Hx4PolyLinearValue F (i15Hx4PolyNormalize P) = i15Hx4PolyLinearValue F P := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    change i15Hx4PolyLinearValue F (i15Hx4PolyInsert t (i15Hx4PolyNormalize P)) =
      (t.1 : ℝ) * F t.2 + i15Hx4PolyLinearValue F P
    rw [i15Hx4PolyLinearValue_insert, ih]

@[simp] theorem i15Hx4PolyValue_normalize (u : ℝ) (P : I15Hx4Polynomial) :
    i15Hx4PolyValue u (i15Hx4PolyNormalize P) = i15Hx4PolyValue u P :=
  i15Hx4PolyLinearValue_normalize (I15Hx4Monomial.value u) P

/-- Add polynomials and combine like monomials. -/
def i15Hx4PolyAdd (P Q : I15Hx4Polynomial) : I15Hx4Polynomial :=
  i15Hx4PolyNormalize (P ++ Q)

/-- Scale rational coefficients, retaining a normalized polynomial. -/
def i15Hx4PolyScale (r : ℚ) (P : I15Hx4Polynomial) : I15Hx4Polynomial :=
  if r = 0 then [] else P.map (fun t => (r * t.1, t.2))

@[simp] theorem i15Hx4PolyLinearValue_add (F : I15Hx4Monomial → ℝ) (P Q : I15Hx4Polynomial) :
    i15Hx4PolyLinearValue F (i15Hx4PolyAdd P Q) =
      i15Hx4PolyLinearValue F P + i15Hx4PolyLinearValue F Q := by
  rw [i15Hx4PolyAdd, i15Hx4PolyLinearValue_normalize]
  simp only [i15Hx4PolyLinearValue, List.map_append, List.sum_append]

@[simp] theorem i15Hx4PolyLinearValue_scale (F : I15Hx4Monomial → ℝ) (r : ℚ)
    (P : I15Hx4Polynomial) :
    i15Hx4PolyLinearValue F (i15Hx4PolyScale r P) = (r : ℝ) * i15Hx4PolyLinearValue F P := by
  by_cases hr : r = 0
  · simp [i15Hx4PolyScale, i15Hx4PolyLinearValue, hr]
  · simp only [i15Hx4PolyScale, ite_eq_right hr, i15Hx4PolyLinearValue, List.map_map,
      Function.comp_def, Rat.cast_mul, mul_assoc]
    exact List.sum_map_mul_left _ _ _

@[simp] theorem i15Hx4PolyValue_add (u : ℝ) (P Q : I15Hx4Polynomial) :
    i15Hx4PolyValue u (i15Hx4PolyAdd P Q) = i15Hx4PolyValue u P + i15Hx4PolyValue u Q :=
  i15Hx4PolyLinearValue_add (I15Hx4Monomial.value u) P Q

@[simp] theorem i15Hx4PolyValue_scale (u : ℝ) (r : ℚ) (P : I15Hx4Polynomial) :
    i15Hx4PolyValue u (i15Hx4PolyScale r P) = (r : ℝ) * i15Hx4PolyValue u P :=
  i15Hx4PolyLinearValue_scale (I15Hx4Monomial.value u) r P

private def i15Hx4InsertBy {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: L => if le a b then a :: b :: L else b :: i15Hx4InsertBy le a L

private def i15Hx4SortBy {α : Type} (le : α → α → Bool) (L : List α) : List α :=
  L.foldr (i15Hx4InsertBy le) []

private theorem i15Hx4InsertBy_perm {α : Type} (le : α → α → Bool) (a : α) (L : List α) :
    (i15Hx4InsertBy le a L).Perm (a :: L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons b L ih =>
    rw [i15Hx4InsertBy]
    split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap a b L)

private theorem i15Hx4SortBy_perm {α : Type} (le : α → α → Bool) (L : List α) :
    (i15Hx4SortBy le L).Perm L := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons a L ih =>
    change (i15Hx4InsertBy le a (i15Hx4SortBy le L)).Perm (a :: L)
    exact (i15Hx4InsertBy_perm le a _).trans (ih.cons a)

private def i15Hx4PolyTermProduct (t s : ℚ × I15Hx4Monomial) : I15Hx4Polynomial :=
  let cs := i15Hx4SortBy (fun a b => i15Hx4ConstantOrder a ≤ i15Hx4ConstantOrder b)
    (t.2.constants ++ s.2.constants)
  (shuffle t.2.word s.2.word).map
    (fun w => (t.1 * s.1, ⟨cs, t.2.degree + s.2.degree, w⟩))

/-- Multiplication, using the shuffle law for the HPL factors. -/
def i15Hx4PolyMul (P Q : I15Hx4Polynomial) : I15Hx4Polynomial :=
  i15Hx4PolyNormalize (P.flatMap fun t => Q.flatMap (i15Hx4PolyTermProduct t))

private theorem i15Hx4PolyValue_term_mul {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (t s : ℚ × I15Hx4Monomial) :
    i15Hx4PolyValue u (i15Hx4PolyTermProduct t s) =
      ((t.1 : ℝ) * t.2.value u) * ((s.1 : ℝ) * s.2.value u) := by
  have hp := ((i15Hx4SortBy_perm (fun a b => i15Hx4ConstantOrder a ≤ i15Hx4ConstantOrder b)
    (t.2.constants ++ s.2.constants)).map I15Hx4Constant.value).prod_eq
  simp only [List.map_append, List.prod_append] at hp
  let A := (t.1 : ℝ) * (t.2.constants.map I15Hx4Constant.value).prod * u ^ t.2.degree
  let B := (s.1 : ℝ) * (s.2.constants.map I15Hx4Constant.value).prod * u ^ s.2.degree
  calc
    _ = ((shuffle t.2.word s.2.word).map fun w => (A * B) * hpl w u).sum := by
      simp only [i15Hx4PolyTermProduct, i15Hx4PolyValue, List.map_map, Function.comp_def,
        I15Hx4Monomial.value, Rat.cast_mul, hp, pow_add]
      congr 1
      apply List.map_congr_left
      intro w _
      dsimp only [A, B]
      ring
    _ = (A * B) * (hpl t.2.word u * hpl s.2.word u) := by
      rw [List.sum_map_mul_left, hpl_mul_hpl _ _ hu]
    _ = _ := by
      dsimp only [A, B, I15Hx4Monomial.value]
      ring

@[simp] theorem i15Hx4PolyValue_mul {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (P Q : I15Hx4Polynomial) :
    i15Hx4PolyValue u (i15Hx4PolyMul P Q) = i15Hx4PolyValue u P * i15Hx4PolyValue u Q := by
  have h (t : ℚ × I15Hx4Monomial) :
      i15Hx4PolyValue u (Q.flatMap (i15Hx4PolyTermProduct t)) =
        ((t.1 : ℝ) * t.2.value u) * i15Hx4PolyValue u Q := by
    induction Q with
    | nil => simp [i15Hx4PolyValue]
    | cons s Q ih =>
      rw [List.flatMap_cons]
      have he := i15Hx4PolyValue_term_mul hu t s
      simp only [i15Hx4PolyValue, List.map_cons, List.sum_cons, List.map_append,
        List.sum_append] at he ih ⊢
      rw [he, ih, mul_add]
  rw [i15Hx4PolyMul, i15Hx4PolyValue_normalize]
  induction P with
  | nil => simp [i15Hx4PolyValue]
  | cons t P ih =>
    rw [List.flatMap_cons]
    have ht := h t
    simp only [i15Hx4PolyValue, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append] at ht ih ⊢
    rw [ht, ih, add_mul]

/-- Prefix only the HPL part, leaving each polynomial coefficient intact. -/
@[expose] def i15Hx4PolyPrefix (b : Letter) (P : I15Hx4Polynomial) : I15Hx4Polynomial :=
  P.map (fun t => (t.1, {t.2 with word := b :: t.2.word}))

private def i15Hx4ConstantsCompare : List I15Hx4Constant → List I15Hx4Constant → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: w, b :: v =>
    match compare (i15Hx4ConstantOrder a) (i15Hx4ConstantOrder b) with
    | .eq => i15Hx4ConstantsCompare w v
    | ord => ord

/-- Compare normalized sums by sorting their monomials. -/
def i15Hx4PolySort (P : I15Hx4Polynomial) : I15Hx4Polynomial :=
  i15Hx4SortBy (fun a b =>
    let ord := (compare a.2.degree b.2.degree).then
      (compare (i15Hx4WordOrder a.2.word) (i15Hx4WordOrder b.2.word))
    (ord.then (i15Hx4ConstantsCompare a.2.constants b.2.constants)) != .gt) P

@[simp] theorem i15Hx4PolyValue_sort (u : ℝ) (P : I15Hx4Polynomial) :
    i15Hx4PolyValue u (i15Hx4PolySort P) = i15Hx4PolyValue u P := by
  unfold i15Hx4PolySort i15Hx4PolyValue
  exact ((i15Hx4SortBy_perm _ P).map
    fun t : ℚ × I15Hx4Monomial => (t.1 : ℝ) * t.2.value u).sum_eq

/-- A rational polynomial in endpoint constants only. -/
abbrev I15Hx4ConstantPolynomial := List (ℚ × List I15Hx4Constant)

/-- Evaluate a polynomial in endpoint constants. -/
@[expose] noncomputable def i15Hx4ConstantValue (P : I15Hx4ConstantPolynomial) : ℝ :=
  (P.map fun t => (t.1 : ℝ) * (t.2.map I15Hx4Constant.value).prod).sum

/-- Substitute constant polynomials for the HPL words. -/
def i15Hx4PolySubstitute (R : List Letter → I15Hx4ConstantPolynomial)
    (P : I15Hx4Polynomial) : I15Hx4Polynomial :=
  i15Hx4PolyNormalize (P.flatMap fun t => (R t.2.word).map fun s =>
    (t.1 * s.1, ⟨i15Hx4SortBy (fun a b => i15Hx4ConstantOrder a ≤ i15Hx4ConstantOrder b)
      (t.2.constants ++ s.2), t.2.degree, []⟩))

/-- Substitution evaluates each word as the supplied constant, leaving its degree intact. -/
theorem i15Hx4PolyLinearValue_substitute (u : ℝ) (F : List Letter → ℝ)
    (R : List Letter → I15Hx4ConstantPolynomial) (P : I15Hx4Polynomial) :
    i15Hx4PolyLinearValue
        (fun m => (m.constants.map I15Hx4Constant.value).prod * u ^ m.degree * F m.word)
        (i15Hx4PolySubstitute R P) =
      F [] * i15Hx4PolyLinearValue (fun m =>
        (m.constants.map I15Hx4Constant.value).prod * u ^ m.degree *
          i15Hx4ConstantValue (R m.word)) P := by
  rw [i15Hx4PolySubstitute, i15Hx4PolyLinearValue_normalize]
  induction P with
  | nil => simp [i15Hx4PolyLinearValue]
  | cons t P ih =>
    let A := (t.1 : ℝ) * (t.2.constants.map I15Hx4Constant.value).prod * u ^ t.2.degree
    have ht (s : ℚ × List I15Hx4Constant) :
        (↑(t.1 * s.1) : ℝ) * ((i15Hx4SortBy
          (fun a b => i15Hx4ConstantOrder a ≤ i15Hx4ConstantOrder b)
          (t.2.constants ++ s.2)).map
            I15Hx4Constant.value).prod * u ^ t.2.degree * F [] =
          (F [] * A) * ((s.1 : ℝ) * (s.2.map I15Hx4Constant.value).prod) := by
      have hp := ((i15Hx4SortBy_perm (fun a b => i15Hx4ConstantOrder a ≤ i15Hx4ConstantOrder b)
        (t.2.constants ++ s.2)).map
          I15Hx4Constant.value).prod_eq
      rw [hp, List.map_append, List.prod_append, Rat.cast_mul]
      dsimp only [A]
      ring
    simp only [i15Hx4PolyLinearValue, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at ih ⊢
    rw [ih]
    conv_lhs =>
      arg 1
      congr
      arg 1
      ext s
      rw [show (↑(t.1 * s.1) : ℝ) * (_ * u ^ t.2.degree * F []) =
        (F [] * A) * ((s.1 : ℝ) * (s.2.map I15Hx4Constant.value).prod) by
          simpa only [mul_assoc] using ht s]
    rw [List.sum_map_mul_left]
    dsimp only [i15Hx4ConstantValue, A]
    ring

end QED.ThreeLoopD
