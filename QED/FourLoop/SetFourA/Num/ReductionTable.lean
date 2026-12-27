/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Statement
public import QED.FourLoop.SetFourA.Num.ReductionMoment

/-!
# The table of the closed form and the certificates

The coefficients of the five functions in `integral_rootFun` and `integral_angleFun`, at the
squared sides `r² s, s, (1 + r h) s` in the six orders, are the entries of the table up to
monomials in `r`, `s`, `1 + r h`. These are thirty identities of polynomials in `r, h, s`, the
variables `0, 1, 2`.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

/-! ### The coefficients at other squared sides -/

/-- A sparse polynomial at an expression. -/
def sparseE {α : Type} (f : α → Expr) (x : Expr) : Sparse α → Expr
  | [] => int 0
  | (g, q) :: l => (f q + sparseE f x l) * x ^ g

/-- A polynomial in three variables at three expressions. -/
def polyE (A B C : Expr) : Poly → Expr :=
  sparseE (sparseE (sparseE (fun n => int n) A) B) C

/-- `Δ` at three expressions. -/
def gramE (A B C : Expr) : Expr := int 4 * A * B - (C - A - B) ^ 2

/-- A coefficient of the certificate at three expressions. -/
def coefE (t : Piece) (A B C : Expr) : Expr :=
  (A ^ t.1.1 * B ^ t.1.2.1 * C ^ t.1.2.2.1 * gramE A B C ^ t.1.2.2.2.1 *
    (gramE A B C + A * B * C) ^ t.1.2.2.2.2) * (polyE A B C t.2.2.2.1 - polyE A B C t.2.2.2.2)

theorem ev_sparseE {α : Type} {f : α → Expr} {g : α → ℝ} {v : ℕ → ℝ} (h : ∀ q, ev v (f q) = g q)
    (x : Expr) (l : Sparse α) : ev v (sparseE f x l) = horner g (ev v x) l := by
  induction l with
  | nil => simp [sparseE, horner]
  | cons t l ih => simp only [sparseE, horner, ev_mul, ev_add, ev_pow, h, ih]

theorem ev_polyE (A B C : Expr) (v : ℕ → ℝ) (p : Poly) :
    ev v (polyE A B C p) = terms (ev v A) (ev v B) (ev v C) p :=
  ev_sparseE (ev_sparseE (ev_sparseE (fun n => by simp) A) B) C p

theorem ev_coefE {t : Piece} (h : t.2.1 = 0 ∧ t.2.2.1 = 0) (A B C : Expr) (v : ℕ → ℝ) :
    ev v (coefE t A B C) = coef t (ev v A) (ev v B) (ev v C) := by
  obtain ⟨⟨u₁, u₂, u₃, u₄, u₅⟩, i, j, p, n⟩ := t
  obtain ⟨rfl, rfl⟩ := h
  have e2 (z : ℝ) : 2 ^ 1 * (z / 2) = z := by ring
  simp only [coef, coefE, pieceE, ev_mul, ev_pow, ev_add, ev_sub, pow_zero, ev_eA, ev_eB, ev_eC,
    ev_eGram, ev_eCub, ev_polyE, ev_data, point, e2, gramE, ev_int, gram, mul_one]
  push_cast
  ring

/-! ### The entries of the table -/

/-- A list of terms as an expression. -/
def termsE : Terms → Expr
  | [] => int 0
  | t :: l => int t.2.2 * var 0 ^ t.1 * var 1 ^ t.2.1 + termsE l

/-- An entry of the table as an expression. -/
def entryE : List Terms → Expr
  | [] => int 0
  | t :: l => termsE t + var 2 * entryE l

/-- The point with the ratio `r`, the variable `h` and the squared scale `s`. -/
def tablePoint (r h s : ℝ) : ℕ → ℝ
  | 0 => r
  | 1 => h
  | 2 => s
  | _ => 0

theorem ev_termsE (r h s : ℝ) (l : Terms) :
    ev (tablePoint r h s) (termsE l) = evalTerms l r h := by
  induction l with
  | nil => simp [termsE, evalTerms]
  | cons t l ih =>
    simp only [termsE, ev_add, ev_mul, ev_pow, ev_int, ev_var, ih, evalTerms, List.map_cons,
      List.sum_cons, tablePoint]

theorem ev_entryE (r h s : ℝ) (l : List Terms) :
    ev (tablePoint r h s) (entryE l) = evalEntry l r h s := by
  induction l with
  | nil => simp [entryE, evalEntry]
  | cons t l ih =>
    simp only [entryE, ev_add, ev_mul, ev_var, ih, ev_termsE, evalEntry, List.foldr_cons,
      tablePoint]

/-! ### The identities -/

/-- `1 + r h`, the square of the third ratio. -/
def kE : Expr := int 1 + var 0 * var 1
/-- The square of the first side. -/
def fA : Expr := var 0 ^ 2 * var 2
/-- The square of the second side. -/
def fB : Expr := var 2
/-- The square of the third side. -/
def fC : Expr := kE * var 2

/-- The coefficients `l` for a root, with the ratio of the denominators of its order and of the
first order: the first component is `a l`, the second one the first squared side `A'`. -/
def rootRow (A' : Expr) (l : Fin 5 → Expr) (j : Fin 5) : Expr × Expr := (fA * l j, A')

/-- The same for an angle term; the factor `C' ^ 2 (Δ + a b c)` makes the denominators equal. -/
def angleRow (A' C' : Expr) (l : Fin 5 → Expr) (j : Fin 5) : Expr × Expr :=
  (fA * C' ^ 2 * (gramE fA fB fC + fA * fB * fC) * l j, A')

/-- The coefficient of the function `j` in the row `i`, computed from the certificates, with the
factors that make the denominators equal: the first component is the product of the second one and
the coefficient. -/
def rowE : Fin 6 → Fin 5 → Expr × Expr :=
  ![rootRow fA ![coefE baseRoot0 fA fB fC, coefE baseRoot1 fA fB fC, coefE baseRoot2 fA fB fC,
      coefE baseRoot3 fA fB fC, coefE baseRoot4 fA fB fC],
    rootRow fB ![coefE baseRoot0 fB fA fC, coefE baseRoot2 fB fA fC, coefE baseRoot1 fB fA fC,
      coefE baseRoot3 fB fA fC, coefE baseRoot4 fB fA fC],
    rootRow fC ![coefE baseRoot0 fC fA fB, coefE baseRoot2 fC fA fB, coefE baseRoot3 fC fA fB,
      coefE baseRoot1 fC fA fB, coefE baseRoot4 fC fA fB],
    angleRow fB fA ![coefE baseAngle0 fB fC fA, coefE baseAngle3 fB fC fA,
      coefE baseAngle1 fB fC fA, coefE baseAngle2 fB fC fA, coefE baseAngle4 fB fC fA],
    angleRow fA fB ![coefE baseAngle0 fA fC fB, coefE baseAngle1 fA fC fB,
      coefE baseAngle3 fA fC fB, coefE baseAngle2 fA fC fB, coefE baseAngle4 fA fC fB],
    angleRow fA fC ![coefE baseAngle0 fA fB fC, coefE baseAngle1 fA fB fC,
      coefE baseAngle2 fA fB fC, coefE baseAngle3 fA fB fC, coefE baseAngle4 fA fB fC]]

/-- The monomials between the coefficients and the table. -/
def weightE (i : Fin 6) : Fin 5 → Expr :=
  ![var 0 ^ 12 * var 2 ^ 15 * kE ^ 2, var 0 ^ 10 * var 2 ^ 15 * kE ^ 2,
    var 0 ^ 12 * var 2 ^ 15 * kE ^ 2, var 0 ^ 12 * var 2 ^ 15 * kE,
    var 0 ^ 10 * var 2 ^ (bif (i : ℕ).blt 3 then 15 else 16) * kE]

/-- The difference between the certificates and the table. -/
def tableId (i : Fin 6) (j : Fin 5) : Expr :=
  (rowE i j).1 - (rowE i j).2 * (int 3 * weightE i j * entryE (table i j))

end QED.FourLoop.SetFourA.Num.Reduction

end
