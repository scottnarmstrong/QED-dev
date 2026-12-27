/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionField
public import QED.TotalProof.LblCertCheck

/-!
# The loop integrands of the six orders with one denominator

* `Piece`, `fieldE`: the format of the certificates;
* `ofCert`: the expressions of `LblCertStd` as expressions of this folder;
* `loopSum`: the sum of the twelve products of a coefficient and a loop integrand;
* `rootFun`, `angleFun`, `restFun`: the sums over the orders which multiply the root of the first
  length, the angle term of the first two lengths and `1`; all with the same denominator;
* `rootNum`, `angleNum`, `restNum`: the numerators as expressions.
-/

@[expose] public section

open QED.TotalProof.Lbl

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

/-! ### The format of the certificates -/

/-- One monomial of a component of the field: the exponents of `a, b, c, Δ, U` in the cofactor, the
exponents of `x, y`, and the positive and negative terms of the polynomial in `a, b, c`. -/
abbrev Piece := (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ × Poly × Poly

/-- `Δ = 4 a b - (c - a - b)²`. -/
def eGram : Expr := int 4 * eA * eB - (eC - eA - eB) ^ 2
/-- `U = Δ + a b c`. -/
def eCub : Expr := eGram + eA * eB * eC

/-- The value of a piece. -/
def pieceE (t : Piece) : Expr :=
  (eA ^ t.1.1 * eB ^ t.1.2.1 * eC ^ t.1.2.2.1 * eGram ^ t.1.2.2.2.1 * eCub ^ t.1.2.2.2.2) *
    data 1 t.2.2.2.1 t.2.2.2.2 * (eX ^ t.2.1 * eY ^ t.2.2.1)

/-- The sum of the pieces. -/
def fieldE : List Piece → Expr
  | [] => int 0
  | t :: l => pieceE t + fieldE l

/-! ### The expressions of the loop integrands -/

/-- An expression of `LblCertPoly` without packed polynomials, with expressions for the
variables. -/
def ofCert (σ : ℕ → Expr) : CertExpr → Expr
  | .var k => σ k
  | .int z => int z
  | .data _ => int 0
  | .add a b => add (ofCert σ a) (ofCert σ b)
  | .mul a b => mul (ofCert σ a) (ofCert σ b)
  | .pow a n => pow (ofCert σ a) n

/-- No packed polynomials, and only the variables below `11`. -/
def plain : CertExpr → Bool
  | .var k => k.blt 11
  | .int _ => true
  | .data _ => false
  | .add a b => plain a && plain b
  | .mul a b => plain a && plain b
  | .pow a _ => plain a

theorem ev_ofCert (σ : ℕ → Expr) (v : ℕ → ℝ) {e : CertExpr} (h : plain e = true) :
    ev v (ofCert σ e) = CertExpr.ev (fun k => ev v (σ k)) e := by
  induction e with
  | var k =>
    have : k < 11 := by simpa [plain] using h
    simp [ofCert, CertExpr.ev, this]
  | int z => rfl
  | data p => simp [plain] at h
  | add a b ha hb =>
    simp only [plain, Bool.and_eq_true] at h; simp only [ofCert, ev, CertExpr.ev, ha h.1, hb h.2]
  | mul a b ha hb =>
    simp only [plain, Bool.and_eq_true] at h; simp only [ofCert, ev, CertExpr.ev, ha h.1, hb h.2]
  | pow a n ha => simp only [ofCert, ev, CertExpr.ev, ha h]

/-- The expressions for the variables `s₁, s₂, g, x, y`. -/
def orderVar (s₁ s₂ g x y : Expr) : ℕ → Expr
  | 2 => s₁
  | 3 => s₂
  | 4 => g
  | 6 => x
  | 7 => y
  | _ => int 0

/-- The type of `stdExprX`, `stdExprA`, `stdExprB`, `stdExprO`. -/
abbrev StdExpr := CertExpr → CertExpr → CertExpr → CertExpr → CertExpr → Fin 12 → CertExpr

/-- The sum of the twelve terms of one order. -/
def orderE (e : StdExpr) (s₁ s₂ g x y : Expr) : Expr :=
  ofCert (orderVar s₁ s₂ g x y) (Cert.sumE (e Cert.s₁ Cert.s₂ Cert.g Cert.x Cert.y))

/-- `(a + b - c) / 2`. -/
def gC : Expr := var 0 + var 1 - var 2
/-- `(a + c - b) / 2`. -/
def gB : Expr := var 0 + var 2 - var 1
/-- `(b + c - a) / 2`. -/
def gA : Expr := var 1 + var 2 - var 0

/-- `256 a³ b³ c³ D³` times `rootFun`. -/
def rootNum : Expr :=
  eC ^ 2 * (orderE stdExprA eA eB gC eX eY + orderE stdExprB eB eA gC eY eX) +
    eB ^ 2 * (orderE stdExprA eA eC gB eZ eY + orderE stdExprB eC eA gB eY eZ)

/-- The terms of one order which multiply the angle term. -/
def angleE (s₁ s₂ g x y : Expr) : Expr :=
  orderE stdExprX s₁ s₂ g x y - int 2 * s₂ * orderE stdExprA s₁ s₂ g x y -
    int 2 * s₁ * orderE stdExprB s₁ s₂ g x y - s₁ * s₂ * orderE stdExprO s₁ s₂ g x y

/-- `256 a³ b³ c D³` times `angleFun`. -/
def angleNum : Expr := angleE eA eB gC eX eY + angleE eB eA gC eY eX

/-- `256 a³ b³ c³ D³` times `restFun`. -/
def restNum : Expr :=
  eC ^ 2 * (orderE stdExprO eA eB gC eX eY + orderE stdExprO eB eA gC eY eX) +
    eB ^ 2 * (orderE stdExprO eA eC gB eZ eY + orderE stdExprO eC eA gB eY eZ) +
    eA ^ 2 * (orderE stdExprO eB eC gA eZ eX + orderE stdExprO eC eB gA eX eZ)

end QED.FourLoop.SetFourA.Num.Reduction

end
