/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblCertStd
public import QED.TotalProof.LblCertData

/-!
# The kernel checks of the three certificates

The variables `2, 3, 4, 6, 7` stand for `s₁, s₂, g, x, y`. For each of the three combinations the
integrand, multiplied by `16 s₁² s₂² D³`, is a multiple of the divergence of the field
`(Vx, Vy) / D²`; the outward flux of the field through each edge of the triangle is odd under the
reflection of the edge. These are identities of polynomials with integer coefficients.
-/

@[expose] public section

open QED.ChainProof.SetDModel

namespace QED.TotalProof.Lbl

namespace Cert

open CertExpr

/-- The variable `s₁`. -/
def s₁ : CertExpr := var 2
/-- The variable `s₂`. -/
def s₂ : CertExpr := var 3
/-- The variable `g`. -/
def g : CertExpr := var 4
/-- The variable `x`. -/
def x : CertExpr := var 6
/-- The variable `y`. -/
def y : CertExpr := var 7

/-- The packed monomial with the digits of `m` in the places `2, 3, 4, 6, 7` only. -/
def pickMono (m : ℕ) : ℕ :=
  Nat.add (Nat.mul (domDigit 2 m) 1024) (Nat.add (Nat.mul (domDigit 3 m) 32768)
    (Nat.add (Nat.mul (domDigit 4 m) 1048576) (Nat.add (Nat.mul (domDigit 6 m) 1073741824)
      (Nat.mul (domDigit 7 m) 34359738368))))

/-- The coefficient of `τ₁ ^ i τ₃ ^ j` of a packed polynomial. -/
def pick (i j : ℕ) (p : DomPoly) : DomPoly := p.filterMap fun s =>
  bif Nat.beq (domDigit 0 s.1) i && Nat.beq (domDigit 1 s.1) j then some (pickMono s.1, s.2)
  else none

/-- The reflected variables `s₁ ↔ s₂`, `x ↔ y`. -/
def swapVar : ℕ → CertExpr
  | 2 => s₂
  | 3 => s₁
  | 6 => y
  | 7 => x
  | k => var k

/-- The denominator. -/
def den : CertExpr := denExpr s₁ s₂ g x y

/-- `D³` times the coefficient of `τ₁ ^ i τ₃ ^ j`. -/
def coefE (i j : ℕ) : CertExpr :=
  data (pick i j startPoly₀) + den * data (pick i j startPoly₁) +
    den * (den * data (pick i j startPoly₂))

/-- `D³` times the coefficient of `τ₁ ^ i τ₃ ^ j` at the reflected point. -/
def coefS (i j : ℕ) : CertExpr :=
  subst swapVar (pick i j startPoly₀) + den * subst swapVar (pick i j startPoly₁) +
    den * (den * subst swapVar (pick i j startPoly₂))

/-- The sum of twelve expressions. -/
def sumE (e : Fin 12 → CertExpr) : CertExpr :=
  e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + (e 6 + e 7 + e 8 + e 9 + e 10 + e 11)

/-- The derivative, as an expression. -/
def derE (k : ℕ) (p : DomPoly) : CertExpr := data ((polyDer k p).getD [])

/-- `D³` times the divergence of `(Vx, Vy) / D²`. -/
def divE (Vx Vy : DomPoly) : CertExpr :=
  den * (derE 6 Vx + derE 7 Vy) -
    int 2 * ((thirdExpr s₁ s₂ g * y + s₁ * (int 1 - int 2 * x - y) - s₂ * y) * data Vx +
      (thirdExpr s₁ s₂ g * x - s₁ * x + s₂ * (int 1 - x - int 2 * y)) * data Vy)

/-- `16 s₁² s₂² D³` times the combination with `angleTerm`. -/
def pairX : CertExpr :=
  int 16 * s₁ ^ 2 * s₂ ^ 2 * (coefE 0 0 + coefS 0 0) -
    (sumE (stdExprX s₁ s₂ g x y) + sumE (stdExprX s₂ s₁ g y x))

/-- `16 s₁² s₂² D³` times the combination with `partA`. -/
def pairA : CertExpr :=
  s₁ ^ 2 * s₂ ^ 2 * ((int 4 * coefE 0 1 - int 2 * (g + s₂) * coefE 0 2 - int 2 * s₁ * coefE 1 1) +
      (int 4 * coefS 1 0 - int 2 * (g + s₂) * coefS 2 0 - int 2 * s₁ * coefS 1 1)) -
    (sumE (stdExprA s₁ s₂ g x y) + sumE (stdExprB s₂ s₁ g y x))

/-- `16 s₁² s₂² D³` times the combination with `partO`. -/
def pairO : CertExpr :=
  int 4 * s₁ * s₂ * ((g * s₁ * coefE 2 0 + g * s₂ * coefE 0 2 + s₁ * s₂ * coefE 1 1) +
      (g * s₂ * coefS 2 0 + g * s₁ * coefS 0 2 + s₁ * s₂ * coefS 1 1)) -
    (sumE (stdExprO s₁ s₂ g x y) + sumE (stdExprO s₂ s₁ g y x))

/-- The substitution of `a, b` for `x, y`. -/
def edgeVar (a b : CertExpr) : ℕ → CertExpr
  | 6 => a
  | 7 => b
  | k => var k

/-- The even part of the flux through the edge `x = 0`. -/
def fluxX (Vx : DomPoly) : CertExpr :=
  subst (edgeVar (int 0) y) Vx + subst (edgeVar (int 0) (int 1 - y)) Vx

/-- The even part of the flux through the edge `y = 0`. -/
def fluxY (Vy : DomPoly) : CertExpr :=
  subst (edgeVar x (int 0)) Vy + subst (edgeVar (int 1 - x) (int 0)) Vy

/-- The even part of the flux through the edge `x + y = 1`. -/
def fluxZ (Vx Vy : DomPoly) : CertExpr :=
  (subst (edgeVar x (int 1 - x)) Vx + subst (edgeVar x (int 1 - x)) Vy) +
    (subst (edgeVar (int 1 - x) x) Vx + subst (edgeVar (int 1 - x) x) Vy)

end Cert

end QED.TotalProof.Lbl

end
