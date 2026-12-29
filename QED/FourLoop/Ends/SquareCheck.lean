/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.FarRate
public import QED.FourLoop.Ends.NumShell
public import QED.FourLoop.Ends.TableFast
public import QED.DimReg.GaussNumerator

/-!
# Labels with a squared numerator: the integrand and the checks

A label with the powers `p i ≥ 1` of its lines and the power `-2` of one numerator `v ⬝ w`.

* `squareFac`, `squareDens`: the factor of the squared numerator and the integrand;
* `IsSquareLab`: the powers of such a label;
* `squareOk`, `farSquare`: the checks on the mass shell and at infinity;
* `squareR`, `farSquareR`: the same checks with evaluated data, for tables, each with the theorem
  that it gives the check it replaces;
* `squareBoundOk`, `oneBoundOk`: the checks of the explicit bounds, for a squared and for a simple
  numerator.

For the explicit bounds let `S ≥ 0` be the mass minus the Schur complement, `μ = max 1 |1 - t|`,
and let `V`, `W` be the square roots of the pairings of the two forms with themselves. A value at
the centre is at most `V √S`. So the factor of a simple numerator at `d = 4` is at most
`μ V W (2 + S)`, and the factor of its square is at most `μ ^ 2 (V W) ^ 2 (6 + 6 S + S ^ 2)`. Half
of the exponential of `-S` absorbs the polynomials, with the constants `2` and `9`; the parameters
are then doubled.
-/

@[expose] public section

open Matrix Finset
open QED.DimReg QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.Algebra.CompactCert (dgt)
open QED.DimReg.GaussCert hiding lineQ wgt labOk

namespace QED.FourLoop.Ends

noncomputable section

/-- The factor of the square of the numerator `b`: the square of the simple factor and the pairings
between the two copies. -/
def squareFac (P : Prob) (k : ℕ) (b : Fin ((P.sec k).N + (P.sec k).M)) (d z : ℝ)
    (y : Fin ((P.sec k).N + (P.sec k).M) → ℝ) : ℝ :=
  let E := (P.sec k).form P.L z
  let v := toVec P.L ((P.sec k).var b).u
  let w := toVec P.L ((P.sec k).var b).v
  E.insFac d (P.sq z) (E.m b) v w y ^ 2 + E.insCross d (P.sq z) v w v w y

/-- The integrand of the label with the powers `p i ≥ 1` of the lines `f i` and the square of the
numerator `b`. -/
def squareDens (P : Prob) (k : ℕ) {m : ℕ} (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Fin ((P.sec k).N + (P.sec k).M)) (d z : ℝ) (x : Fin m → ℝ) : ℝ :=
  (∏ i, x i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹) *
    (squareFac P k b d z (ext P k f x) *
      ((P.sec k).form P.L z).gauss d (P.sq z) (ext P k f x))

/-- The powers `n` are `p i` on the lines `f i`, `-2` on the numerator `b`, and `0` elsewhere. -/
structure IsSquareLab (P : Prob) (k : ℕ) {m : ℕ} (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
    (b : Fin ((P.sec k).N + (P.sec k).M)) (n : Fin ((P.sec k).N + (P.sec k).M) → ℤ) : Prop where
  one_le : ∀ i, 1 ≤ p i
  line : ∀ i, n ((P.sec k).lines (f i)) = p i
  num : n b = -2
  not_line : ∀ i, (P.sec k).lines i ≠ b
  off : ∀ c, (∀ i, (P.sec k).lines (f i) ≠ c) → b ≠ c → n c = 0

/-- The form of the lines, and the power `-2` of the numerator `b`, of a packed label. In the packed
label the power `n` is the digit `n + 6`. -/
def squareLines (S : Sec) (L κ b : ℕ) : Bool :=
  ((List.range S.N).all fun i => Nat.ble 6 (dgt κ i) &&
    decide ((S.var i).a = 0 ∧ (S.var i).u.getD L 0 = 0 ∨
      (S.var i).a = (S.var i).u.getD L 0 * (S.var i).u.getD L 0)) &&
  (Nat.ble S.N b && Nat.blt b (S.N + S.M) &&
    ((List.range S.M).all fun a =>
      Nat.beq (dgt κ (S.N + a)) (bif Nat.beq (S.N + a) b then 4 else 6)) &&
    decide ((S.var b).a = 0) && decide ((S.var b).u.getD L 0 = 0) &&
    decide ((S.var b).v.getD L 0 = 0))

/-- **The check of a label with a squared numerator** on the mass shell, with the table `R` of the
ranks of its family. The weights of the circuits for each of the two forms have the sum one. -/
def squareOk (S : Sec) (L R κ : ℕ) (e : Lab) : Bool :=
  match e.b with
  | none => false
  | some b => squareLines S L κ b && circOk S L (2 * e.den) (S.var b).u e.cv &&
      circOk S L (2 * e.den) (S.var b).v e.cw && (e.cert S L κ).ok L R

/-- **The check of a label with a squared numerator** at infinity. The circuits `cv` and `cw` give
the two forms, each with the weight one, and the circuits `cr` give the external momentum, with the
weight `q / den`. -/
def farSquare (S : Sec) (L R κ den q b : ℕ) (cr cv cw : List (ℕ × List (ℕ × ℤ))) : Bool :=
  squareLines S L κ b && Nat.beq (wtL cv) den && Nat.beq (wtL cw) den &&
  farCirc S L (S.var b).u 0 cv && farCirc S L (S.var b).v 0 cw && farCirc S L [] 1 cr &&
  Nat.beq (wtL cr) q && farOk S L R κ den (cr ++ cv ++ cw)

/-- The check of a label with a squared numerator on the mass shell, with evaluated data. -/
def squareR (S : Sec) (L R κ : ℕ) (e : Lab) (a : Flat) : Bool :=
  match e.b with
  | none => false
  | some b => squareLines S L κ b && circOk S L (2 * e.den) (S.var b).u e.cv &&
      circOk S L (2 * e.den) (S.var b).v e.cw && a.okR (e.cert S L κ) L R

/-- The check of a row gives the check on the mass shell of a label with a squared numerator. -/
theorem squareOk_of_squareR {S : Sec} {L R κ : ℕ} {e : Lab} {a : Flat}
    (h : squareR S L R κ e a = true) : squareOk S L R κ e = true := by
  unfold squareR at h
  unfold squareOk
  cases he : e.b with
  | none => simp [he] at h
  | some b =>
    simp only [he, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, Flat.okR_sound h.2⟩

/-- The check of a label with a squared numerator far from the mass shell, with evaluated data. -/
def farSquareR (S : Sec) (L R κ den q b : ℕ) (cr cv cw : List (ℕ × List (ℕ × ℤ))) (a : Flat) :
    Bool :=
  squareLines S L κ b && Nat.beq (wtL cv) den && Nat.beq (wtL cw) den &&
  farCirc S L (S.var b).u 0 cv && farCirc S L (S.var b).v 0 cw && farCirc S L [] 1 cr &&
  Nat.beq (wtL cr) q && farR S L R κ den (cr ++ cv ++ cw) a

/-- The check of a row gives the check at infinity of a label with a squared numerator. -/
theorem farSquare_of_farSquareR {S : Sec} {L R κ den q b : ℕ}
    {cr cv cw : List (ℕ × List (ℕ × ℤ))} {a : Flat}
    (h : farSquareR S L R κ den q b cr cv cw a = true) :
    farSquare S L R κ den q b cr cv cw = true := by
  rw [farSquareR, Bool.and_eq_true] at h
  rw [farSquare, Bool.and_eq_true]
  exact ⟨h.1, farOk_of_farR h.2⟩

/-- The choice of the bounds in a region: for the pairing of each form with itself. -/
structure NumSquare where
  /-- The bound for the first form. -/
  p : PAlt
  /-- The bound for the second form. -/
  p' : PAlt

/-- The check of the choice for the forms `v` and `w`. -/
def NumSquare.ok (L m : ℕ) (V : List (List ℤ)) (v w : List ℤ) (o : NumSquare) : Bool :=
  o.p.ok L m V v v && o.p'.ok L m V w w

/-- The terms of the bound of the product of the two pairings. -/
def NumSquare.terms (L m : ℕ) (V : List (List ℤ)) (v w : List ℤ) (o : NumSquare) : List NumTerm :=
  lmul (o.p.terms L m V v v) (o.p'.terms L m V w w)

/-- The sum of the powers of the lines. -/
def powSum {A : Type} (c : FastLab A) : ℕ := (c.on.map fun i => dgt c.key i - 6).sum

/-- **The check of the explicit bound** of a label with a squared numerator. -/
def squareBoundOk (P : Prob) (K k q Dd : ℕ) (c : FastLab NumSquare) : Bool :=
  let b := (P.sec k).var (c.bs.getD 0 0)
  let V := c.num.V P k
  Nat.beq c.bs.length 2 && Nat.beq (c.bs.getD 0 0) (c.bs.getD 1 0) &&
    c.rs.all (fun r => r.o.ok P.L c.on.length V b.u b.v) && c.num.lineOk P K k && c.geo P k &&
    match c.sum q Dd 1 fun o => o.terms P.L c.on.length V b.u b.v with
    | some a => Nat.ble (9 * a * 2 ^ powSum c) (c.B * unit * facProd c.lab * 2 ^ (2 * P.L + 2))
    | none => false

/-- The check of a choice for a simple numerator: a combination of the lines for each form. -/
def repOk (L m : ℕ) (V : List (List ℤ)) (v w : List ℤ) : PAlt → Bool
  | .mono => false
  | .rep c c' => combOk L m V v c && combOk L m V w c'

/-- **The check of the explicit bound** of a label with a simple numerator. -/
def oneBoundOk (P : Prob) (K k q Dd : ℕ) (c : FastLab PAlt) : Bool :=
  let b := (P.sec k).var (c.bs.getD 0 0)
  let V := c.num.V P k
  Nat.beq c.bs.length 1 && Nat.blt (c.bs.getD 0 0) K &&
    c.rs.all (fun r => repOk P.L c.on.length V b.u b.v r.o) && c.num.lineOk P K k && c.geo P k &&
    match c.sum q Dd 1 fun o => o.terms P.L c.on.length V b.u b.v with
    | some a => Nat.ble (2 * a * 2 ^ powSum c) (c.B * unit * facProd c.lab * 2 ^ (2 * P.L + 1))
    | none => false

end

end QED.FourLoop.Ends

end
