/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceTwo
public import QED.FourLoop.LoopB.Families
public import QED.FourLoop.LoopB.Unions
public import QED.DimReg.GaussLines

/-!
# Group IV(c): words, lines and combinations of values

The integrand of the group is a sum of products of two traces, one of the closed loop and one of
the electron line with an inner photon, divided by lines.

* `Term`, `loops`, `chord`, `lineTerms`, `full`: the words of the closed loop, the eight places of
  the inner photon, and the products of the subtracted line;
* `formU`, `linesU`, `gramU`, `numer`, `valueU`: the union of all lines and the value of a product;
* `subAt`, `bareU`: the combinations of values for the subtracted line and for the eight diagrams
  with the two counterterms;
* `bareAt`: the same diagrams as labels of the families `5, 6, 7`.

These are definitions only.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC
open QED.FourLoop.LoopB

/-- Integer combinations of four loop momenta and the external momentum. -/
abbrev Mom := Fin 5 → ℤ

/-! ### Words

The momenta `k₁`, `k₃` of the photons of the closed loop have the numbers `0`, `1`. The loop
momentum `l` and the inner photon `r` are arguments, since two orders occur. -/

/-- The photon momentum `k₁`. -/
def k₁ : Mom := ![1, 0, 0, 0, 0]
/-- The photon momentum `k₃`. -/
def k₃ : Mom := ![0, 1, 0, 0, 0]
/-- The external momentum. -/
def ext : Mom := ![0, 0, 0, 0, 1]

/-- A product: a coefficient, a word and the numbers of its lines, with repetition. The numbers are
those of `Unions.secC`: photons `0, 1, 2, 3`, electrons `p + k₁`, `p + k₃`, `p + r`, `p + k₁ + r`,
`p + k₃ + r` as `4, …, 8`, the closed loop `9, 10, 11`, the line `r² + 1` as `12`. -/
structure Term where
  /-- The coefficient. -/
  coef : ℤ
  /-- The word. -/
  word : List (Factor Mom)
  /-- The lines. -/
  den : List ℕ

/-- An index: `0, 1, 2` the photons of the closed loop, `3` the external photon, `4` the
derivative, `5` the inner photon. -/
def ix (q : ℕ) : Factor Mom := .site (.idx q)
/-- A slashed vector. -/
def sl (v : Mom) : Factor Mom := .site (.vec v)

/-- **The closed loop**, one orientation, with the external photon and the derivative. -/
def loops (l : Mom) : List Term :=
  let a : Factor Mom := .prop l
  let b : Factor Mom := .prop (l + k₁)
  let c : Factor Mom := .prop (l + k₃)
  [⟨-1, [ix 0, b, ix 4, b, ix 3, b, ix 1, c, ix 2, a], [10, 10, 10, 11, 9]⟩,
    ⟨-1, [ix 0, b, ix 1, c, ix 4, c, ix 3, c, ix 2, a], [10, 11, 11, 11, 9]⟩,
    ⟨-1, [ix 0, b, ix 4, b, ix 1, c, ix 3, c, ix 2, a], [10, 10, 11, 11, 9]⟩,
    ⟨1, [ix 0, b, ix 1, c, ix 2, a, ix 3, a, ix 4, a], [10, 11, 9, 9, 9]⟩]

/-- The Pauli projection at the end of the open line. -/
def ends : List Term :=
  [⟨1, [.prop ext, ix 4, ix 3, .prop ext], []⟩, ⟨-1, [.prop ext, ix 3, ix 4, .prop ext], []⟩]

section Line

variable (r : Mom)

/-- The electron `p + v`. -/
def el (v : Mom) : Factor Mom := .prop (ext + v)

/-- The eight places of the inner photon on the open line. -/
def chord : Fin 8 → Term := ![
  ⟨1, [ix 5, el r, ix 0, el (k₁ + r), ix 5, el k₁, ix 1, el k₃, ix 2], [3, 6, 7, 4, 5]⟩,
  ⟨1, [ix 5, el r, ix 0, el (k₁ + r), ix 1, el (k₃ + r), ix 5, el k₃, ix 2], [3, 6, 7, 8, 5]⟩,
  ⟨1, [ix 5, el r, ix 0, el (k₁ + r), ix 1, el (k₃ + r), ix 2, el r, ix 5], [3, 6, 7, 8, 6]⟩,
  ⟨1, [ix 0, el k₁, ix 5, el (k₁ + r), ix 5, el k₁, ix 1, el k₃, ix 2], [3, 4, 7, 4, 5]⟩,
  ⟨1, [ix 0, el k₁, ix 5, el (k₁ + r), ix 1, el (k₃ + r), ix 5, el k₃, ix 2], [3, 4, 7, 8, 5]⟩,
  ⟨1, [ix 0, el k₁, ix 5, el (k₁ + r), ix 1, el (k₃ + r), ix 2, el r, ix 5], [3, 4, 7, 8, 6]⟩,
  ⟨1, [ix 0, el k₁, ix 1, el k₃, ix 5, el (k₃ + r), ix 5, el k₃, ix 2], [3, 4, 5, 8, 5]⟩,
  ⟨1, [ix 0, el k₁, ix 1, el k₃, ix 5, el (k₃ + r), ix 2, el r, ix 5], [3, 4, 5, 8, 6]⟩]

/-- The propagator with external momentum zero. Its line is `r² + 1`. -/
def low : Factor Mom := .prop r

/-- The six products of the three vertices. -/
def vertexTerms : List Term := [
  ⟨-1, [ix 5, low r, sl ext, el r, ix 0, el (k₁ + r), ix 5, el k₁, ix 1, el k₃, ix 2],
    [3, 12, 6, 7, 4, 5]⟩,
  ⟨-1, [ix 5, low r, ix 0, low r, sl (ext + k₁), el (k₁ + r), ix 5, el k₁, ix 1, el k₃, ix 2],
    [3, 12, 12, 7, 4, 5]⟩,
  ⟨-1, [ix 0, el k₁, ix 5, low r, sl (ext + k₁), el (k₁ + r), ix 1, el (k₃ + r), ix 5, el k₃,
    ix 2], [3, 4, 12, 7, 8, 5]⟩,
  ⟨-1, [ix 0, el k₁, ix 5, low r, ix 1, low r, sl (ext + k₃), el (k₃ + r), ix 5, el k₃, ix 2],
    [3, 4, 12, 12, 8, 5]⟩,
  ⟨-1, [ix 0, el k₁, ix 1, el k₃, ix 5, low r, sl (ext + k₃), el (k₃ + r), ix 2, el r, ix 5],
    [3, 4, 5, 12, 8, 6]⟩,
  ⟨-1, [ix 0, el k₁, ix 1, el k₃, ix 5, low r, ix 2, low r, sl ext, el r, ix 5],
    [3, 4, 5, 12, 12, 6]⟩]

/-- The four products of the two self-energies. -/
def selfTerms : List Term := [
  ⟨1, [ix 0, el k₁, ix 5, el r, sl ext, low r, sl k₁, el (k₁ + r), ix 5, el k₁, ix 1, el k₃, ix 2],
    [3, 4, 6, 12, 7, 4, 5]⟩,
  ⟨1, [ix 0, el k₁, ix 5, low r, sl k₁, el (k₁ + r), sl (ext + k₁), low r, ix 5, el k₁, ix 1,
    el k₃, ix 2], [3, 4, 12, 7, 12, 4, 5]⟩,
  ⟨1, [ix 0, el k₁, ix 1, el k₃, ix 5, el r, sl ext, low r, sl k₃, el (k₃ + r), ix 5, el k₃, ix 2],
    [3, 4, 5, 6, 12, 8, 5]⟩,
  ⟨1, [ix 0, el k₁, ix 1, el k₃, ix 5, low r, sl k₃, el (k₃ + r), sl (ext + k₃), low r, ix 5,
    el k₃, ix 2], [3, 4, 5, 12, 8, 12, 5]⟩]

/-- The five products of the photon over the whole line. -/
def wholeTerms : List Term := [
  ⟨-1, [ix 5, .prop ext, ix 0, el (k₁ + r), ix 1, el (k₃ + r), ix 2, sl r, ix 5], [3, 6, 6, 7, 8]⟩,
  ⟨-1, [ix 5, sl r, ix 0, el (k₁ + r), ix 1, el (k₃ + r), ix 2, .prop ext, ix 5], [3, 6, 6, 7, 8]⟩,
  ⟨1, [ix 5, sl r, ix 0, el (k₁ + r), ix 1, el (k₃ + r), ix 2, sl r, ix 5], [3, 6, 6, 7, 8]⟩,
  ⟨4, [ix 0, el k₁, sl r, el (k₁ + r), ix 1, el (k₃ + r), ix 2], [3, 6, 6, 4, 7, 8]⟩,
  ⟨4, [ix 0, el k₁, ix 1, el k₃, sl r, el (k₃ + r), ix 2], [3, 6, 6, 4, 5, 8]⟩]

/-- **The products of the open line**, each convergent by itself on the path. -/
def lineTerms : List Term :=
  chord r 1 :: chord r 5 :: (vertexTerms r ++ selfTerms r ++ wholeTerms r)

end Line

/-- The open line without the inner photon, times the lines `s`. -/
def treeTerm (s : List ℕ) : Term := ⟨1, [ix 0, el k₁, ix 1, el k₃, ix 2], 4 :: 5 :: s⟩

/-- The same with a slashed photon momentum on each inner line in turn. -/
def insTerms (s : List ℕ) : List Term := [
  ⟨1, [ix 0, el k₁, sl k₁, el k₁, ix 1, el k₃, ix 2], 4 :: 4 :: 5 :: s⟩,
  ⟨1, [ix 0, el k₁, ix 1, el k₃, sl k₃, el k₃, ix 2], 4 :: 5 :: 5 :: s⟩]

/-- The same with a mass insertion on each inner line in turn. -/
def massTerms (s : List ℕ) : List Term := [
  ⟨1, [ix 0, el k₁, el k₁, ix 1, el k₃, ix 2], 4 :: 4 :: 5 :: s⟩,
  ⟨1, [ix 0, el k₁, ix 1, el k₃, el k₃, ix 2], 4 :: 5 :: 5 :: s⟩]

/-- The closed loop, the open line and its end together. The first word is that of the loop. -/
def full (l : Mom) (L : List Term) : List (List (Factor Mom) × Term) :=
  (loops l).flatMap fun a => L.flatMap fun b => ends.map fun e =>
    (a.word, ⟨a.coef * b.coef * e.coef, b.word ++ e.word, [0, 1, 2] ++ a.den ++ b.den⟩)

/-! ### Values on the union of the lines -/

/-- The momenta `l` and `r` of the union. -/
def lU : Mom := ![0, 0, 1, 0, 0]
/-- The inner photon of the union. -/
def rU : Mom := ![0, 0, 0, 1, 0]

/-- The thirteen lines and two numerators. -/
noncomputable def formU (M : ℝ) : GaussForm 4 15 := (Unions.prob.sec 1).form 4 (M ^ 2)

/-- The lines. -/
def linesU : Fin 13 ↪ Fin 15 := Fin.castAddEmb 2

section Gram

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The scalar products of `k₁, k₃, l, r` and the external momentum from the fifteen variables. -/
noncomputable def gramU (M : ℝ) (X : Fin 15 → R) (a b : Fin 5) : R :=
  let h : R := algebraMap ℝ R (1 / 2)
  let t : R := algebraMap ℝ R (M ^ 2)
  let k13 := h * (X 0 + X 2 - X 1)
  let l1 := h * (X 10 - X 9 - X 0)
  let l3 := h * (X 11 - X 9 - X 2)
  let r1 := h * (X 7 - X 4 - X 6)
  let r3 := h * (X 8 - X 5 - X 6)
  let p1 := h * (X 4 - X 0)
  let p3 := h * (X 5 - X 2)
  let pr := h * (X 6 - X 3)
  (![![X 0, k13, l1, r1, p1], ![k13, X 2, l3, r3, p3], ![l1, l3, X 9 - t, X 13, X 14],
    ![r1, r3, X 13, X 3, pr], ![p1, p3, X 14, pr, -1]] : Fin 5 → Fin 5 → R) a b

omit [Algebra ℝ R] in
/-- The scalar product of two combinations of the momenta. -/
def dotOf (G : Fin 5 → Fin 5 → R) (v w : Mom) : R := ∑ a, ∑ b, (v a : R) * (w b : R) * G a b

omit [Algebra ℝ R] in
/-- **The numerator**: the electron has the mass `1`, the closed loop the mass `M`. -/
def numer (d M : R) (G : Fin 5 → Fin 5 → R) (τ : List (Factor Mom) × Term) : R :=
  τ.2.coef * twoWord d (dotOf G) M 1 τ.1 τ.2.word

end Gram

/-- The powers of the lines. -/
def powers {K : ℕ} (τ : List (Factor Mom) × Term) (h : Fin K) : ℕ := τ.2.den.count h.val

/-- The value of a product on the union. -/
noncomputable def valueU (d M : ℝ) (τ : List (Factor Mom) × Term) : ℂ :=
  (formU M).polyVal linesU d (-1) (fun h => (powers τ h : ℤ))
    (numer (.C d) (.C M) (gramU M MvPolynomial.X) τ)

/-- The common factor `1 / (8 · 768)`. -/
noncomputable def factor : ℝ := 1 / 6144

/-- The products of the subtracted line. -/
def subTerms : List (List (Factor Mom) × Term) := full lU (lineTerms rU)
/-- The line without inner photon, times a tadpole with the power `3`. -/
def treeTerms : List (List (Factor Mom) × Term) := full lU [treeTerm [12, 12, 12]]
/-- The same with a slashed photon momentum. -/
def slashTerms : List (List (Factor Mom) × Term) := full lU (insTerms [12, 12, 12])

/-- The coefficient of the line without inner photon: `-13` at `d = 4`. The tadpole is `1 / 2`
there, and the unit of the inner photon is `1 / 4`: together `-13 / 8`. -/
noncomputable def treeCoef (d : ℝ) : ℝ := -(4 * (d + 9) / (d * (d - 3)))
/-- The coefficient of the slashed momentum: `3` at `d = 4`. The momenta are those of `p + k`, so
the sign is opposite to that of `p - k`. -/
noncomputable def slashCoef (d : ℝ) : ℝ := 12 / (d * (d - 3))

/-- A combination of three lists. -/
noncomputable def combine (d : ℝ) (f : List (Factor Mom) × Term → ℂ) : ℂ :=
  factor * ((subTerms.map f).sum + treeCoef d * (treeTerms.map f).sum +
    slashCoef d * (slashTerms.map f).sum)

/-- **The combination of values for the subtracted products.** -/
noncomputable def subAt (d M : ℝ) : ℂ := combine d (valueU d M)

/-- The two counterterms on the mass shell have the same value, up to the sign. -/
noncomputable def shellCoef (d : ℝ) : ℝ := (d - 1) * (d - 2) / (2 * (d - 3))

/-- **The eight diagrams and the two counterterms** on the union. The counterterms contain the
tadpole of the line `p + r`. -/
noncomputable def bareU (d M : ℝ) : ℂ :=
  factor * (((full lU (List.ofFn (chord rU))).map (valueU d M)).sum +
    shellCoef d * (((full lU [treeTerm [6]]).map (valueU d M)).sum -
      ((full lU (massTerms [6])).map (valueU d M)).sum))

/-! ### Values in the three families -/

/-- The momenta `l` and `r` of the families `5, 6, 7`. -/
def lF : Mom := ![0, 0, 0, 1, 0]
/-- The inner photon of the families. -/
def rF : Mom := ![0, 0, 1, 0, 0]

/-- The numbers of the lines `0, …, 11` of the union in the families `5, 6, 7`. -/
def renumber : Fin 3 → List ℕ := ![[0, 1, 2, 3, 14, 7, 4, 5, 6, 8, 9, 10],
  [0, 1, 2, 3, 6, 7, 4, 5, 14, 8, 9, 10], [0, 1, 2, 3, 4, 7, 14, 5, 6, 8, 9, 10]]

/-- The scalar products of `k₁, k₃, r, l` and the external momentum in the families `5, 6, 7`. -/
noncomputable def gramF {R : Type*} [CommRing R] [Algebra ℝ R] (F : Fin 3) (M : ℝ) (X : Fin 14 → R)
    (a b : Fin 5) : R :=
  let h : R := algebraMap ℝ R (1 / 2)
  let t : R := algebraMap ℝ R (M ^ 2)
  let k13 := h * (X 0 + X 2 - X 1)
  let l1 := h * (X 9 - X 8 - X 0)
  let l3 := h * (X 10 - X 8 - X 2)
  let p1 := (![X 11, h * (X 6 - X 0), h * (X 4 - X 0)] : Fin 3 → R) F
  let p3 := h * (X 7 - X 2)
  let pr := (![h * (X 4 - X 3), h * (X 4 - X 3), X 11] : Fin 3 → R) F
  let pl := (![X 12, X 11, X 12] : Fin 3 → R) F
  let r1 := h * (X 5 - X 0 - X 3) - p1 - pr
  let r3 := if F = 1 then X 12 else h * (X 6 - X 2 - X 3) - p3 - pr
  (![![X 0, k13, r1, l1, p1], ![k13, X 2, r3, l3, p3], ![r1, r3, X 3, X 13, pr],
    ![l1, l3, X 13, X 8 - t, pl], ![p1, p3, pr, pl, -1]] : Fin 5 → Fin 5 → R) a b

/-- The value of a product in a family. -/
noncomputable def valueF (F : Fin 3) (d M : ℝ) (τ : List (Factor Mom) × Term) : ℂ :=
  ((Families.prob.sec (F + 5)).form 4 (M ^ 2)).polyVal (Families.prob.sec (F + 5)).lines d (-1)
    (fun h => ((τ.2.den.map fun a => (renumber F).getD a 14).count h.val : ℤ))
    (numer (.C d) (.C M)
      (gramF F M fun h => MvPolynomial.X (Fin.cast (by fin_cases F <;> rfl) h)) τ)

/-- **The target of the reduction**: five diagrams with the weights `2, 2, 1, 1, 2`, and the two
counterterms, as labels of the families `5, 6, 7`. -/
noncomputable def bareAt (d M : ℝ) : ℂ :=
  let v (F : Fin 3) (L : List Term) : ℂ := ((full lF L).map (valueF F d M)).sum
  factor * (2 * v 0 [chord rF 1] + 2 * v 1 [chord rF 0] + v 2 [chord rF 4] + v 0 [chord rF 2] +
    2 * v 2 [chord rF 3] + shellCoef d * (v 1 [treeTerm [6]] - v 1 (massTerms [6])))

end QED.FourLoop.LoopC

end
