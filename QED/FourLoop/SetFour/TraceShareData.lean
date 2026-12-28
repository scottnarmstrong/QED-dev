/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceShareModel
public import QED.FourLoop.SetFour.TraceForms

/-!
# The data of the traces of group IV(b) for the sums of words

* `genS`: the five generators: the momentum of the inner photon, two lines after an outer photon,
  the first line, and the external momentum; `coS`: the components of a momentum in them;
* `momS`: the momenta of the lines `1` to `5` of the closed loop; the line `0` is not used;
* `shareData`, `shareDot`: the data of a trace in any ring, and the scalar products of the lines
  with the vectors of the letters;
* `codeV`, `codeS`: the letters of the 27 words at the five sites, as numbers, for the two orders
  of the steps;
* `stepsV`, `stepsS`, `stepsO`: the lists of steps, for an inner photon around an outer photon, for
  an inner photon around none, and without inner photon;
* `startC`: the start: the coefficients of the words, times `4`;
* `polyData`: the data with polynomial entries.

These are definitions, and the check that the components belong to the momenta.
-/

@[expose] public section

open Finset MvPolynomial

open QED.FourLoop.LoopB.Link

namespace QED.FourLoop.TraceModel

/-- The generators. -/
def genS (E : Fin 3) : Fin 5 → Mom :=
  ![line E 1 - line E 0, line E (if E = 2 then 4 else 3), line E (if E = 2 then 3 else 4),
    line E 0, ext]

/-- The momentum of the line number `i`. -/
def momS (E : Fin 3) (i : ℕ) : Mom := if i = 0 then 0 else line E (Fin.ofNat 5 (i + 4))

/-- The momentum of the letter `z`. -/
def letterMom (E : Fin 3) (z : ℕ) : Mom :=
  if z = 1 then (photonMom E).1 else if z = 3 then (photonMom E).2 else if z = 5 then ext else 0

/-- The components of the lines in the generators. -/
def lineS (E : Fin 3) (i : ℕ) : List ℤ :=
  if E = 2 then ([[0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [1, 0, 0, 1, 0], [1, 0, 1, 0, 0],
    [0, 0, 1, 0, 0], [0, 1, 0, 0, 0]] : List (List ℤ)).getD i []
  else ([[0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [1, 0, 0, 1, 0], [1, 1, 0, 0, 0], [0, 1, 0, 0, 0],
    [0, 0, 1, 0, 0]] : List (List ℤ)).getD i []

/-- The components of the vectors of the letters in the generators. -/
def letterS' (E : Fin 3) (z : ℕ) : List ℤ :=
  if z = 5 then [0, 0, 0, 0, 1] else
    if z = 1 then (![[0, 1, 0, -1, 0], [0, 0, -1, 1, 0], [0, 1, -1, 0, 0]] : Fin 3 → List ℤ) E
    else if z = 3 then
      (![[0, 0, 1, -1, 0], [0, 1, -1, 0, 0], [0, 0, -1, 1, 0]] : Fin 3 → List ℤ) E else []

/-- The combination of the generators with the components `c`. -/
def ofCo (E : Fin 3) (c : List ℤ) : Mom := ∑ a : Fin 5, c.getD a 0 • genS E a

theorem ofCo_line : ∀ E : Fin 3, ∀ i < 6, ofCo E (lineS E i) = momS E i := by decide +kernel

theorem ofCo_letter : ∀ E : Fin 3, ∀ z < 6, ofCo E (letterS' E z) = letterMom E z := by
  decide +kernel

section Data

variable {C : Type*} [CommRing C]

/-- The vector `v` with the components `c`, for the scalar products `G`. -/
def vectS (E : Fin 3) (G : Fin 5 → Fin 5 → C) (c : List ℤ) (v : Mom) : Vect C where
  w j := c.getD j 0
  d j := if h : j < 5 then dotMom G v (genS E ⟨j, h⟩) else 0

/-- **The data of a trace**: the dimension `d`, the mass `M` of the closed loop, the scalar
products `G`, and the factors `x` of the lines. -/
def shareData (E : Fin 3) (d M : C) (G : Fin 5 → Fin 5 → C) (x : ℕ → C) : Data C where
  dim := d
  mass := M
  basis i := if h : i < 5 then
    vectS E G ((List.range 5).map fun j => if j = i then 1 else 0) (genS E ⟨i, h⟩) else ⟨0, 0⟩
  line i := vectS E G (lineS E i) (momS E i)
  k1 := vectS E G (letterS' E 1) (letterMom E 1)
  k3 := vectS E G (letterS' E 3) (letterMom E 3)
  pv := vectS E G (letterS' E 5) (letterMom E 5)
  st _ := 0
  x := x

/-- The scalar product of the line `i` with the vector of the letter `z`. -/
def shareDot (E : Fin 3) (G : Fin 5 → Fin 5 → C) (i z : ℕ) : C :=
  dotMom G (momS E i) (letterMom E z)

end Data

/-! ### The words -/

/-- The letters of the words for an inner photon around an outer photon. -/
def codeV (E : Fin 3) (w : Fin 27) : ℕ :=
    ((![
      [530515, 529795, 563347, 530453, 538645, 538709, 536965, 529797, 537989, 202885, 563349,
        595225, 603417, 563225, 602457, 595289, 203097, 563289, 202137, 530585, 538777,
        561545, 562569, 530825, 539017, 596105, 604297],
      [530515, 529795, 625027, 530453, 538645, 538709, 536965, 529797, 537989, 202885, 625029,
        529688, 537880, 563225, 536920, 529752, 202840, 563289, 202120, 596360, 604552,
        561545, 562569, 530825, 539017, 596105, 604297],
      [596307, 595347, 625027, 596245, 604437, 604501, 602517, 595349, 603541, 203157, 625029,
        595225, 603417, 624920, 602457, 595289, 203097, 624984, 202137, 596360, 604552,
        623000, 624024, 530825, 539017, 530840, 539032]] : Fin 3 → List ℕ) E).getD w 0

/-- The letters of the words for an inner photon around no outer photon. -/
def codeS (E : Fin 3) (w : Fin 27) : ℕ :=
    ((![
      [596307, 595347, 625027, 596245, 604437, 604501, 602517, 595349, 603541, 203157, 625029,
        595225, 603417, 624920, 602457, 595289, 203097, 624984, 202137, 596360, 604552,
        623000, 624024, 530825, 539017, 530840, 539032],
      [530515, 529795, 563347, 530453, 538645, 538709, 536965, 529797, 537989, 202885, 563349,
        595225, 603417, 563225, 602457, 595289, 203097, 563289, 202137, 530585, 538777,
        561545, 562569, 530825, 539017, 596105, 604297],
      [530515, 529795, 625027, 530453, 538645, 538709, 536965, 529797, 537989, 202885, 625029,
        529688, 537880, 563225, 536920, 529752, 202840, 563289, 202120, 596360, 604552,
        561545, 562569, 530825, 539017, 596105, 604297]] : Fin 3 → List ℕ) E).getD w 0

open TraceKernel (Steps)

/-- The site of the outer photon `j`. -/
def siteS (E : Fin 3) (j : ℕ) : ℕ := (E.val + j) % 3

/-- The steps for an inner photon around an outer photon. -/
def stepsV (E : Fin 3) : Steps :=
  .line 4 <| .site (siteS E 1) <| .line 5 <| .site (siteS E 2) <| .flip <| .line 1 <| .photon <|
    .line 2 <| .site (siteS E 0) <| .line 3 <| .square 1 .done

/-- The steps for an inner photon around no outer photon. -/
def stepsS (E : Fin 3) : Steps :=
  .line 1 <| .site (siteS E 0) <| .line 4 <| .site (siteS E 1) <| .line 5 <| .site (siteS E 2) <|
    .flip <| .line 1 <| .photon <| .line 2 <| .square 3 .done

/-- The steps for the loop without inner photon. -/
def stepsO : Steps :=
  .line 1 <| .site 0 <| .line 4 <| .site 1 <| .line 5 <| .site 2 .done

noncomputable section

/-- The start: the letters `r w` with the coefficient `4 * c w` for each word. -/
def startC {C : Type*} [CommRing C] (S : Finset (Fin 27)) (r : Fin 27 → ℕ) (c : Fin 27 → C) :
    Quad C :=
  ⟨∑ w ∈ S, .single (r w) (.single 0 (4 * c w)), 0, 0, 0⟩

/-- The factor `X` of the line number `i`, as a polynomial. The number `0` is not used. -/
def polyX (E : Fin 3) (i : ℕ) : PolyZ :=
  2 * X (some (if i = 0 then 3 else Fin.ofNat 14 (lineNo E (Fin.ofNat 5 (i + 4)))))

/-- The data with polynomial entries; `none` is the dimension. -/
def polyData (E : Fin 3) : Data PolyZ := shareData E (X none) 1 (gramZ E) (polyX E)

end

end QED.FourLoop.TraceModel

end
