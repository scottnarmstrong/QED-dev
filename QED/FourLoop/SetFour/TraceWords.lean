/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceModel
public import QED.FourLoop.LoopB.LinkWords

/-!
# The data of the traces of group IV(b)

* `gen`: the five generators as momenta: the momenta of the first line, of the inner photon, of two
  outer photons, and the external momentum;
* `lineCo`, `photonCo`: the lines of the closed loop and the photon momenta of the electron line as
  combinations of the generators;
* `data`: the data of the trace program for the arrangement `E` and the word `w`, for any scalar
  products of the momenta;
* `loopWord`: the loop without inner photon; `power`, `powerOne`: the factors of the lines.

These are definitions only.
-/

@[expose] public section

open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Link

namespace QED.FourLoop.TraceModel

/-- The generators. -/
def gen (E : Fin 3) : Fin 5 → Mom :=
  ![line E 0, inner, line E 3 - line E 0, line E 4 - line E 3, ext]

/-- The components of the line number `i`: the lines `1` to `5` are those of the closed loop. -/
def lineCo (i j : ℕ) : ℤ := (([[0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [1, 1, 0, 0, 0], [1, 1, 1, 0, 0],
  [1, 0, 1, 0, 0], [1, 0, 1, 1, 0]] : List (List ℤ)).getD i []).getD j 0

/-- The components of the two photon momenta of the electron line. -/
def photonCo (E : Fin 3) : (ℕ → ℤ) × (ℕ → ℤ) :=
  let t : List ℤ × List ℤ := ![([0, 0, 1, 0, 0], [0, 0, 1, 1, 0]),
    ([0, 0, -1, -1, 0], [0, 0, 0, -1, 0]), ([0, 0, 0, 1, 0], [0, 0, -1, 0, 0])] E
  (fun j => t.1.getD j 0, fun j => t.2.getD j 0)

section Data

variable {C : Type*} [CommRing C]

/-- The scalar product of two combinations of the momenta. -/
def dotMom (G : Fin 5 → Fin 5 → C) (v w : Mom) : C := ∑ a, ∑ b, (v a : C) * (w b : C) * G a b

/-- The vector with the components `c`, for the scalar products `G`. -/
def vectOf (E : Fin 3) (G : Fin 5 → Fin 5 → C) (c : ℕ → ℤ) : Vect C where
  w := c
  d j := if h : j < 5 then ∑ i : Fin 5, (c i : C) * dotMom G (gen E i) (gen E ⟨j, h⟩) else 0

/-- **The data of a trace**: the dimension `d`, the mass `M` of the closed loop, the scalar
products `G` of the momenta, and the factors `x` of the lines. -/
def data (E : Fin 3) (w : Fin 27) (d M : C) (G : Fin 5 → Fin 5 → C) (x : ℕ → C) : Data C where
  dim := d
  mass := M
  basis i := vectOf E G fun j => if j = i then 1 else 0
  line i := vectOf E G (lineCo i)
  k1 := vectOf E G (photonCo E).1
  k3 := vectOf E G (photonCo E).2
  pv := vectOf E G fun j => if j = 4 then 1 else 0
  st q := ((electronWords.getD w ([], [])).1).getD q 0
  x := x

/-- The product of the factors of the lines for a word with inner photon. The first line is passed
twice, so its factor has the power `6` minus the number of its propagators. -/
def power (E : Fin 3) (x : ℕ → C) (s : List (Factor Mom)) : C :=
  ∏ i : Fin 5, x (i + 1) ^
    ((if i = 0 then 6 else 3) - propCount (fun v => decide (v = line E i)) s)

/-- The loop without inner photon, for the arrangement `0`. -/
def loopWord (w : Fin 27) (p : MassPlace) : List (Factor Mom) :=
  let x := if p.swap then wordLetter 0 w 4 else wordLetter 0 w 3
  let y := if p.swap then wordLetter 0 w 3 else wordLetter 0 w 4
  let s (i : Fin 3) (v : Fin 5) : List (Factor Mom) :=
    segment (line 0 v) x y (decide (i = p.fst)) (decide (i = p.snd))
  s 0 0 ++ .site (outerLetter 0 w 0) :: s 1 3 ++ .site (outerLetter 0 w 1) ::
    s 2 4 ++ [.site (outerLetter 0 w 2)]

/-- The places of the two insertions in the loop without inner photon. -/
def onePlaces : Finset MassPlace := massPlaces.filter fun p => p.ins = 0

/-- The product of the factors of the lines for a word without inner photon. -/
def powerOne (x : ℕ → C) (s : List (Factor Mom)) : C :=
  ∏ i ∈ ({0, 3, 4} : Finset (Fin 5)),
    x (i + 1) ^ (3 - propCount (fun v => decide (v = line 0 i)) s)

end Data

end QED.FourLoop.TraceModel

end
