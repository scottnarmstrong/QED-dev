/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTrace
public import Mathlib.Tactic.DeriveFintype

/-!
# Group IV(b): the words of the diagrams

The momenta are integer combinations of the loop momenta `k₀, k₁, k₂, k₃` of a family and the
external momentum. There are three arrangements `E` of the three outer photons. The closed loop has
the five momenta `line E`, and the inner photon has the momentum `inner`.

* `electronWords`: the electron line with its projection as a sum of `27` contracted words;
* `Place`: the places of the inner photon and of the two insertions at zero momentum, of the
  external photon and of the derivative;
* `bareWord`: the closed loop at a place; `subWords`: the same after the subtraction of the inner
  correction at zero momentum, as products;
* `massWord`: the loop without inner photon, with one mass insertion.

These are definitions only.
-/

@[expose] public section

open QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopB.Link

/-- Integer combinations of `k₀, k₁, k₂, k₃` and the external momentum. -/
abbrev Mom := Fin 5 → ℤ

/-! ### The electron line -/

/-- The words at the three outer photons, the external photon and the derivative, with their
coefficients. The letters `1`, `3`, `5` are the photon momenta `k₁`, `k₃` and the external momentum
`p`, the letters `11`, `12` are contracted indices. A coefficient is an integer and the exponents
of `k₁²`, `k₁·k₃`, `k₃²`, `k₁·p`, `k₃·p`. -/
def electronWords : List (List ℕ × List (ℤ × List ℕ)) := [
  ([3, 5, 11, 1, 11], [(32, [0, 0, 0, 0, 0])]), ([3, 11, 5, 1, 11], [(-32, [0, 0, 0, 0, 0])]),
  ([3, 11, 12, 11, 12], [(-32, [0, 0, 0, 1, 0])]), ([5, 1, 11, 1, 11], [(-32, [0, 0, 0, 0, 0])]),
  ([5, 1, 11, 3, 11], [(-32, [0, 0, 0, 0, 0])]), ([5, 5, 11, 3, 11], [(64, [0, 0, 0, 0, 0])]),
  ([5, 11, 1, 3, 11], [(32, [0, 0, 0, 0, 0])]), ([5, 11, 5, 1, 11], [(64, [0, 0, 0, 0, 0])]),
  ([5, 11, 5, 3, 11], [(-64, [0, 0, 0, 0, 0])]), ([5, 11, 11, 1, 3], [(32, [0, 0, 0, 0, 0])]),
  ([5, 11, 12, 11, 12], [(-64, [0, 0, 0, 0, 1]), (32, [0, 1, 0, 0, 0])]),
  ([11, 1, 5, 1, 11], [(32, [0, 0, 0, 0, 0])]), ([11, 1, 5, 3, 11], [(32, [0, 0, 0, 0, 0])]),
  ([11, 1, 12, 11, 12], [(32, [0, 0, 0, 0, 1]), (32, [0, 0, 0, 1, 0])]),
  ([11, 5, 1, 3, 11], [(-32, [0, 0, 0, 0, 0])]), ([11, 5, 5, 1, 11], [(-64, [0, 0, 0, 0, 0])]),
  ([11, 5, 11, 1, 3], [(-32, [0, 0, 0, 0, 0])]), ([11, 5, 12, 11, 12], [(-32, [0, 1, 0, 0, 0])]),
  ([11, 11, 5, 1, 3], [(32, [0, 0, 0, 0, 0])]), ([11, 11, 12, 1, 12], [(-32, [0, 0, 0, 0, 1])]),
  ([11, 11, 12, 3, 12], [(32, [0, 0, 0, 1, 0])]), ([11, 12, 1, 11, 12], [(-32, [0, 0, 0, 0, 1])]),
  ([11, 12, 5, 11, 12], [(-64, [0, 0, 0, 1, 0]), (32, [0, 1, 0, 0, 0])]),
  ([11, 12, 11, 1, 12], [(32, [0, 0, 0, 0, 1])]), ([11, 12, 11, 3, 12], [(-32, [0, 0, 0, 1, 0])]),
  ([11, 12, 12, 1, 11], [(-32, [0, 0, 0, 0, 1])]), ([11, 12, 12, 3, 11], [(32, [0, 0, 0, 1, 0])])]

/-! ### The momenta -/

/-- The momenta `k₁` and `k₃` of the electron line; the electrons have the momenta `p - k₁` and
`p - k₃`. -/
def photonMom (E : Fin 3) : Mom × Mom :=
  ![(![-1, 0, 0, 0, 0], ![0, -1, 0, 0, 0]), (![-1, 0, 0, 0, 0], ![0, -1, 0, 0, 0]),
    (![0, -1, 0, 0, 0], ![-1, 0, 0, 0, 0])] E

/-- The external momentum. -/
def ext : Mom := ![0, 0, 0, 0, 1]

/-- The momentum of the inner photon. -/
def inner : Mom := ![0, 0, -1, 0, 0]

/-- The momenta `l`, `l + k`, `l + k + a`, `l + a`, `l + a + b` of the closed loop: `k` is the
momentum of the inner photon, `a`, `b` are those of two outer photons. -/
def line (E : Fin 3) : Fin 5 → Mom :=
  ![![![0, 0, 0, 1, 0], ![0, 0, -1, 1, 0], ![-1, 0, -1, 1, 0], ![-1, 0, 0, 1, 0],
      ![0, -1, 0, 1, 0]],
    ![![-1, 0, 0, 1, 0], ![-1, 0, -1, 1, 0], ![0, -1, -1, 1, 0], ![0, -1, 0, 1, 0],
      ![0, 0, 0, 1, 0]],
    ![![-1, 0, 0, 1, 0], ![-1, 0, -1, 1, 0], ![0, 0, -1, 1, 0], ![0, 0, 0, 1, 0],
      ![0, -1, 0, 1, 0]]] E

/-- The letter with a given number. -/
def letter (E : Fin 3) (c : ℕ) : Letter Mom :=
  if c = 1 then .vec (photonMom E).1 else if c = 3 then .vec (photonMom E).2 else
    if c = 5 then .vec ext else .idx (c - 10)

/-- The letter of the word `w` at the site `i`: the photons `0, 1, 2`, the external photon `3`, the
derivative `4`. -/
def wordLetter (E : Fin 3) (w : Fin 27) (i : ℕ) : Letter Mom :=
  letter E (((electronWords.getD w ([], [])).1).getD i 0)

/-- The letter of the outer photon at the place `i` of the loop: the arrangement `E` turns the
three photons. -/
def outerLetter (E : Fin 3) (w : Fin 27) (i : Fin 3) : Letter Mom := wordLetter E w (E + i).val

/-! ### The closed loop -/

/-- The places in the closed loop. -/
structure Place where
  /-- The inner photon goes around one outer photon, not around none. -/
  vert : Bool
  /-- The line with the first insertion. -/
  fst : Fin 5
  /-- The line with the second insertion. -/
  snd : Fin 5
  /-- The derivative comes before the external photon. -/
  swap : Bool
  deriving DecidableEq, Fintype

/-- The places in the order of reading. -/
def places : Finset Place := Finset.univ.filter fun p => p.fst ≤ p.snd

/-- The sign of a place: the insertions are antisymmetric. -/
def Place.sign (p : Place) : ℤ := if p.swap then -1 else 1

/-- A line of the loop with the insertions that it carries. -/
def segment (v : Mom) (x y : Letter Mom) (first second : Bool) : List (Factor Mom) :=
  .prop v :: ((if first then [.site x, .prop v] else []) ++
    if second then [.site y, .prop v] else [])

section Loop

variable (E : Fin 3) (w : Fin 27) (p : Place)

/-- The two insertions in the order of reading. -/
def Place.pair : Letter Mom × Letter Mom :=
  if p.swap then (wordLetter E w 4, wordLetter E w 3) else (wordLetter E w 3, wordLetter E w 4)

/-- The line number `i` in the order of reading, with the momentum number `s`. -/
def Place.seg (i s : Fin 5) : List (Factor Mom) :=
  segment (line E s) (p.pair E w).1 (p.pair E w).2 (decide (i = p.fst)) (decide (i = p.snd))

/-- The part of the loop inside the inner photon. -/
def Place.inside : List (Factor Mom) :=
  if p.vert then p.seg E w 1 1 ++ .site (outerLetter E w 0) :: p.seg E w 2 2 else p.seg E w 1 1

/-- The part of the loop after the inner photon. -/
def Place.after : List (Factor Mom) :=
  (if p.vert then [] else p.seg E w 2 0 ++ [.site (outerLetter E w 0)]) ++
    p.seg E w 3 3 ++ .site (outerLetter E w 1) :: p.seg E w 4 4 ++ [.site (outerLetter E w 2)]

/-- The loop with the list `s` inside the inner photon, whose index is `3`. -/
def Place.around (s : List (Factor Mom)) : List (Factor Mom) :=
  p.seg E w 0 0 ++ .site (.idx 3) :: s ++ .site (.idx 3) :: p.after E w

/-- **The closed loop with the inner photon.** -/
def bareWord : List (Factor Mom) := p.around E w (p.inside E w)

end Loop

/-- **The subtraction inside the inner photon** with the momentum `-k`, with signs. A line `q` alone
is a self-energy; its two lowest orders in the outer momentum `q - k` are subtracted. Two lines are
a vertex, whose value at outer momentum zero is subtracted. More lines are not subtracted. -/
def subInside (k : Mom) : List (Factor Mom) → List (ℤ × List (Factor Mom))
  | [.prop q] => [(1, [.prop k, .site (.vec (q - k)), .prop k, .site (.vec (q - k)), .prop q])]
  | [.prop q, .site z, .prop r] =>
      [(-1, [.prop k, .site (.vec (q - k)), .prop q, .site z, .prop r]),
        (-1, [.prop k, .site z, .prop k, .site (.vec (r - k)), .prop r])]
  | s => [(1, s)]

/-- **The products of the subtracted loop**, with signs. -/
def subWords (E : Fin 3) (w : Fin 27) (p : Place) : List (ℤ × List (Factor Mom)) :=
  (subInside inner (p.inside E w)).map fun s => (p.sign * s.1, p.around E w s.2)

/-! ### The mass insertion -/

/-- The places of the two insertions and of the mass insertion in the loop with three lines. -/
structure MassPlace where
  /-- The line with the first insertion. -/
  fst : Fin 3
  /-- The line with the second insertion. -/
  snd : Fin 3
  /-- The propagator with the mass insertion. -/
  ins : Fin 5
  /-- The derivative comes before the external photon. -/
  swap : Bool
  deriving DecidableEq, Fintype

/-- The places in the order of reading. -/
def massPlaces : Finset MassPlace := Finset.univ.filter fun p => p.fst ≤ p.snd

/-- The sign of a place. -/
def MassPlace.sign (p : MassPlace) : ℤ := if p.swap then -1 else 1

/-- The propagator number `c` doubled. -/
def double : ℕ → List (Factor Mom) → List (Factor Mom)
  | _, [] => []
  | c, .site z :: w => .site z :: double c w
  | 0, .prop v :: w => .prop v :: .prop v :: w
  | c + 1, .prop v :: w => .prop v :: double c w

/-- The loop without inner photon, with one mass insertion, for the arrangement `0`. -/
def massWord (w : Fin 27) (p : MassPlace) : List (Factor Mom) :=
  let x := if p.swap then wordLetter 0 w 4 else wordLetter 0 w 3
  let y := if p.swap then wordLetter 0 w 3 else wordLetter 0 w 4
  let s (i : Fin 3) (v : Fin 5) : List (Factor Mom) :=
    segment (line 0 v) x y (decide (i = p.fst)) (decide (i = p.snd))
  double p.ins (s 0 0 ++ .site (outerLetter 0 w 0) :: s 1 3 ++ .site (outerLetter 0 w 1) ::
    s 2 4 ++ [.site (outerLetter 0 w 2)])

end QED.FourLoop.LoopB.Link

end
